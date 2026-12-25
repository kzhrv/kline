/* Copyright 2026 Svilen Kozhuharov — Apache-2.0 License. */
/* Direct Linux syscall shims for kline — zero external library dependencies. */

#define _GNU_SOURCE

#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <grp.h>
#include <netdb.h>
#include <netinet/in.h>
#include <poll.h>
#include <sched.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/mount.h>
#include <sys/prctl.h>
#include <sys/resource.h>
#include <sys/signalfd.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/statvfs.h>
#include <sys/syscall.h>
#include <sys/types.h>
#include <sys/uio.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <termios.h>
#include <time.h>
#include <unistd.h>

#include <linux/audit.h>
#include <linux/capability.h>
#include <linux/filter.h>
#include <linux/landlock.h>
#include <linux/memfd.h>
#include <linux/seccomp.h>

/* ------------------------------------------------------------------------- */
/* Process attributes: no_new_privs, subreaper, pdeathsig                    */

int kline_no_new_privs(void) {
  return prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0);
}

int kline_set_subreaper(void) {
  return prctl(PR_SET_CHILD_SUBREAPER, 1, 0, 0, 0);
}

int kline_set_pdeathsig(int sig, pid_t expected_ppid) {
  if (prctl(PR_SET_PDEATHSIG, sig, 0, 0, 0) < 0) {
    return -1;
  }
  if (expected_ppid > 0 && getppid() != expected_ppid) {
    raise(sig);
  }
  return 0;
}

/* ------------------------------------------------------------------------- */
/* Sealed immutable memfd heredoc + flock                                    */

int kline_sealed_memfd(const char *data, size_t len) {
  int fd = memfd_create("kline-heredoc", MFD_ALLOW_SEALING);
  if (fd < 0) {
    return -1;
  }
  size_t off = 0;
  while (off < len) {
    ssize_t w = write(fd, data + off, len - off);
    if (w < 0) {
      if (errno == EINTR) continue;
      int saved = errno;
      close(fd);
      errno = saved;
      return -1;
    }
    off += (size_t)w;
  }
  if (lseek(fd, 0, SEEK_SET) < 0) {
    int saved = errno;
    close(fd);
    errno = saved;
    return -1;
  }
  int seals = F_SEAL_WRITE | F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_SEAL;
  if (fcntl(fd, F_ADD_SEALS, seals) < 0) {
    int saved = errno;
    close(fd);
    errno = saved;
    return -1;
  }
  return fd;
}

int kline_flock(int fd, int exclusive, int nonblock) {
  int op = (exclusive ? LOCK_EX : LOCK_SH) | (nonblock ? LOCK_NB : 0);
  int rc;
  do {
    rc = flock(fd, op);
  } while (rc < 0 && errno == EINTR);
  return rc;
}

/* ------------------------------------------------------------------------- */
/* Monotonic rlimits                                                         */

int kline_setrlimit(int kind, uint64_t val) {
  int resource;
  switch (kind) {
    case 0: resource = RLIMIT_NOFILE;  break;
    case 1: resource = RLIMIT_AS;      break;
    case 2: resource = RLIMIT_NPROC;   break;
    case 3: resource = RLIMIT_CORE;    break;
    case 4: resource = RLIMIT_CPU;     break;
    case 5: resource = RLIMIT_FSIZE;   break;
    case 6: resource = RLIMIT_MEMLOCK; break;
    case 7: resource = RLIMIT_STACK;   break;
    default:
      errno = EINVAL;
      return -1;
  }

  struct rlimit cur;
  if (getrlimit(resource, &cur) < 0) {
    return -1;
  }

  rlim_t target = (val == UINT64_MAX) ? RLIM_INFINITY : (rlim_t)val;
  rlim_t clamped;
  if (cur.rlim_max == RLIM_INFINITY) {
    clamped = target;
  } else if (target == RLIM_INFINITY || target > cur.rlim_max) {
    clamped = cur.rlim_max;
  } else {
    clamped = target;
  }

  struct rlimit next;
  next.rlim_cur = clamped;
  next.rlim_max = clamped;

  return setrlimit(resource, &next);
}

/* ------------------------------------------------------------------------- */
/* Landlock (ABI v1..v10+ adaptive)                                          */

#ifndef __NR_landlock_create_ruleset
#define __NR_landlock_create_ruleset 444
#endif
#ifndef __NR_landlock_add_rule
#define __NR_landlock_add_rule 445
#endif
#ifndef __NR_landlock_restrict_self
#define __NR_landlock_restrict_self 446
#endif

static inline int sys_landlock_create_ruleset(
    const struct landlock_ruleset_attr *attr, size_t size, uint32_t flags) {
  return (int)syscall(__NR_landlock_create_ruleset, attr, size, flags);
}

static inline int sys_landlock_add_rule(
    int ruleset_fd, enum landlock_rule_type rule_type,
    const void *rule_attr, uint32_t flags) {
  return (int)syscall(__NR_landlock_add_rule, ruleset_fd, rule_type, rule_attr, flags);
}

static inline int sys_landlock_restrict_self(int ruleset_fd, uint32_t flags) {
  return (int)syscall(__NR_landlock_restrict_self, ruleset_fd, flags);
}

int kline_landlock_abi_version(void) {
  return sys_landlock_create_ruleset(NULL, 0, LANDLOCK_CREATE_RULESET_VERSION);
}

/*
 * path_modes: 1=RO, 2=RX, 3=RW, 4=RWX
 * net_kinds:  1=BIND_TCP, 2=CONNECT_TCP, 3=BIND_UDP, 4=CONNECT_UDP
 * scope_mask: bit0=SIGNAL, bit1=ABSTRACT_UNIX_SOCKET
 */
int kline_landlock_apply(
    int restrict_fs,
    const char *const *paths,
    const int *path_modes,
    int n_paths,
    int restrict_net,
    const uint16_t *ports,
    const int *net_kinds,
    int n_nets,
    uint32_t scope_mask) {

  int abi = kline_landlock_abi_version();
  if (abi < 1) {
    errno = ENOSYS;
    return -1;
  }

  struct landlock_ruleset_attr attr;
  memset(&attr, 0, sizeof(attr));

  uint64_t fs_all =
      LANDLOCK_ACCESS_FS_EXECUTE |
      LANDLOCK_ACCESS_FS_WRITE_FILE |
      LANDLOCK_ACCESS_FS_READ_FILE |
      LANDLOCK_ACCESS_FS_READ_DIR |
      LANDLOCK_ACCESS_FS_REMOVE_DIR |
      LANDLOCK_ACCESS_FS_REMOVE_FILE |
      LANDLOCK_ACCESS_FS_MAKE_CHAR |
      LANDLOCK_ACCESS_FS_MAKE_DIR |
      LANDLOCK_ACCESS_FS_MAKE_REG |
      LANDLOCK_ACCESS_FS_MAKE_SOCK |
      LANDLOCK_ACCESS_FS_MAKE_FIFO |
      LANDLOCK_ACCESS_FS_MAKE_BLOCK |
      LANDLOCK_ACCESS_FS_MAKE_SYM;

  uint64_t fs_dir_only =
      LANDLOCK_ACCESS_FS_READ_DIR |
      LANDLOCK_ACCESS_FS_REMOVE_DIR |
      LANDLOCK_ACCESS_FS_REMOVE_FILE |
      LANDLOCK_ACCESS_FS_MAKE_CHAR |
      LANDLOCK_ACCESS_FS_MAKE_DIR |
      LANDLOCK_ACCESS_FS_MAKE_REG |
      LANDLOCK_ACCESS_FS_MAKE_SOCK |
      LANDLOCK_ACCESS_FS_MAKE_FIFO |
      LANDLOCK_ACCESS_FS_MAKE_BLOCK |
      LANDLOCK_ACCESS_FS_MAKE_SYM;

#ifdef LANDLOCK_ACCESS_FS_REFER
  if (abi >= 2) {
    fs_all |= LANDLOCK_ACCESS_FS_REFER;
    fs_dir_only |= LANDLOCK_ACCESS_FS_REFER;
  }
#endif
#ifdef LANDLOCK_ACCESS_FS_TRUNCATE
  if (abi >= 3) {
    fs_all |= LANDLOCK_ACCESS_FS_TRUNCATE;
  }
#endif
#ifdef LANDLOCK_ACCESS_FS_IOCTL_DEV
  if (abi >= 5) {
    fs_all |= LANDLOCK_ACCESS_FS_IOCTL_DEV;
  }
#endif

  if (restrict_fs) {
    attr.handled_access_fs = fs_all;
  }

  if (restrict_net) {
#ifdef LANDLOCK_ACCESS_NET_BIND_TCP
    if (abi >= 4) {
      attr.handled_access_net |= LANDLOCK_ACCESS_NET_BIND_TCP | LANDLOCK_ACCESS_NET_CONNECT_TCP;
    }
#endif
#ifdef LANDLOCK_ACCESS_NET_BIND_UDP
    if (abi >= 10) {
      attr.handled_access_net |= LANDLOCK_ACCESS_NET_BIND_UDP | LANDLOCK_ACCESS_NET_CONNECT_SEND_UDP;
    }
#endif
  }

#ifdef LANDLOCK_SCOPE_SIGNAL
  if (scope_mask && abi >= 6) {
    if (scope_mask & 1u) attr.scoped |= LANDLOCK_SCOPE_SIGNAL;
    if (scope_mask & 2u) attr.scoped |= LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET;
  }
#endif

  int ruleset_fd = sys_landlock_create_ruleset(&attr, sizeof(attr), 0);
  if (ruleset_fd < 0) {
    return -1;
  }

  if (restrict_fs) {
    for (int i = 0; i < n_paths; i++) {
      int fd = open(paths[i], O_PATH | O_CLOEXEC);
      if (fd < 0) {
        int saved = errno;
        close(ruleset_fd);
        errno = saved;
        return -1;
      }

      struct stat st;
      if (fstat(fd, &st) < 0) {
        int saved = errno;
        close(fd);
        close(ruleset_fd);
        errno = saved;
        return -1;
      }

      uint64_t access = 0;
      switch (path_modes[i]) {
        case 1: /* RO */
          access = LANDLOCK_ACCESS_FS_READ_FILE | LANDLOCK_ACCESS_FS_READ_DIR;
          break;
        case 2: /* RX */
          access = LANDLOCK_ACCESS_FS_READ_FILE | LANDLOCK_ACCESS_FS_READ_DIR |
                   LANDLOCK_ACCESS_FS_EXECUTE;
          break;
        case 3: /* RW */
          access = fs_all & ~LANDLOCK_ACCESS_FS_EXECUTE;
          break;
        case 4: /* RWX */
          access = fs_all;
          break;
        default:
          close(fd);
          close(ruleset_fd);
          errno = EINVAL;
          return -1;
      }

      access &= attr.handled_access_fs;
      if (!S_ISDIR(st.st_mode)) {
        access &= ~fs_dir_only;
      }

      struct landlock_path_beneath_attr path_attr;
      memset(&path_attr, 0, sizeof(path_attr));
      path_attr.allowed_access = access;
      path_attr.parent_fd = fd;

      int rc = sys_landlock_add_rule(ruleset_fd, LANDLOCK_RULE_PATH_BENEATH, &path_attr, 0);
      int saved = errno;
      close(fd);
      if (rc < 0) {
        close(ruleset_fd);
        errno = saved;
        return -1;
      }
    }
  }

#ifdef LANDLOCK_ACCESS_NET_BIND_TCP
  if (restrict_net && attr.handled_access_net != 0) {
    for (int i = 0; i < n_nets; i++) {
      uint64_t net_acc = 0;
      switch (net_kinds[i]) {
        case 1:
#ifdef LANDLOCK_ACCESS_NET_BIND_TCP
          net_acc = LANDLOCK_ACCESS_NET_BIND_TCP;
#endif
          break;
        case 2:
#ifdef LANDLOCK_ACCESS_NET_CONNECT_TCP
          net_acc = LANDLOCK_ACCESS_NET_CONNECT_TCP;
#endif
          break;
        case 3:
#ifdef LANDLOCK_ACCESS_NET_BIND_UDP
          net_acc = LANDLOCK_ACCESS_NET_BIND_UDP;
#endif
          break;
        case 4:
#ifdef LANDLOCK_ACCESS_NET_CONNECT_SEND_UDP
          net_acc = LANDLOCK_ACCESS_NET_CONNECT_SEND_UDP;
#endif
          break;
        default:
          close(ruleset_fd);
          errno = EINVAL;
          return -1;
      }
      net_acc &= attr.handled_access_net;
      if (net_acc == 0) {
        continue; /* Gracefully skip UDP rules on ABI < 10 */
      }

      struct landlock_net_port_attr net_attr;
      memset(&net_attr, 0, sizeof(net_attr));
      net_attr.allowed_access = net_acc;
      net_attr.port = ports[i];

      if (sys_landlock_add_rule(ruleset_fd, LANDLOCK_RULE_NET_PORT, &net_attr, 0) < 0) {
        int saved = errno;
        close(ruleset_fd);
        errno = saved;
        return -1;
      }
    }
  }
#endif

  int rc = sys_landlock_restrict_self(ruleset_fd, 0);
  int saved = errno;
  close(ruleset_fd);
  if (rc < 0) {
    errno = saved;
    return -1;
  }
  return 0;
}

/* ------------------------------------------------------------------------- */
/* Race-free pidfd + poll() timeout waiting                                  */

#ifndef __NR_pidfd_open
#define __NR_pidfd_open 434
#endif
#ifndef __NR_pidfd_send_signal
#define __NR_pidfd_send_signal 424
#endif

static int64_t monotonic_ms(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (int64_t)ts.tv_sec * 1000 + (int64_t)(ts.tv_nsec / 1000000);
}

static int normalize_wstatus(int wstatus) {
  if (WIFEXITED(wstatus)) {
    int c = WEXITSTATUS(wstatus);
    return (c >= 128) ? 128 : c;
  }
  if (WIFSIGNALED(wstatus)) {
    return 128 + WTERMSIG(wstatus);
  }
  return 111;
}

/*
 * Wait for `pid` up to `timeout_ms` using pidfd + poll().
 * On normal exit before timeout: writes normalized exit code to *out_code, returns 0.
 * On timeout: sends kill_sig (then SIGKILL after 200ms grace), reaps child,
 *   writes 124 to *out_code, returns 1.
 * On syscall error: returns -1 with errno set.
 */
int kline_wait_pid_timeout(pid_t pid, int timeout_ms, int kill_sig, int *out_code) {
  int pfd = (int)syscall(__NR_pidfd_open, pid, 0);
  if (pfd < 0) {
    /* Child may have already exited before pidfd_open */
    if (errno == ESRCH) {
      int wstatus = 0;
      if (waitpid(pid, &wstatus, 0) < 0) return -1;
      *out_code = normalize_wstatus(wstatus);
      return 0;
    }
    return -1;
  }

  int64_t deadline = monotonic_ms() + (int64_t)timeout_ms;
  struct pollfd fds;
  fds.fd = pfd;
  fds.events = POLLIN;

  for (;;) {
    int64_t rem = deadline - monotonic_ms();
    if (rem <= 0) {
      /* Timed out: signal via pidfd, allow short grace, then SIGKILL */
      syscall(__NR_pidfd_send_signal, pfd, kill_sig, NULL, 0);
      fds.revents = 0;
      int grace = poll(&fds, 1, 200);
      if (grace == 0) {
        syscall(__NR_pidfd_send_signal, pfd, SIGKILL, NULL, 0);
      }
      int wstatus = 0;
      while (waitpid(pid, &wstatus, 0) < 0 && errno == EINTR) {}
      close(pfd);
      *out_code = 124;
      return 1;
    }

    fds.revents = 0;
    int prc = poll(&fds, 1, (int)rem);
    if (prc < 0) {
      if (errno == EINTR) continue;
      int saved = errno;
      close(pfd);
      errno = saved;
      return -1;
    }
    if (prc > 0) {
      int wstatus = 0;
      while (waitpid(pid, &wstatus, 0) < 0 && errno == EINTR) {}
      close(pfd);
      *out_code = normalize_wstatus(wstatus);
      return 0;
    }
  }
}

/*
 * Wait for `pid` while trapping SIGINT/SIGTERM via signalfd + pidfd_open so
 * `defer` cleanup runs deterministically even in single-threaded (-V0) RTS.
 *
 * Returns:
 *   0: child exited normally (*out_code = normalized exit code, *out_sig = 0)
 *   1: parent received SIGINT/SIGTERM (*out_sig = signal number; child was
 *      signaled and reaped, *out_code = 128 + *out_sig)
 *  -1: syscall error (errno set)
 */
int kline_wait_pid_defer(pid_t pid, int *out_code, int *out_sig) {
  if (!out_code || !out_sig) {
    errno = EINVAL;
    return -1;
  }
  *out_code = 111;
  *out_sig = 0;

  sigset_t smask, oldmask;
  sigemptyset(&smask);
  sigaddset(&smask, SIGTERM);
  sigaddset(&smask, SIGINT);
  if (sigprocmask(SIG_BLOCK, &smask, &oldmask) < 0) {
    return -1;
  }

  int sfd = signalfd(-1, &smask, SFD_CLOEXEC | SFD_NONBLOCK);
  if (sfd < 0) {
    int saved = errno;
    sigprocmask(SIG_SETMASK, &oldmask, NULL);
    errno = saved;
    return -1;
  }

  int pfd = (int)syscall(__NR_pidfd_open, pid, 0);
  if (pfd < 0) {
    int saved = errno;
    close(sfd);
    if (saved == ESRCH) {
      int wstatus = 0;
      while (waitpid(pid, &wstatus, 0) < 0 && errno == EINTR) {}
      sigprocmask(SIG_SETMASK, &oldmask, NULL);
      *out_code = normalize_wstatus(wstatus);
      return 0;
    }
    sigprocmask(SIG_SETMASK, &oldmask, NULL);
    errno = saved;
    return -1;
  }

  struct pollfd pfds[2];
  pfds[0].fd = pfd;
  pfds[0].events = POLLIN;
  pfds[1].fd = sfd;
  pfds[1].events = POLLIN;

  for (;;) {
    pfds[0].revents = 0;
    pfds[1].revents = 0;
    int prc = poll(pfds, 2, -1);
    if (prc < 0) {
      if (errno == EINTR) continue;
      int saved = errno;
      close(pfd);
      close(sfd);
      sigprocmask(SIG_SETMASK, &oldmask, NULL);
      errno = saved;
      return -1;
    }

    if (pfds[0].revents & (POLLIN | POLLHUP | POLLERR)) {
      int wstatus = 0;
      while (waitpid(pid, &wstatus, 0) < 0 && errno == EINTR) {}
      close(pfd);
      close(sfd);
      sigprocmask(SIG_SETMASK, &oldmask, NULL);
      *out_code = normalize_wstatus(wstatus);
      *out_sig = 0;
      return 0;
    }

    if (pfds[1].revents & POLLIN) {
      struct signalfd_siginfo si;
      ssize_t n = read(sfd, &si, sizeof(si));
      int sig = (n == (ssize_t)sizeof(si)) ? (int)si.ssi_signo : SIGTERM;

      /* Forward signal to child, allow brief grace, then SIGKILL if stuck */
      syscall(__NR_pidfd_send_signal, pfd, sig, NULL, 0);
      pfds[0].revents = 0;
      int grace = poll(&pfds[0], 1, 2000);
      if (grace == 0) {
        syscall(__NR_pidfd_send_signal, pfd, SIGKILL, NULL, 0);
      }
      int wstatus = 0;
      while (waitpid(pid, &wstatus, 0) < 0 && errno == EINTR) {}
      close(pfd);
      close(sfd);
      sigprocmask(SIG_SETMASK, &oldmask, NULL);
      *out_sig = sig;
      *out_code = 128 + sig;
      return 1;
    }
  }
}

/*
 * Wait for any one child PID in `pids[0..n_pids-1]` using pidfd_open + poll(),
 * without reaping unrelated background children (e.g. from `spawn`).
 * On success, stores the reaped PID in *out_pid and normalized exit code in
 * *out_code, returning 0. Returns -1 with errno set on failure.
 */
int kline_wait_any_of(const pid_t *pids, int n_pids, pid_t *out_pid, int *out_code) {
  if (!pids || n_pids <= 0 || !out_pid || !out_code) {
    errno = EINVAL;
    return -1;
  }

  struct pollfd stack_pfds[64];
  struct pollfd *pfds = stack_pfds;
  if (n_pids > 64) {
    pfds = calloc((size_t)n_pids, sizeof(struct pollfd));
    if (!pfds) {
      errno = ENOMEM;
      return -1;
    }
  }
  for (int i = 0; i < n_pids; i++) {
    pfds[i].fd = -1;
    pfds[i].events = POLLIN;
    pfds[i].revents = 0;
  }

  int rc = -1;
  int saved_errno = 0;

  for (int i = 0; i < n_pids; i++) {
    int pfd = (int)syscall(__NR_pidfd_open, pids[i], 0);
    if (pfd < 0) {
      if (errno == ESRCH) {
        int wstatus = 0;
        pid_t w = waitpid(pids[i], &wstatus, WNOHANG);
        if (w == pids[i]) {
          *out_pid = pids[i];
          *out_code = normalize_wstatus(wstatus);
          rc = 0;
          goto cleanup;
        }
      }
      saved_errno = errno;
      goto cleanup;
    }
    pfds[i].fd = pfd;
  }

  for (;;) {
    int prc = poll(pfds, (nfds_t)n_pids, -1);
    if (prc < 0) {
      if (errno == EINTR) continue;
      saved_errno = errno;
      goto cleanup;
    }
    for (int i = 0; i < n_pids; i++) {
      if (pfds[i].revents & (POLLIN | POLLHUP | POLLERR)) {
        int wstatus = 0;
        pid_t w;
        do {
          w = waitpid(pids[i], &wstatus, 0);
        } while (w < 0 && errno == EINTR);
        if (w < 0) {
          saved_errno = errno;
          goto cleanup;
        }
        *out_pid = pids[i];
        *out_code = normalize_wstatus(wstatus);
        rc = 0;
        goto cleanup;
      }
    }
  }

cleanup:
  for (int i = 0; i < n_pids; i++) {
    if (pfds[i].fd >= 0) close(pfds[i].fd);
  }
  if (pfds != stack_pfds) free(pfds);
  if (rc < 0) errno = saved_errno;
  return rc;
}

/* ------------------------------------------------------------------------- */
/* Slice B: uid/gid drop, capabilities, sockets, namespaces, seccomp, cgroup */

static int write_proc_str(const char *path, const char *str) {
  int fd = open(path, O_WRONLY | O_CLOEXEC);
  if (fd < 0) return -1;
  size_t len = strlen(str);
  ssize_t w = write(fd, str, len);
  int saved = errno;
  close(fd);
  if (w < 0 || (size_t)w != len) {
    errno = (w < 0) ? saved : EIO;
    return -1;
  }
  return 0;
}

static int kline_apply_kept_caps(const int *keep_caps, int n_keep) {
  struct __user_cap_header_struct hdr;
  struct __user_cap_data_struct data[2];
  memset(&hdr, 0, sizeof(hdr));
  memset(data, 0, sizeof(data));
  hdr.version = _LINUX_CAPABILITY_VERSION_3;
  hdr.pid = 0;

  if (syscall(__NR_capget, &hdr, data) < 0) return -1;

  uint64_t keep_mask = 0;
  for (int i = 0; i < n_keep; i++) {
    if (keep_caps[i] >= 0 && keep_caps[i] < 64) {
      keep_mask |= (1ULL << keep_caps[i]);
    }
  }

  uint32_t lo = (uint32_t)(keep_mask & 0xffffffffULL);
  uint32_t hi = (uint32_t)(keep_mask >> 32);

  data[0].permitted   &= lo;
  data[1].permitted   &= hi;
  data[0].effective    = data[0].permitted;
  data[1].effective    = data[1].permitted;
  data[0].inheritable  = data[0].permitted;
  data[1].inheritable  = data[1].permitted;

  if (syscall(__NR_capset, &hdr, data) < 0) return -1;

  (void)prctl(PR_CAP_AMBIENT, PR_CAP_AMBIENT_CLEAR_ALL, 0, 0, 0);
  for (int i = 0; i < n_keep; i++) {
    int c = keep_caps[i];
    if (c >= 0 && c < 64) {
      uint32_t bit = 1U << (c % 32);
      if (data[c / 32].permitted & bit) {
        (void)prctl(PR_CAP_AMBIENT, PR_CAP_AMBIENT_RAISE, c, 0, 0);
      }
    }
  }
  return 0;
}

int kline_uidgid(uint32_t uid, uint32_t gid, const int *keep_caps, int n_keep) {
  int preserving = (keep_caps != NULL && n_keep > 0);
  if (preserving) {
    if (prctl(PR_SET_KEEPCAPS, 1, 0, 0, 0) < 0) return -1;
  }

  if (setgroups(0, NULL) < 0) {
    /* Inside a rootless userns with /proc/self/setgroups=deny, setgroups returns EPERM. */
    if (!(errno == EPERM && getuid() == (uid_t)uid && getgid() == (gid_t)gid)) {
      int saved = errno;
      if (preserving) (void)prctl(PR_SET_KEEPCAPS, 0, 0, 0, 0);
      errno = saved;
      return -1;
    }
  }
  if (setresgid((gid_t)gid, (gid_t)gid, (gid_t)gid) < 0) {
    int saved = errno;
    if (preserving) (void)prctl(PR_SET_KEEPCAPS, 0, 0, 0, 0);
    errno = saved;
    return -1;
  }
  if (setresuid((uid_t)uid, (uid_t)uid, (uid_t)uid) < 0) {
    int saved = errno;
    if (preserving) (void)prctl(PR_SET_KEEPCAPS, 0, 0, 0, 0);
    errno = saved;
    return -1;
  }

  if (preserving) {
    (void)prctl(PR_SET_KEEPCAPS, 0, 0, 0, 0);
    if (kline_apply_kept_caps(keep_caps, n_keep) < 0) return -1;
  }
  return 0;
}

static int read_cap_last_cap(void) {
  int fd = open("/proc/sys/kernel/cap_last_cap", O_RDONLY | O_CLOEXEC);
  if (fd < 0) return 40;
  char buf[32];
  ssize_t n = read(fd, buf, sizeof(buf) - 1);
  close(fd);
  if (n <= 0) return 40;
  buf[n] = '\0';
  long v = strtol(buf, NULL, 10);
  return (v > 0 && v < 64) ? (int)v : 40;
}

static int cap_in_list(int cap, const int *list, int n) {
  for (int i = 0; i < n; i++) {
    if (list[i] == cap) return 1;
  }
  return 0;
}

int kline_cap_drop(const int *keep_caps, int n_keep) {
  int last_cap = read_cap_last_cap();
  for (int c = 0; c <= last_cap; c++) {
    if (!cap_in_list(c, keep_caps, n_keep)) {
      if (prctl(PR_CAPBSET_DROP, c, 0, 0, 0) < 0) {
        if (errno != EINVAL && errno != EPERM) return -1;
      }
    }
  }

  return kline_apply_kept_caps(keep_caps, n_keep);
}

int kline_listen_tcp(const char *host, uint16_t port, int backlog) {
  char port_str[16];
  snprintf(port_str, sizeof(port_str), "%u", (unsigned)port);

  struct addrinfo hints;
  memset(&hints, 0, sizeof(hints));
  hints.ai_family = AF_UNSPEC;
  hints.ai_socktype = SOCK_STREAM;
  hints.ai_flags = AI_PASSIVE | AI_NUMERICHOST | AI_NUMERICSERV;

  const char *node = (host && host[0] != '\0') ? host : NULL;
  struct addrinfo *res = NULL;
  int gai = getaddrinfo(node, port_str, &hints, &res);
  if (gai != 0) {
    /* Retry without AI_NUMERICHOST for hostnames like "localhost" */
    hints.ai_flags = AI_PASSIVE | AI_NUMERICSERV;
    gai = getaddrinfo(node, port_str, &hints, &res);
    if (gai != 0) {
      errno = EINVAL;
      return -1;
    }
  }

  int fd = -1;
  int last_err = EINVAL;
  for (struct addrinfo *p = res; p != NULL; p = p->ai_next) {
    fd = socket(p->ai_family, p->ai_socktype | SOCK_CLOEXEC, p->ai_protocol);
    if (fd < 0) {
      last_err = errno;
      continue;
    }
    int one = 1;
    (void)setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
    if (bind(fd, p->ai_addr, p->ai_addrlen) == 0 && listen(fd, backlog) == 0) {
      /* Clear CLOEXEC because caller moves fd into target slot for child exec */
      int flags = fcntl(fd, F_GETFD);
      if (flags >= 0) (void)fcntl(fd, F_SETFD, flags & ~FD_CLOEXEC);
      break;
    }
    last_err = errno;
    close(fd);
    fd = -1;
  }

  freeaddrinfo(res);
  if (fd < 0) {
    errno = last_err;
    return -1;
  }
  return fd;
}

int kline_listen_unix(const char *path, int backlog) {
  if (!path || strlen(path) >= sizeof(((struct sockaddr_un *)0)->sun_path)) {
    errno = ENAMETOOLONG;
    return -1;
  }
  if (unlink(path) < 0 && errno != ENOENT) {
    return -1;
  }
  int fd = socket(AF_UNIX, SOCK_STREAM, 0);
  if (fd < 0) return -1;

  struct sockaddr_un addr;
  memset(&addr, 0, sizeof(addr));
  addr.sun_family = AF_UNIX;
  strncpy(addr.sun_path, path, sizeof(addr.sun_path) - 1);

  if (bind(fd, (struct sockaddr *)&addr, sizeof(addr)) < 0 || listen(fd, backlog) < 0) {
    int saved = errno;
    close(fd);
    errno = saved;
    return -1;
  }
  return fd;
}

/*
 * ns_mask bits: 1=user, 2=net, 4=mount, 8=ipc, 16=uts, 32=pid, 64=cgroup
 * map_root: when user ns is requested, 1 => map 0->orig_uid, 0 => map orig_uid->orig_uid
 */
int kline_unshare(uint32_t ns_mask, int map_root) {
  uid_t orig_uid = geteuid();
  gid_t orig_gid = getegid();

  int flags = 0;
  if (ns_mask & 1u)  flags |= CLONE_NEWUSER;
  if (ns_mask & 2u)  flags |= CLONE_NEWNET;
  if (ns_mask & 4u)  flags |= CLONE_NEWNS;
  if (ns_mask & 8u)  flags |= CLONE_NEWIPC;
  if (ns_mask & 16u) flags |= CLONE_NEWUTS;
  if (ns_mask & 32u) flags |= CLONE_NEWPID;
#ifdef CLONE_NEWCGROUP
  if (ns_mask & 64u) flags |= CLONE_NEWCGROUP;
#endif

  if (unshare(flags) < 0) return -1;

  if (ns_mask & 1u) {
    /* Must disable setgroups before writing gid_map as an unprivileged user. */
    (void)write_proc_str("/proc/self/setgroups", "deny\n");
    char umap[64], gmap[64];
    uint32_t inside_u = map_root ? 0u : (uint32_t)orig_uid;
    uint32_t inside_g = map_root ? 0u : (uint32_t)orig_gid;
    snprintf(umap, sizeof(umap), "%u %u 1\n", inside_u, (unsigned)orig_uid);
    snprintf(gmap, sizeof(gmap), "%u %u 1\n", inside_g, (unsigned)orig_gid);
    if (write_proc_str("/proc/self/uid_map", umap) < 0) return -1;
    if (write_proc_str("/proc/self/gid_map", gmap) < 0) return -1;
  }
  if (ns_mask & 4u) {
    /* Isolate mount propagation so private mounts never leak outward. */
    (void)mount(NULL, "/", NULL, MS_REC | MS_PRIVATE, NULL);
  }
  return 0;
}

static int kline_mkdir_p(const char *path, mode_t mode) {
  if (!path || path[0] == '\0') {
    errno = EINVAL;
    return -1;
  }
  size_t len = strlen(path);
  char *buf = malloc(len + 1);
  if (!buf) {
    errno = ENOMEM;
    return -1;
  }
  memcpy(buf, path, len + 1);
  while (len > 1 && buf[len - 1] == '/') {
    buf[--len] = '\0';
  }
  for (char *p = buf + 1; *p != '\0'; p++) {
    if (*p == '/') {
      *p = '\0';
      if (mkdir(buf, mode) < 0 && errno != EEXIST) {
        int saved = errno;
        free(buf);
        errno = saved;
        return -1;
      }
      *p = '/';
    }
  }
  if (mkdir(buf, mode) < 0 && errno != EEXIST) {
    int saved = errno;
    free(buf);
    errno = saved;
    return -1;
  }
  free(buf);
  return 0;
}

static int kline_ensure_parent_dir(const char *path, mode_t mode) {
  if (!path || path[0] == '\0') {
    errno = EINVAL;
    return -1;
  }
  const char *slash = strrchr(path, '/');
  if (!slash || slash == path) return 0;
  size_t plen = (size_t)(slash - path);
  char *parent = malloc(plen + 1);
  if (!parent) {
    errno = ENOMEM;
    return -1;
  }
  memcpy(parent, path, plen);
  parent[plen] = '\0';
  int rc = kline_mkdir_p(parent, mode);
  int saved = errno;
  free(parent);
  if (rc < 0) errno = saved;
  return rc;
}

static unsigned long kline_locked_mount_flags(const char *path) {
  unsigned long extra = 0;
  struct statvfs vfs;
  if (statvfs(path, &vfs) == 0) {
    if (vfs.f_flag & ST_NOSUID)     extra |= MS_NOSUID;
    if (vfs.f_flag & ST_NODEV)      extra |= MS_NODEV;
    if (vfs.f_flag & ST_NOEXEC)     extra |= MS_NOEXEC;
    if (vfs.f_flag & ST_NOATIME)    extra |= MS_NOATIME;
    if (vfs.f_flag & ST_NODIRATIME) extra |= MS_NODIRATIME;
    if (vfs.f_flag & ST_RELATIME)   extra |= MS_RELATIME;
  }
  return extra;
}

int kline_mount_tmpfs(const char *target, uint64_t size_bytes) {
  struct stat st;
  if (stat(target, &st) < 0) {
    if (errno == ENOENT) {
      if (kline_mkdir_p(target, 0755) < 0) return -1;
    } else {
      return -1;
    }
  }
  char opts[128];
  if (size_bytes > 0) {
    snprintf(opts, sizeof(opts), "mode=0755,size=%llu", (unsigned long long)size_bytes);
  } else {
    snprintf(opts, sizeof(opts), "mode=0755");
  }
  return mount("tmpfs", target, "tmpfs", MS_NOSUID | MS_NODEV, opts);
}

int kline_mount_bind(const char *src, const char *dst, int readonly) {
  struct stat src_st;
  if (stat(src, &src_st) < 0) {
    return -1;
  }
  int src_is_dir = S_ISDIR(src_st.st_mode);

  struct stat dst_st;
  if (lstat(dst, &dst_st) < 0) {
    if (errno != ENOENT) return -1;
    if (src_is_dir) {
      if (kline_mkdir_p(dst, 0755) < 0) return -1;
    } else {
      if (kline_ensure_parent_dir(dst, 0755) < 0) return -1;
      int fd = open(dst, O_CREAT | O_WRONLY | O_CLOEXEC, 0644);
      if (fd < 0 && errno != EEXIST) return -1;
      if (fd >= 0) close(fd);
    }
  }

  unsigned long bind_flags = src_is_dir ? (MS_BIND | MS_REC) : MS_BIND;
  if (mount(src, dst, NULL, bind_flags, NULL) < 0) {
    return -1;
  }
  if (readonly) {
    /* Preserve locked mount flags inside unprivileged user namespaces. */
    unsigned long extra = kline_locked_mount_flags(dst);
    if (mount(NULL, dst, NULL, MS_BIND | MS_REMOUNT | MS_RDONLY | extra, NULL) < 0) {
      return -1;
    }
  }
  return 0;
}

int kline_mount_symlink(const char *target, const char *linkpath) {
  if (!target || !linkpath || target[0] == '\0' || linkpath[0] == '\0') {
    errno = EINVAL;
    return -1;
  }
  if (kline_ensure_parent_dir(linkpath, 0755) < 0) {
    return -1;
  }
  if (symlink(target, linkpath) == 0) {
    return 0;
  }
  if (errno == EEXIST) {
    char existing[4096];
    ssize_t n = readlink(linkpath, existing, sizeof(existing) - 1);
    if (n >= 0) {
      existing[n] = '\0';
      if (strcmp(existing, target) == 0) {
        return 0;
      }
    }
    errno = EEXIST;
  }
  return -1;
}

int kline_pivot_root(const char *new_root) {
  if (!new_root || new_root[0] == '\0') {
    errno = EINVAL;
    return -1;
  }
  if (chdir(new_root) < 0) return -1;
  if (syscall(SYS_pivot_root, ".", ".") < 0) return -1;
  if (umount2(".", MNT_DETACH) < 0) return -1;
  if (chdir("/") < 0) return -1;
  return 0;
}

int kline_mount_remount_ro(const char *target) {
  if (!target || target[0] == '\0') {
    errno = EINVAL;
    return -1;
  }
  unsigned long extra = kline_locked_mount_flags(target);
  if (mount(NULL, target, NULL, MS_BIND | MS_REMOUNT | MS_RDONLY | extra, NULL) == 0) {
    return 0;
  }
  return mount(NULL, target, NULL, MS_REMOUNT | MS_RDONLY | extra, NULL);
}

int kline_mount_proc(const char *target) {
  if (!target || target[0] == '\0') {
    errno = EINVAL;
    return -1;
  }
  struct stat st;
  if (stat(target, &st) < 0) {
    if (errno == ENOENT) {
      if (kline_mkdir_p(target, 0555) < 0) return -1;
    } else {
      return -1;
    }
  }
  return mount("proc", target, "proc", MS_NOSUID | MS_NODEV | MS_NOEXEC, NULL);
}

int kline_sethostname(const char *name) {
  return sethostname(name, strlen(name));
}

/* Built-in seccomp cBPF profiles (1=no-ptrace, 2=no-io-uring, 3=hardened) */
#if defined(__x86_64__)
#define KLINE_AUDIT_ARCH AUDIT_ARCH_X86_64
#elif defined(__aarch64__)
#define KLINE_AUDIT_ARCH AUDIT_ARCH_AARCH64
#else
#define KLINE_AUDIT_ARCH 0
#endif

#define KLINE_PROF_NO_PTRACE  1u
#define KLINE_PROF_NO_IOURING 2u
#define KLINE_PROF_HARDENED   4u

typedef struct kline_seccomp_rule {
  int nr;
  const char *name;
  uint32_t profiles;
} kline_seccomp_rule;

/* Single source of truth for enforcement, seccomp_unotify auditing, and syscall names. */
static const kline_seccomp_rule kline_seccomp_rules[] = {
#ifdef __NR_ptrace
  { __NR_ptrace,            "ptrace",            KLINE_PROF_NO_PTRACE  | KLINE_PROF_HARDENED },
#endif
#ifdef __NR_process_vm_readv
  { __NR_process_vm_readv,  "process_vm_readv",  KLINE_PROF_NO_PTRACE  | KLINE_PROF_HARDENED },
#endif
#ifdef __NR_process_vm_writev
  { __NR_process_vm_writev, "process_vm_writev", KLINE_PROF_NO_PTRACE  | KLINE_PROF_HARDENED },
#endif
#ifdef __NR_io_uring_setup
  { __NR_io_uring_setup,    "io_uring_setup",    KLINE_PROF_NO_IOURING | KLINE_PROF_HARDENED },
#endif
#ifdef __NR_io_uring_enter
  { __NR_io_uring_enter,    "io_uring_enter",    KLINE_PROF_NO_IOURING | KLINE_PROF_HARDENED },
#endif
#ifdef __NR_io_uring_register
  { __NR_io_uring_register, "io_uring_register", KLINE_PROF_NO_IOURING | KLINE_PROF_HARDENED },
#endif
#ifdef __NR_bpf
  { __NR_bpf,               "bpf",               KLINE_PROF_HARDENED },
#endif
#ifdef __NR_userfaultfd
  { __NR_userfaultfd,       "userfaultfd",       KLINE_PROF_HARDENED },
#endif
#ifdef __NR_kexec_load
  { __NR_kexec_load,        "kexec_load",        KLINE_PROF_HARDENED },
#endif
#ifdef __NR_kexec_file_load
  { __NR_kexec_file_load,   "kexec_file_load",   KLINE_PROF_HARDENED },
#endif
#ifdef __NR_perf_event_open
  { __NR_perf_event_open,   "perf_event_open",   KLINE_PROF_HARDENED },
#endif
#ifdef __NR_init_module
  { __NR_init_module,       "init_module",       KLINE_PROF_HARDENED },
#endif
#ifdef __NR_finit_module
  { __NR_finit_module,      "finit_module",      KLINE_PROF_HARDENED },
#endif
#ifdef __NR_delete_module
  { __NR_delete_module,     "delete_module",     KLINE_PROF_HARDENED },
#endif
#ifdef __NR_reboot
  { __NR_reboot,            "reboot",            KLINE_PROF_HARDENED },
#endif
#ifdef __NR_swapon
  { __NR_swapon,            "swapon",            KLINE_PROF_HARDENED },
#endif
#ifdef __NR_swapoff
  { __NR_swapoff,           "swapoff",           KLINE_PROF_HARDENED },
#endif
#ifdef __NR_mount
  { __NR_mount,             "mount",             KLINE_PROF_HARDENED },
#endif
#ifdef __NR_umount2
  { __NR_umount2,           "umount2",           KLINE_PROF_HARDENED },
#endif
#ifdef __NR_pivot_root
  { __NR_pivot_root,        "pivot_root",        KLINE_PROF_HARDENED },
#endif
#ifdef __NR_open_tree
  { __NR_open_tree,         "open_tree",         KLINE_PROF_HARDENED },
#endif
#ifdef __NR_move_mount
  { __NR_move_mount,        "move_mount",        KLINE_PROF_HARDENED },
#endif
#ifdef __NR_fsopen
  { __NR_fsopen,            "fsopen",            KLINE_PROF_HARDENED },
#endif
#ifdef __NR_fsconfig
  { __NR_fsconfig,          "fsconfig",          KLINE_PROF_HARDENED },
#endif
#ifdef __NR_fsmount
  { __NR_fsmount,           "fsmount",           KLINE_PROF_HARDENED },
#endif
#ifdef __NR_fspick
  { __NR_fspick,            "fspick",            KLINE_PROF_HARDENED },
#endif
#ifdef __NR_mount_setattr
  { __NR_mount_setattr,     "mount_setattr",     KLINE_PROF_HARDENED },
#endif
#ifdef __NR_unshare
  { __NR_unshare,           "unshare",           KLINE_PROF_HARDENED },
#endif
#ifdef __NR_setns
  { __NR_setns,             "setns",             KLINE_PROF_HARDENED },
#endif
#ifdef __NR_pidfd_getfd
  { __NR_pidfd_getfd,       "pidfd_getfd",       KLINE_PROF_HARDENED },
#endif
#ifdef __NR_open_by_handle_at
  { __NR_open_by_handle_at, "open_by_handle_at", KLINE_PROF_HARDENED },
#endif
#ifdef __NR_keyctl
  { __NR_keyctl,            "keyctl",            KLINE_PROF_HARDENED },
#endif
#ifdef __NR_add_key
  { __NR_add_key,           "add_key",           KLINE_PROF_HARDENED },
#endif
#ifdef __NR_request_key
  { __NR_request_key,       "request_key",       KLINE_PROF_HARDENED },
#endif
#ifdef __NR_kcmp
  { __NR_kcmp,              "kcmp",              KLINE_PROF_HARDENED },
#endif
#ifdef __NR_syslog
  { __NR_syslog,            "syslog",            KLINE_PROF_HARDENED },
#endif
#ifdef __NR_acct
  { __NR_acct,              "acct",              KLINE_PROF_HARDENED },
#endif
#ifdef __NR_quotactl
  { __NR_quotactl,          "quotactl",          KLINE_PROF_HARDENED },
#endif
  /* Opt-in syscalls (profiles = 0): enabled only when listed in deny=[...] */
#ifdef __NR_clone3
  { __NR_clone3,            "clone3",            0 },
#endif
#ifdef __NR_chroot
  { __NR_chroot,            "chroot",            0 },
#endif
#ifdef __NR_name_to_handle_at
  { __NR_name_to_handle_at, "name_to_handle_at", 0 },
#endif
#ifdef __NR_pkey_alloc
  { __NR_pkey_alloc,        "pkey_alloc",        0 },
#endif
#ifdef __NR_pkey_free
  { __NR_pkey_free,         "pkey_free",         0 },
#endif
#ifdef __NR_pkey_mprotect
  { __NR_pkey_mprotect,     "pkey_mprotect",     0 },
#endif
#ifdef __NR_settimeofday
  { __NR_settimeofday,      "settimeofday",      0 },
#endif
#ifdef __NR_clock_settime
  { __NR_clock_settime,     "clock_settime",     0 },
#endif
#ifdef __NR_adjtimex
  { __NR_adjtimex,          "adjtimex",          0 },
#endif
#ifdef __NR_clock_adjtime
  { __NR_clock_adjtime,     "clock_adjtime",     0 },
#endif
#ifdef __NR_sethostname
  { __NR_sethostname,       "sethostname",       0 },
#endif
#ifdef __NR_setdomainname
  { __NR_setdomainname,     "setdomainname",     0 },
#endif
#ifdef __NR_ioperm
  { __NR_ioperm,            "ioperm",            0 },
#endif
#ifdef __NR_iopl
  { __NR_iopl,              "iopl",              0 },
#endif
#ifdef __NR_mbind
  { __NR_mbind,             "mbind",             0 },
#endif
#ifdef __NR_set_mempolicy
  { __NR_set_mempolicy,     "set_mempolicy",     0 },
#endif
#ifdef __NR_move_pages
  { __NR_move_pages,        "move_pages",        0 },
#endif
#ifdef __NR_migrate_pages
  { __NR_migrate_pages,     "migrate_pages",     0 },
#endif
#ifdef __NR_vhangup
  { __NR_vhangup,           "vhangup",           0 },
#endif
#ifdef __NR_socket
  { __NR_socket,            "socket",            0 },
#endif
#ifdef __NR_execveat
  { __NR_execveat,          "execveat",          0 },
#endif
#ifdef __NR_memfd_create
  { __NR_memfd_create,      "memfd_create",      0 },
#endif
#ifdef __NR_fork
  { __NR_fork,              "fork",              0 },
#endif
#ifdef __NR_vfork
  { __NR_vfork,             "vfork",             0 },
#endif
  { -1, NULL, 0 }
};

static int kline_lookup_syscall_nr(const char *name) {
  if (!name) return -1;
  for (size_t i = 0; kline_seccomp_rules[i].nr >= 0; i++) {
    if (strcmp(kline_seccomp_rules[i].name, name) == 0) {
      return kline_seccomp_rules[i].nr;
    }
  }
  return -1;
}

static uint32_t profile_id_to_bit(int profile_id) {
  switch (profile_id) {
    case 1: return KLINE_PROF_NO_PTRACE;
    case 2: return KLINE_PROF_NO_IOURING;
    case 3: return KLINE_PROF_HARDENED;
    default: return 0;
  }
}

#if KLINE_AUDIT_ARCH != 0
static int emit_net_addr_check(
    struct sock_filter *f,
    size_t *n,
    size_t cap,
    uint32_t nr,
    unsigned addrlen_arg_idx) {
  if (*n + 6 >= cap) {
    errno = EOVERFLOW;
    return -1;
  }
  f[(*n)++] = (struct sock_filter)BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, nr, 0, 5);
  f[(*n)++] = (struct sock_filter)BPF_STMT(
      BPF_LD | BPF_W | BPF_ABS,
      (uint32_t)(offsetof(struct seccomp_data, args) + addrlen_arg_idx * sizeof(uint64_t)));
  f[(*n)++] = (struct sock_filter)BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, (uint32_t)sizeof(struct sockaddr_in), 1, 0);
  f[(*n)++] = (struct sock_filter)BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, (uint32_t)sizeof(struct sockaddr_in6), 0, 1);
  f[(*n)++] = (struct sock_filter)BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_USER_NOTIF);
  f[(*n)++] = (struct sock_filter)BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW);
  return 0;
}

static int build_seccomp_profile_bpf(
    struct sock_filter *filter,
    size_t cap,
    int profile_id,
    const char *const *deny_names,
    int n_deny,
    int audit_net,
    uint32_t deny_action,
    size_t *out_len) {
  uint32_t prof_bit = (profile_id == 0) ? 0 : profile_id_to_bit(profile_id);
  if ((profile_id != 0 && prof_bit == 0) || (profile_id == 0 && n_deny <= 0)) {
    errno = EINVAL;
    return -1;
  }

  size_t n = 0;
  if (n + 5 >= cap) {
    errno = EOVERFLOW;
    return -1;
  }

  /* Verify native architecture to defeat 32-bit compat syscall table confusion. */
  filter[n++] = (struct sock_filter)BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, arch));
  filter[n++] = (struct sock_filter)BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, KLINE_AUDIT_ARCH, 1, 0);
  filter[n++] = (struct sock_filter)BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | (EPERM & SECCOMP_RET_DATA));
  filter[n++] = (struct sock_filter)BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, nr));

  if (audit_net) {
#ifdef __NR_connect
    if (emit_net_addr_check(filter, &n, cap, __NR_connect, 2) < 0) return -1;
#endif
#ifdef __NR_bind
    if (emit_net_addr_check(filter, &n, cap, __NR_bind, 2) < 0) return -1;
#endif
#ifdef __NR_sendto
    if (emit_net_addr_check(filter, &n, cap, __NR_sendto, 5) < 0) return -1;
#endif
  }

  int emitted[128];
  int n_emitted = 0;

  if (prof_bit != 0) {
    for (size_t i = 0; kline_seccomp_rules[i].nr >= 0; i++) {
      if (kline_seccomp_rules[i].profiles & prof_bit) {
        if (n + 3 >= cap || n_emitted >= 128) {
          errno = EOVERFLOW;
          return -1;
        }
        int nr = kline_seccomp_rules[i].nr;
        emitted[n_emitted++] = nr;
        filter[n++] = (struct sock_filter)BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, (uint32_t)nr, 0, 1);
        filter[n++] = (struct sock_filter)BPF_STMT(BPF_RET | BPF_K, deny_action);
      }
    }
  }

  for (int i = 0; i < n_deny; i++) {
    int nr = kline_lookup_syscall_nr(deny_names[i]);
    if (nr < 0) {
      errno = EINVAL;
      return -1;
    }
    int dup = 0;
    for (int j = 0; j < n_emitted; j++) {
      if (emitted[j] == nr) {
        dup = 1;
        break;
      }
    }
    if (dup) continue;
    if (n + 3 >= cap || n_emitted >= 128) {
      errno = EOVERFLOW;
      return -1;
    }
    emitted[n_emitted++] = nr;
    filter[n++] = (struct sock_filter)BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, (uint32_t)nr, 0, 1);
    filter[n++] = (struct sock_filter)BPF_STMT(BPF_RET | BPF_K, deny_action);
  }

  filter[n++] = (struct sock_filter)BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW);
  *out_len = n;
  return 0;
}
#endif

int kline_seccomp_apply(int profile_id, const char *const *deny_names, int n_deny) {
#if KLINE_AUDIT_ARCH == 0
  (void)profile_id;
  (void)deny_names;
  (void)n_deny;
  errno = ENOSYS;
  return -1;
#else
  struct sock_filter filter[256];
  size_t n = 0;
  if (build_seccomp_profile_bpf(
          filter, 256, profile_id, deny_names, n_deny, 0,
          SECCOMP_RET_ERRNO | (EPERM & SECCOMP_RET_DATA), &n) < 0) {
    return -1;
  }
  struct sock_fprog prog;
  prog.len = (unsigned short)n;
  prog.filter = filter;
  return prctl(PR_SET_SECCOMP, SECCOMP_MODE_FILTER, &prog);
#endif
}

int kline_seccomp_profile(int profile_id) {
  return kline_seccomp_apply(profile_id, NULL, 0);
}

/* ------------------------------------------------------------------------- */
/* Audited seccomp_unotify runtime denial capture (cold-path only)           */

/*
 * Relocate an internal CLOEXEC fd away from low user-script fd numbers (0..31)
 * while staying within the process's RLIMIT_NOFILE soft limit.
 * If relocation succeeds, closes `fd` and returns the new fd; otherwise
 * returns `fd` unchanged (never fails on valid `fd`).
 */
int kline_relocate_high_cloexec(int fd) {
  if (fd < 0) return fd;
  struct rlimit rl;
  int top = 1020;
  if (getrlimit(RLIMIT_NOFILE, &rl) == 0 && rl.rlim_cur != RLIM_INFINITY) {
    if (rl.rlim_cur <= 40) return fd;
    if (rl.rlim_cur - 4 < (rlim_t)top) {
      top = (int)(rl.rlim_cur - 4);
    }
  }
  for (int cand = top; cand >= 32; cand--) {
    if (cand == fd) continue;
    if (fcntl(cand, F_GETFD) < 0 && errno == EBADF) {
      int nfd = dup3(fd, cand, O_CLOEXEC);
      if (nfd >= 0) {
        close(fd);
        return nfd;
      }
    }
  }
  return fd;
}

/*
 * Duplicate an internal CLOEXEC fd to an unused slot (preferring a high slot)
 * WITHOUT closing `fd`, so the caller may safely close or dup2 over `fd`.
 */
int kline_dup_cloexec_preserve(int fd) {
  if (fd < 0) {
    errno = EBADF;
    return -1;
  }
  int duped = fcntl(fd, F_DUPFD_CLOEXEC, 3);
  if (duped < 0) return -1;
  return kline_relocate_high_cloexec(duped);
}

int kline_socketpair_cloexec(int *out_sv0, int *out_sv1) {
  int sv[2] = {-1, -1};
  if (socketpair(AF_UNIX, SOCK_SEQPACKET | SOCK_CLOEXEC, 0, sv) < 0) {
    return -1;
  }
  *out_sv0 = sv[0];
  *out_sv1 = sv[1];
  return 0;
}

int kline_audit_memfd(void) {
  return memfd_create("kline-audit", MFD_CLOEXEC);
}

int kline_send_fd(int sock_fd, int fd_to_send) {
  char dummy = 'K';
  struct iovec iov;
  iov.iov_base = &dummy;
  iov.iov_len = 1;

  union {
    struct cmsghdr hdr;
    char buf[CMSG_SPACE(sizeof(int))];
  } cmsg_u;
  memset(&cmsg_u, 0, sizeof(cmsg_u));

  struct msghdr msg;
  memset(&msg, 0, sizeof(msg));
  msg.msg_iov = &iov;
  msg.msg_iovlen = 1;
  msg.msg_control = cmsg_u.buf;
  msg.msg_controllen = sizeof(cmsg_u.buf);

  struct cmsghdr *cmsg = CMSG_FIRSTHDR(&msg);
  cmsg->cmsg_level = SOL_SOCKET;
  cmsg->cmsg_type = SCM_RIGHTS;
  cmsg->cmsg_len = CMSG_LEN(sizeof(int));
  memcpy(CMSG_DATA(cmsg), &fd_to_send, sizeof(int));

  ssize_t rc;
  do {
    rc = sendmsg(sock_fd, &msg, MSG_NOSIGNAL);
  } while (rc < 0 && errno == EINTR);
  return (rc < 0) ? -1 : 0;
}

/*
 * Non-blocking receive of one SCM_RIGHTS fd over SOCK_SEQPACKET.
 * Returns:
 *   1  if an fd was received (stored in *out_fd)
 *   0  if no message is currently queued (EAGAIN/EWOULDBLOCK)
 *  -1  on peer EOF or fatal error
 */
static int kline_recv_fd_nb(int sock_fd, int *out_fd) {
  char dummy = 0;
  struct iovec iov;
  iov.iov_base = &dummy;
  iov.iov_len = 1;

  union {
    struct cmsghdr hdr;
    char buf[CMSG_SPACE(sizeof(int))];
  } cmsg_u;
  memset(&cmsg_u, 0, sizeof(cmsg_u));

  struct msghdr msg;
  memset(&msg, 0, sizeof(msg));
  msg.msg_iov = &iov;
  msg.msg_iovlen = 1;
  msg.msg_control = cmsg_u.buf;
  msg.msg_controllen = sizeof(cmsg_u.buf);

  ssize_t rc;
  do {
    rc = recvmsg(sock_fd, &msg, MSG_CMSG_CLOEXEC | MSG_DONTWAIT);
  } while (rc < 0 && errno == EINTR);
  if (rc < 0) {
    if (errno == EAGAIN || errno == EWOULDBLOCK) return 0;
    return -1;
  }
  if (rc == 0) {
    return -1;
  }

  for (struct cmsghdr *cmsg = CMSG_FIRSTHDR(&msg); cmsg != NULL; cmsg = CMSG_NXTHDR(&msg, cmsg)) {
    if (cmsg->cmsg_level == SOL_SOCKET && cmsg->cmsg_type == SCM_RIGHTS &&
        cmsg->cmsg_len >= CMSG_LEN(sizeof(int))) {
      int fd = -1;
      memcpy(&fd, CMSG_DATA(cmsg), sizeof(int));
      if (fd >= 0) {
        *out_fd = fd;
        return 1;
      }
    }
  }
  return 0;
}

static const char *kline_syscall_name(int nr) {
  for (size_t i = 0; kline_seccomp_rules[i].nr >= 0; i++) {
    if (kline_seccomp_rules[i].nr == nr) return kline_seccomp_rules[i].name;
  }
#ifdef __NR_connect
  if (nr == __NR_connect) return "connect";
#endif
#ifdef __NR_bind
  if (nr == __NR_bind) return "bind";
#endif
#ifdef __NR_sendto
  if (nr == __NR_sendto) return "sendto";
#endif
  return "unknown";
}

/*
 * Install a built-in seccomp profile with SECCOMP_FILTER_FLAG_NEW_LISTENER so
 * denied syscalls (and IPv4/IPv6 connect/bind/sendto when audit_net != 0)
 * notify the parent supervisor for runtime capability denial capture.
 * Returns the listener fd (>= 0) on success, or -1 with errno on failure.
 */
int kline_seccomp_apply_unotify(
    int profile_id,
    const char *const *deny_names,
    int n_deny,
    int audit_net) {
#if KLINE_AUDIT_ARCH == 0 || !defined(SECCOMP_FILTER_FLAG_NEW_LISTENER) || !defined(SECCOMP_RET_USER_NOTIF) || !defined(__NR_seccomp)
  (void)profile_id;
  (void)deny_names;
  (void)n_deny;
  (void)audit_net;
  errno = ENOSYS;
  return -1;
#else
  struct sock_filter filter[256];
  size_t n = 0;
  if (build_seccomp_profile_bpf(
          filter, 256, profile_id, deny_names, n_deny, audit_net,
          SECCOMP_RET_USER_NOTIF, &n) < 0) {
    return -1;
  }
  struct sock_fprog prog;
  prog.len = (unsigned short)n;
  prog.filter = filter;
  return (int)syscall(__NR_seccomp, SECCOMP_SET_MODE_FILTER, SECCOMP_FILTER_FLAG_NEW_LISTENER, &prog);
#endif
}

int kline_seccomp_profile_unotify(int profile_id, int audit_net) {
  return kline_seccomp_apply_unotify(profile_id, NULL, 0, audit_net);
}

static void read_proc_comm(pid_t pid, char *out, size_t out_sz) {
  char path[64];
  snprintf(path, sizeof(path), "/proc/%ld/comm", (long)pid);
  int fd = open(path, O_RDONLY | O_CLOEXEC);
  if (fd < 0) {
    snprintf(out, out_sz, "pid-%ld", (long)pid);
    return;
  }
  ssize_t r = read(fd, out, out_sz - 1);
  close(fd);
  if (r <= 0) {
    snprintf(out, out_sz, "pid-%ld", (long)pid);
    return;
  }
  out[r] = '\0';
  for (size_t i = 0; out[i] != '\0'; i++) {
    if (out[i] == '\n' || out[i] == '\r' || out[i] == '\t') {
      out[i] = '\0';
      break;
    }
  }
  if (out[0] == '\0') {
    snprintf(out, out_sz, "pid-%ld", (long)pid);
  }
}

#define KLINE_MAX_AUDIT_EVENTS 128

typedef struct kline_audit_log {
  int out_fd;
  int count;
  uint64_t seen[KLINE_MAX_AUDIT_EVENTS];
} kline_audit_log;

static uint64_t fnv1a_64(const char *s) {
  uint64_t h = 14695981039346656037ULL;
  for (const unsigned char *p = (const unsigned char *)s; *p != '\0'; p++) {
    h ^= (uint64_t)(*p);
    h *= 1099511628211ULL;
  }
  return h;
}

static void write_audit_line(kline_audit_log *log, const char *line) {
  if (!log || log->out_fd < 0 || log->count >= KLINE_MAX_AUDIT_EVENTS) return;
  uint64_t h = fnv1a_64(line);
  for (int i = 0; i < log->count; i++) {
    if (log->seen[i] == h) return;
  }
  log->seen[log->count++] = h;
  size_t len = strlen(line);
  size_t off = 0;
  while (off < len) {
    ssize_t w = write(log->out_fd, line + off, len - off);
    if (w < 0) {
      if (errno == EINTR) continue;
      return;
    }
    off += (size_t)w;
  }
}

#if defined(SECCOMP_IOCTL_NOTIF_RECV) && defined(SECCOMP_IOCTL_NOTIF_SEND) && defined(SECCOMP_USER_NOTIF_FLAG_CONTINUE)
static void handle_seccomp_notif(int notif_fd, kline_audit_log *log) {
  struct seccomp_notif req;
  struct seccomp_notif_resp resp;
  memset(&req, 0, sizeof(req));
  memset(&resp, 0, sizeof(resp));

  if (ioctl(notif_fd, SECCOMP_IOCTL_NOTIF_RECV, &req) < 0) {
    return;
  }

  char comm[64];
  read_proc_comm((pid_t)req.pid, comm, sizeof(comm));
  resp.id = req.id;

  int is_net_call = 0;
  uint64_t remote_ptr = 0;
  uint64_t addr_len = 0;
  const char *op_prefix = "";
#ifdef __NR_connect
  if (req.data.nr == __NR_connect) {
    is_net_call = 1;
    remote_ptr = req.data.args[1];
    addr_len = req.data.args[2];
    op_prefix = "";
  }
#endif
#ifdef __NR_bind
  if (!is_net_call && req.data.nr == __NR_bind) {
    is_net_call = 1;
    remote_ptr = req.data.args[1];
    addr_len = req.data.args[2];
    op_prefix = "bind:";
  }
#endif
#ifdef __NR_sendto
  if (!is_net_call && req.data.nr == __NR_sendto) {
    is_net_call = 1;
    remote_ptr = req.data.args[4];
    addr_len = req.data.args[5];
    op_prefix = "sendto:";
  }
#endif

  if (is_net_call) {
    char addr_buf[128] = "";
    int log_it = (remote_ptr != 0);
    if (log_it && addr_len >= sizeof(struct sockaddr_in) && addr_len <= sizeof(struct sockaddr_storage)) {
      if (ioctl(notif_fd, SECCOMP_IOCTL_NOTIF_ID_VALID, &req.id) == 0) {
        struct sockaddr_storage ss;
        memset(&ss, 0, sizeof(ss));
        struct iovec local_iov = { .iov_base = &ss, .iov_len = (size_t)addr_len };
        struct iovec remote_iov = { .iov_base = (void *)(uintptr_t)remote_ptr, .iov_len = (size_t)addr_len };
        ssize_t nread = process_vm_readv((pid_t)req.pid, &local_iov, 1, &remote_iov, 1, 0);
        if (nread >= (ssize_t)sizeof(struct sockaddr_in) &&
            ioctl(notif_fd, SECCOMP_IOCTL_NOTIF_ID_VALID, &req.id) == 0) {
          if (ss.ss_family == AF_INET) {
            struct sockaddr_in *sin = (struct sockaddr_in *)&ss;
            char ip[INET_ADDRSTRLEN] = "";
            if (inet_ntop(AF_INET, &sin->sin_addr, ip, sizeof(ip))) {
              snprintf(addr_buf, sizeof(addr_buf), "%s%s:%u", op_prefix, ip, (unsigned)ntohs(sin->sin_port));
            }
          } else if (ss.ss_family == AF_INET6 && nread >= (ssize_t)sizeof(struct sockaddr_in6)) {
            struct sockaddr_in6 *sin6 = (struct sockaddr_in6 *)&ss;
            char ip[INET6_ADDRSTRLEN] = "";
            if (inet_ntop(AF_INET6, &sin6->sin6_addr, ip, sizeof(ip))) {
              snprintf(addr_buf, sizeof(addr_buf), "%s[%s]:%u", op_prefix, ip, (unsigned)ntohs(sin6->sin6_port));
            }
          } else {
            /* Non-IP family (e.g. AF_UNIX accidentally 16/28 bytes): do not log as net denial. */
            log_it = 0;
          }
        } else {
          /* process_vm_readv unavailable (e.g. dumpable=0); infer IPv4/IPv6 from addrlen. */
          snprintf(addr_buf, sizeof(addr_buf), "%s%s", op_prefix,
                   (addr_len == sizeof(struct sockaddr_in6)) ? "ipv6" : "ipv4");
        }
      }
    }
    if (log_it) {
      char line[256];
      snprintf(line, sizeof(line), "net\t%s\t%s\n", comm, addr_buf);
      write_audit_line(log, line);
    }
    /* Continue into kernel so NsNet + Landlock enforce the real network denial. */
    resp.error = 0;
    resp.val = 0;
    resp.flags = SECCOMP_USER_NOTIF_FLAG_CONTINUE;
    (void)ioctl(notif_fd, SECCOMP_IOCTL_NOTIF_SEND, &resp);
    return;
  }

  /* Denied seccomp syscall: record and enforce exact -EPERM. */
  {
    const char *sname = kline_syscall_name((int)req.data.nr);
    char line[256];
    snprintf(line, sizeof(line), "seccomp\t%s\t%d\t%s\n", sname, (int)req.data.nr, comm);
    write_audit_line(log, line);
  }
  resp.error = -EPERM;
  resp.val = 0;
  resp.flags = 0;
  (void)ioctl(notif_fd, SECCOMP_IOCTL_NOTIF_SEND, &resp);
}
#endif

/*
 * Supervise child `pid` while simultaneously receiving any number of seccomp
 * user-notification listener fds over `sock_fd` (from the main process and/or
 * sandboxed sub-blocks like `guard`/`defer`) and recording runtime denials
 * into `out_fd`. Always reaps `pid` and stores normalized exit code in *out_code.
 */
#define KLINE_MAX_AUDIT_NOTIFS 64

static void drain_audit_sock(int sock_fd, int *sock_open, int *notif_fds, int *n_notifs) {
  while (*sock_open) {
    int rfd = -1;
    int st = kline_recv_fd_nb(sock_fd, &rfd);
    if (st == 1) {
      if (*n_notifs < KLINE_MAX_AUDIT_NOTIFS) {
        notif_fds[(*n_notifs)++] = rfd;
      } else {
        close(rfd);
      }
    } else if (st == 0) {
      break;
    } else {
      *sock_open = 0;
      break;
    }
  }
}

int kline_wait_pid_audited(pid_t pid, int sock_fd, int out_fd, int *out_code) {
  int pfd = (int)syscall(__NR_pidfd_open, pid, 0);
  if (pfd < 0) {
    if (errno == ESRCH) {
      int wstatus = 0;
      if (waitpid(pid, &wstatus, 0) < 0) return -1;
      *out_code = normalize_wstatus(wstatus);
      return 0;
    }
    return -1;
  }

  int notif_fds[KLINE_MAX_AUDIT_NOTIFS];
  int n_notifs = 0;
  int sock_open = (sock_fd >= 0);
  kline_audit_log log;
  memset(&log, 0, sizeof(log));
  log.out_fd = out_fd;

  for (;;) {
    struct pollfd pfds[2 + KLINE_MAX_AUDIT_NOTIFS];
    nfds_t nfds = 0;

    pfds[nfds].fd = pfd;
    pfds[nfds].events = POLLIN;
    pfds[nfds].revents = 0;
    nfds++;

    int sock_idx = -1;
    if (sock_open) {
      sock_idx = (int)nfds;
      pfds[nfds].fd = sock_fd;
      pfds[nfds].events = POLLIN;
      pfds[nfds].revents = 0;
      nfds++;
    }

    int notif_base = (int)nfds;
    for (int i = 0; i < n_notifs; i++) {
      pfds[nfds].fd = notif_fds[i];
      pfds[nfds].events = POLLIN;
      pfds[nfds].revents = 0;
      nfds++;
    }

    int prc = poll(pfds, nfds, -1);
    if (prc < 0) {
      if (errno == EINTR) continue;
      int saved = errno;
      for (int i = 0; i < n_notifs; i++) close(notif_fds[i]);
      close(pfd);
      errno = saved;
      return -1;
    }

    if (sock_idx >= 0) {
      short rev = pfds[sock_idx].revents;
      if (rev & POLLIN) {
        drain_audit_sock(sock_fd, &sock_open, notif_fds, &n_notifs);
      } else if (rev & (POLLHUP | POLLERR)) {
        sock_open = 0;
      }
    }

#if defined(SECCOMP_IOCTL_NOTIF_RECV) && defined(SECCOMP_IOCTL_NOTIF_SEND) && defined(SECCOMP_USER_NOTIF_FLAG_CONTINUE)
    int w = 0;
    for (int i = 0; i < n_notifs; i++) {
      short rev = (i < (int)nfds - notif_base) ? pfds[notif_base + i].revents : 0;
      if (rev & POLLIN) {
        handle_seccomp_notif(notif_fds[i], &log);
      }
      if (rev & (POLLHUP | POLLERR)) {
        close(notif_fds[i]);
      } else {
        notif_fds[w++] = notif_fds[i];
      }
    }
    n_notifs = w;
#endif

    if (pfds[0].revents & POLLIN) {
      /* Perform one final non-blocking drain in case a notification arrived
         just before child exit. */
      if (sock_open) {
        drain_audit_sock(sock_fd, &sock_open, notif_fds, &n_notifs);
      }
#if defined(SECCOMP_IOCTL_NOTIF_RECV) && defined(SECCOMP_IOCTL_NOTIF_SEND) && defined(SECCOMP_USER_NOTIF_FLAG_CONTINUE)
      if (n_notifs > 0) {
        struct pollfd drain_pfds[KLINE_MAX_AUDIT_NOTIFS];
        for (int i = 0; i < n_notifs; i++) {
          drain_pfds[i].fd = notif_fds[i];
          drain_pfds[i].events = POLLIN;
          drain_pfds[i].revents = 0;
        }
        if (poll(drain_pfds, (nfds_t)n_notifs, 0) > 0) {
          for (int i = 0; i < n_notifs; i++) {
            if (drain_pfds[i].revents & POLLIN) {
              handle_seccomp_notif(notif_fds[i], &log);
            }
          }
        }
      }
#endif
      int wstatus = 0;
      while (waitpid(pid, &wstatus, 0) < 0 && errno == EINTR) {}
      for (int i = 0; i < n_notifs; i++) close(notif_fds[i]);
      close(pfd);
      *out_code = normalize_wstatus(wstatus);
      return 0;
    }
  }
}

int kline_seccomp_file(const char *path) {
  int fd = open(path, O_RDONLY | O_CLOEXEC);
  if (fd < 0) return -1;
  struct stat st;
  if (fstat(fd, &st) < 0) {
    int saved = errno;
    close(fd);
    errno = saved;
    return -1;
  }
  if (st.st_size <= 0 || (st.st_size % (off_t)sizeof(struct sock_filter)) != 0 ||
      st.st_size > (off_t)(4096 * sizeof(struct sock_filter))) {
    close(fd);
    errno = EINVAL;
    return -1;
  }
  size_t sz = (size_t)st.st_size;
  struct sock_filter *buf = malloc(sz);
  if (!buf) {
    close(fd);
    errno = ENOMEM;
    return -1;
  }
  size_t off = 0;
  while (off < sz) {
    ssize_t r = read(fd, ((char *)buf) + off, sz - off);
    if (r <= 0) {
      if (r < 0 && errno == EINTR) continue;
      int saved = (r < 0) ? errno : EIO;
      free(buf);
      close(fd);
      errno = saved;
      return -1;
    }
    off += (size_t)r;
  }
  close(fd);

  struct sock_fprog prog;
  prog.len = (unsigned short)(sz / sizeof(struct sock_filter));
  prog.filter = buf;
  int rc = prctl(PR_SET_SECCOMP, SECCOMP_MODE_FILTER, &prog);
  int saved = errno;
  free(buf);
  if (rc < 0) {
    errno = saved;
    return -1;
  }
  return 0;
}

int kline_cgroup_enter(const char *cg_dir) {
  size_t len = strlen(cg_dir) + 16;
  char *path = malloc(len);
  if (!path) { errno = ENOMEM; return -1; }
  snprintf(path, len, "%s/cgroup.procs", cg_dir);
  int rc = write_proc_str(path, "0\n");
  int saved = errno;
  free(path);
  if (rc < 0) errno = saved;
  return rc;
}

int kline_cgroup_kill(const char *cg_dir) {
  size_t len = strlen(cg_dir) + 16;
  char *path = malloc(len);
  if (!path) { errno = ENOMEM; return -1; }
  snprintf(path, len, "%s/cgroup.kill", cg_dir);
  int rc = write_proc_str(path, "1\n");
  int saved = errno;
  free(path);
  if (rc < 0) errno = saved;
  return rc;
}

/* ---------------------------------------------------------------------------
 * Interactive TTY, raw termios, signalfd(SIGCHLD) & resumable audit/job shims
 * --------------------------------------------------------------------------- */

static int kline_tty_saved = 0;
static pid_t kline_saved_fg_pgrp = -1;
static pid_t kline_saved_self_pgrp = -1;
static int kline_changed_self_pgrp = 0;
static struct termios kline_saved_termios;
static int kline_termios_saved = 0;
static sigset_t kline_saved_sigmask;
static int kline_sigmask_saved = 0;
static int kline_sigchld_fd = -1;
static struct sigaction kline_sa_int;
static struct sigaction kline_sa_quit;
static struct sigaction kline_sa_tstp;
static struct sigaction kline_sa_ttin;
static struct sigaction kline_sa_ttou;

static void set_sig_disp(int sig, void (*handler)(int), struct sigaction *old_sa) {
  struct sigaction sa;
  memset(&sa, 0, sizeof(sa));
  sa.sa_handler = handler;
  sigemptyset(&sa.sa_mask);
  sa.sa_flags = 0;
  (void)sigaction(sig, &sa, old_sa);
}

static void drain_sigchld_fd_one(int sfd) {
  if (sfd < 0) return;
  struct signalfd_siginfo infos[16];
  while (read(sfd, infos, sizeof(infos)) > 0) {}
}

void kline_child_reset_sigmask(void) {
  if (kline_sigchld_fd >= 0) {
    close(kline_sigchld_fd);
    kline_sigchld_fd = -1;
  }
  if (kline_sigmask_saved) {
    (void)sigprocmask(SIG_SETMASK, &kline_saved_sigmask, NULL);
    kline_sigmask_saved = 0;
  }
}

int kline_tty_init_shell(void) {
  /* Always block SIGCHLD into a high CLOEXEC signalfd so job control
     (WUNTRACED + background reaping) works both on TTYs and in non-TTY tests. */
  if (!kline_sigmask_saved) {
    sigset_t blk;
    sigemptyset(&blk);
    sigaddset(&blk, SIGCHLD);
    if (sigprocmask(SIG_BLOCK, &blk, &kline_saved_sigmask) == 0) {
      kline_sigmask_saved = 1;
      int sfd = signalfd(-1, &blk, SFD_NONBLOCK | SFD_CLOEXEC);
      if (sfd >= 0) {
        kline_sigchld_fd = kline_relocate_high_cloexec(sfd);
      }
    }
  }

  if (!isatty(STDIN_FILENO)) {
    return 0;
  }
  if (!kline_termios_saved) {
    if (tcgetattr(STDIN_FILENO, &kline_saved_termios) == 0) {
      kline_termios_saved = 1;
    }
  }
  pid_t fg = tcgetpgrp(STDIN_FILENO);
  pid_t self_pgrp = getpgrp();
  if (!kline_tty_saved) {
    kline_saved_fg_pgrp = fg;
    kline_saved_self_pgrp = self_pgrp;
    kline_changed_self_pgrp = 0;
    set_sig_disp(SIGINT,  SIG_IGN, &kline_sa_int);
    set_sig_disp(SIGQUIT, SIG_IGN, &kline_sa_quit);
    set_sig_disp(SIGTSTP, SIG_IGN, &kline_sa_tstp);
    set_sig_disp(SIGTTIN, SIG_IGN, &kline_sa_ttin);
    set_sig_disp(SIGTTOU, SIG_IGN, &kline_sa_ttou);
    kline_tty_saved = 1;
  }
  /* Only create a new process group when not already in the foreground pgrp,
     so embedded callers launched inside a wrapper pgrp are never stranded in
     a background pgrp when kline_tty_restore_shell() returns control. */
  if (fg != self_pgrp) {
    if (setpgid(0, 0) == 0) {
      kline_changed_self_pgrp = 1;
    }
    (void)tcsetpgrp(STDIN_FILENO, getpgrp());
  }
  return 1;
}

int kline_tty_restore_shell(void) {
  if (kline_termios_saved && isatty(STDIN_FILENO)) {
    (void)tcsetattr(STDIN_FILENO, TCSADRAIN, &kline_saved_termios);
  }
  kline_termios_saved = 0;

  if (kline_tty_saved) {
    if (kline_changed_self_pgrp && kline_saved_self_pgrp > 0) {
      (void)setpgid(0, kline_saved_self_pgrp);
    }
    if (kline_saved_fg_pgrp > 0 && isatty(STDIN_FILENO)) {
      (void)tcsetpgrp(STDIN_FILENO, kline_saved_fg_pgrp);
    }
    (void)sigaction(SIGINT,  &kline_sa_int,  NULL);
    (void)sigaction(SIGQUIT, &kline_sa_quit, NULL);
    (void)sigaction(SIGTSTP, &kline_sa_tstp, NULL);
    (void)sigaction(SIGTTIN, &kline_sa_ttin, NULL);
    (void)sigaction(SIGTTOU, &kline_sa_ttou, NULL);
    kline_tty_saved = 0;
    kline_saved_fg_pgrp = -1;
    kline_saved_self_pgrp = -1;
    kline_changed_self_pgrp = 0;
  }

  if (kline_sigchld_fd >= 0) {
    close(kline_sigchld_fd);
    kline_sigchld_fd = -1;
  }
  if (kline_sigmask_saved) {
    (void)sigprocmask(SIG_SETMASK, &kline_saved_sigmask, NULL);
    kline_sigmask_saved = 0;
  }
  return 0;
}

int kline_tty_set_raw(void) {
  if (!kline_termios_saved || !isatty(STDIN_FILENO)) {
    return 0;
  }
  struct termios raw = kline_saved_termios;
  raw.c_iflag &= ~(tcflag_t)(ICRNL | IXON | BRKINT | INPCK | ISTRIP);
  raw.c_lflag &= ~(tcflag_t)(ECHO | ICANON | IEXTEN | ISIG);
  raw.c_cc[VMIN] = 1;
  raw.c_cc[VTIME] = 0;
  return tcsetattr(STDIN_FILENO, TCSADRAIN, &raw);
}

int kline_tty_set_cooked(void) {
  if (!kline_termios_saved || !isatty(STDIN_FILENO)) {
    return 0;
  }
  return tcsetattr(STDIN_FILENO, TCSADRAIN, &kline_saved_termios);
}

int kline_tty_get_cols(void) {
  struct winsize ws;
  memset(&ws, 0, sizeof(ws));
  if (isatty(STDIN_FILENO) && ioctl(STDIN_FILENO, TIOCGWINSZ, &ws) == 0 && ws.ws_col > 0) {
    return (int)ws.ws_col;
  }
  return 80;
}

void *kline_termios_alloc_capture(void) {
  if (!isatty(STDIN_FILENO)) return NULL;
  struct termios *t = malloc(sizeof(struct termios));
  if (!t) return NULL;
  if (tcgetattr(STDIN_FILENO, t) < 0) {
    free(t);
    return NULL;
  }
  return t;
}

void kline_termios_restore(const void *ptr) {
  if (ptr && isatty(STDIN_FILENO)) {
    (void)tcsetattr(STDIN_FILENO, TCSADRAIN, (const struct termios *)ptr);
  }
}

void kline_termios_free(void *ptr) {
  free(ptr);
}

int kline_tty_setup_child(int grab_tty, int allow_tstp) {
  kline_child_reset_sigmask();
  (void)setpgid(0, 0);
  if (grab_tty && isatty(STDIN_FILENO)) {
    (void)tcsetpgrp(STDIN_FILENO, getpid());
  }
  set_sig_disp(SIGINT,  SIG_DFL, NULL);
  set_sig_disp(SIGQUIT, SIG_DFL, NULL);
  set_sig_disp(SIGTTIN, SIG_DFL, NULL);
  set_sig_disp(SIGTTOU, SIG_DFL, NULL);
  set_sig_disp(SIGTSTP, allow_tstp ? SIG_DFL : SIG_IGN, NULL);
  return 0;
}

int kline_tty_give_fg(pid_t child_pgid) {
  if (child_pgid <= 0) return 0;
  (void)setpgid(child_pgid, child_pgid);
  if (isatty(STDIN_FILENO)) {
    (void)tcsetpgrp(STDIN_FILENO, child_pgid);
  }
  return 0;
}

int kline_tty_set_bg_pgid(pid_t child_pgid) {
  if (child_pgid <= 0) return 0;
  (void)setpgid(child_pgid, child_pgid);
  return 0;
}

int kline_tty_reclaim_fg(void) {
  if (isatty(STDIN_FILENO)) {
    (void)tcsetpgrp(STDIN_FILENO, getpgrp());
  }
  return 0;
}

int kline_cont_pgrp(pid_t pgid) {
  if (pgid <= 0) {
    errno = EINVAL;
    return -1;
  }
  return kill(-pgid, SIGCONT);
}

int kline_poll_job_pid(pid_t pid, int *out_code) {
  int wstatus = 0;
  pid_t w;
  do {
    w = waitpid(pid, &wstatus, WNOHANG | WUNTRACED);
  } while (w < 0 && errno == EINTR);
  if (w == 0) return 0;
  if (w < 0) return -1;
  if (WIFSTOPPED(wstatus)) {
    *out_code = WSTOPSIG(wstatus);
    return 2;
  }
  *out_code = normalize_wstatus(wstatus);
  return 1;
}

/* ---------------------------------------------------------------------------
 * Resumable seccomp_unotify audit session (survives Ctrl-Z / fg / bg)
 * --------------------------------------------------------------------------- */

typedef struct kline_audit_session {
  int sock_fd;
  int sock_open;
  int notif_fds[KLINE_MAX_AUDIT_NOTIFS];
  int n_notifs;
  kline_audit_log log;
} kline_audit_session;

kline_audit_session *kline_audit_session_create(int *out_child_sv1) {
  int sv0 = -1, sv1 = -1;
  if (kline_socketpair_cloexec(&sv0, &sv1) < 0) {
    return NULL;
  }
  int aud_fd = kline_audit_memfd();
  kline_audit_session *s = calloc(1, sizeof(kline_audit_session));
  if (!s) {
    close(sv0);
    close(sv1);
    if (aud_fd >= 0) close(aud_fd);
    errno = ENOMEM;
    return NULL;
  }
  s->sock_fd = kline_relocate_high_cloexec(sv0);
  s->sock_open = 1;
  s->log.out_fd = (aud_fd >= 0) ? kline_relocate_high_cloexec(aud_fd) : -1;
  s->log.count = 0;
  s->n_notifs = 0;
  *out_child_sv1 = sv1;
  return s;
}

int kline_audit_session_fd(const kline_audit_session *s) {
  return s ? s->log.out_fd : -1;
}

void kline_audit_session_drain(kline_audit_session *s) {
  if (!s) return;
  if (s->sock_open && s->sock_fd >= 0) {
    drain_audit_sock(s->sock_fd, &s->sock_open, s->notif_fds, &s->n_notifs);
  }
#if defined(SECCOMP_IOCTL_NOTIF_RECV) && defined(SECCOMP_IOCTL_NOTIF_SEND) && defined(SECCOMP_USER_NOTIF_FLAG_CONTINUE)
  if (s->n_notifs > 0) {
    struct pollfd drain_pfds[KLINE_MAX_AUDIT_NOTIFS];
    for (int i = 0; i < s->n_notifs; i++) {
      drain_pfds[i].fd = s->notif_fds[i];
      drain_pfds[i].events = POLLIN;
      drain_pfds[i].revents = 0;
    }
    if (poll(drain_pfds, (nfds_t)s->n_notifs, 0) > 0) {
      int w = 0;
      for (int i = 0; i < s->n_notifs; i++) {
        if (drain_pfds[i].revents & POLLIN) {
          handle_seccomp_notif(s->notif_fds[i], &s->log);
        }
        if (drain_pfds[i].revents & (POLLHUP | POLLERR)) {
          close(s->notif_fds[i]);
        } else {
          s->notif_fds[w++] = s->notif_fds[i];
        }
      }
      s->n_notifs = w;
    }
  }
#endif
}

void kline_audit_session_close(kline_audit_session *s) {
  if (!s) return;
  if (s->sock_fd >= 0) close(s->sock_fd);
  if (s->log.out_fd >= 0) close(s->log.out_fd);
  for (int i = 0; i < s->n_notifs; i++) {
    if (s->notif_fds[i] >= 0) close(s->notif_fds[i]);
  }
  free(s);
}

typedef struct audit_pfd_slot {
  kline_audit_session *sess;
  int sock_idx;
  int notif_base;
  int old_n_notifs;
} audit_pfd_slot;

static void service_audit_slots(const struct pollfd *pfds, const audit_pfd_slot *slots, int n_slots) {
  for (int k = 0; k < n_slots; k++) {
    kline_audit_session *s = slots[k].sess;
    if (!s) continue;
    if (slots[k].sock_idx >= 0) {
      short rev = pfds[slots[k].sock_idx].revents;
      if (rev & POLLIN) {
        drain_audit_sock(s->sock_fd, &s->sock_open, s->notif_fds, &s->n_notifs);
      } else if (rev & (POLLHUP | POLLERR)) {
        s->sock_open = 0;
      }
    }
#if defined(SECCOMP_IOCTL_NOTIF_RECV) && defined(SECCOMP_IOCTL_NOTIF_SEND) && defined(SECCOMP_USER_NOTIF_FLAG_CONTINUE)
    int w = 0;
    for (int i = 0; i < s->n_notifs; i++) {
      short rev = (i < slots[k].old_n_notifs) ? pfds[slots[k].notif_base + i].revents : 0;
      if (rev & POLLIN) {
        handle_seccomp_notif(s->notif_fds[i], &s->log);
      }
      if (rev & (POLLHUP | POLLERR)) {
        close(s->notif_fds[i]);
      } else {
        s->notif_fds[w++] = s->notif_fds[i];
      }
    }
    s->n_notifs = w;
#endif
  }
}

static size_t count_audit_pfds(kline_audit_session *fg_aud, kline_audit_session *const *bg_auds, int n_bg) {
  size_t total = 0;
  if (fg_aud) {
    total += (size_t)(1 + fg_aud->n_notifs);
  }
  for (int i = 0; i < n_bg; i++) {
    if (bg_auds[i] && bg_auds[i] != fg_aud) {
      total += (size_t)(1 + bg_auds[i]->n_notifs);
    }
  }
  return total;
}

static int append_audit_pfds(
    struct pollfd *pfds,
    nfds_t *nfds,
    audit_pfd_slot *slots,
    kline_audit_session *fg_aud,
    kline_audit_session *const *bg_auds,
    int n_bg) {
  int n_slots = 0;
  for (int pass = 0; pass < 2; pass++) {
    int count = (pass == 0) ? (fg_aud ? 1 : 0) : n_bg;
    for (int i = 0; i < count; i++) {
      kline_audit_session *s = (pass == 0) ? fg_aud : bg_auds[i];
      if (!s) continue;
      if (pass == 1 && s == fg_aud) continue;
      audit_pfd_slot *sl = &slots[n_slots++];
      sl->sess = s;
      sl->sock_idx = -1;
      if (s->sock_open && s->sock_fd >= 0) {
        sl->sock_idx = (int)(*nfds);
        pfds[*nfds].fd = s->sock_fd;
        pfds[*nfds].events = POLLIN;
        pfds[*nfds].revents = 0;
        (*nfds)++;
      }
      sl->notif_base = (int)(*nfds);
      sl->old_n_notifs = s->n_notifs;
      for (int j = 0; j < s->n_notifs; j++) {
        pfds[*nfds].fd = s->notif_fds[j];
        pfds[*nfds].events = POLLIN;
        pfds[*nfds].revents = 0;
        (*nfds)++;
      }
    }
  }
  return n_slots;
}

/*
 * Wait for foreground job `pid` (supporting exit, signal termination, AND
 * WIFSTOPPED via SIGTSTP/SIGSTOP) while simultaneously servicing `fg_aud` and
 * any active background `bg_auds`.
 *
 * Returns:
 *   0 = exited/signaled (*out_code = normalized exit code; fg_aud drained)
 *   1 = stopped (*out_code = stop signal; fg_aud kept open for fg/bg)
 *  -1 = error
 */
int kline_wait_job(
    pid_t pid,
    kline_audit_session *fg_aud,
    kline_audit_session *const *bg_auds,
    int n_bg_auds,
    int *out_code) {
  int local_sfd = -1;
  sigset_t local_old_mask;
  int local_blocked = 0;
  int sfd = kline_sigchld_fd;

  if (sfd < 0) {
    sigset_t blk;
    sigemptyset(&blk);
    sigaddset(&blk, SIGCHLD);
    if (sigprocmask(SIG_BLOCK, &blk, &local_old_mask) == 0) {
      local_blocked = 1;
      local_sfd = signalfd(-1, &blk, SFD_NONBLOCK | SFD_CLOEXEC);
      sfd = local_sfd;
    }
  }

  int result = -1;
  int saved_errno = 0;

  for (;;) {
    /* Non-blocking check first so already-exited/stopped children never block. */
    int st = kline_poll_job_pid(pid, out_code);
    if (st == 1) {
      if (fg_aud) kline_audit_session_drain(fg_aud);
      result = 0;
      break;
    }
    if (st == 2) {
      result = 1;
      break;
    }
    if (st < 0) {
      saved_errno = errno;
      result = -1;
      break;
    }

    size_t max_pfds = 1 + count_audit_pfds(fg_aud, bg_auds, n_bg_auds);
    size_t max_slots = (size_t)(1 + (n_bg_auds > 0 ? n_bg_auds : 0));

    struct pollfd stack_pfds[128];
    audit_pfd_slot stack_slots[16];
    struct pollfd *pfds = (max_pfds <= 128) ? stack_pfds : calloc(max_pfds, sizeof(struct pollfd));
    audit_pfd_slot *slots = (max_slots <= 16) ? stack_slots : calloc(max_slots, sizeof(audit_pfd_slot));
    if (!pfds || !slots) {
      if (pfds != stack_pfds) free(pfds);
      if (slots != stack_slots) free(slots);
      saved_errno = ENOMEM;
      result = -1;
      break;
    }

    nfds_t nfds = 0;
    int sfd_idx = -1;
    if (sfd >= 0) {
      sfd_idx = (int)nfds;
      pfds[nfds].fd = sfd;
      pfds[nfds].events = POLLIN;
      pfds[nfds].revents = 0;
      nfds++;
    }
    int n_slots = append_audit_pfds(pfds, &nfds, slots, fg_aud, bg_auds, n_bg_auds);

    int prc = poll(pfds, nfds, (sfd >= 0) ? -1 : 20);
    if (prc < 0) {
      int err = errno;
      if (pfds != stack_pfds) free(pfds);
      if (slots != stack_slots) free(slots);
      if (err == EINTR) continue;
      saved_errno = err;
      result = -1;
      break;
    }

    service_audit_slots(pfds, slots, n_slots);
    if (sfd_idx >= 0 && (pfds[sfd_idx].revents & POLLIN)) {
      drain_sigchld_fd_one(sfd);
    }

    if (pfds != stack_pfds) free(pfds);
    if (slots != stack_slots) free(slots);
  }

  if (local_sfd >= 0) close(local_sfd);
  if (local_blocked) (void)sigprocmask(SIG_SETMASK, &local_old_mask, NULL);
  if (result < 0) errno = saved_errno;
  return result;
}

/*
 * Single-threaded poll loop for raw-termios REPL input:
 * multiplexes STDIN_FILENO, kline_sigchld_fd, and all active background
 * seccomp_unotify audit sessions without spawning any OS threads.
 *
 * Returns:
 *   1 = bytes read into buf (*out_nread > 0)
 *   0 = EOF on STDIN_FILENO (*out_nread == 0)
 *   2 = SIGCHLD arrived (only when timeout_ms < 0)
 *   3 = timeout expired (only when timeout_ms >= 0)
 *  -1 = error
 */
int kline_term_poll_read(
    int timeout_ms,
    kline_audit_session *const *audits,
    int n_audits,
    unsigned char *buf,
    int buf_cap,
    int *out_nread) {
  *out_nread = 0;

  for (;;) {
    size_t max_pfds = 2 + count_audit_pfds(NULL, audits, n_audits);
    size_t max_slots = (size_t)(n_audits > 0 ? n_audits : 1);

    struct pollfd stack_pfds[128];
    audit_pfd_slot stack_slots[16];
    struct pollfd *pfds = (max_pfds <= 128) ? stack_pfds : calloc(max_pfds, sizeof(struct pollfd));
    audit_pfd_slot *slots = (max_slots <= 16) ? stack_slots : calloc(max_slots, sizeof(audit_pfd_slot));
    if (!pfds || !slots) {
      if (pfds != stack_pfds) free(pfds);
      if (slots != stack_slots) free(slots);
      errno = ENOMEM;
      return -1;
    }

    nfds_t nfds = 0;
    pfds[nfds].fd = STDIN_FILENO;
    pfds[nfds].events = POLLIN;
    pfds[nfds].revents = 0;
    nfds++;

    int sfd_idx = -1;
    if (timeout_ms < 0 && kline_sigchld_fd >= 0) {
      sfd_idx = (int)nfds;
      pfds[nfds].fd = kline_sigchld_fd;
      pfds[nfds].events = POLLIN;
      pfds[nfds].revents = 0;
      nfds++;
    }

    int n_slots = append_audit_pfds(pfds, &nfds, slots, NULL, audits, n_audits);

    int prc = poll(pfds, nfds, timeout_ms);
    if (prc < 0) {
      int err = errno;
      if (pfds != stack_pfds) free(pfds);
      if (slots != stack_slots) free(slots);
      if (err == EINTR) continue;
      errno = err;
      return -1;
    }
    if (prc == 0) {
      if (pfds != stack_pfds) free(pfds);
      if (slots != stack_slots) free(slots);
      return 3;
    }

    service_audit_slots(pfds, slots, n_slots);

    short stdin_rev = pfds[0].revents;
    short sfd_rev = (sfd_idx >= 0) ? pfds[sfd_idx].revents : 0;

    if (pfds != stack_pfds) free(pfds);
    if (slots != stack_slots) free(slots);

    if (sfd_rev & POLLIN) {
      drain_sigchld_fd_one(kline_sigchld_fd);
      return 2;
    }

    if (stdin_rev & (POLLIN | POLLHUP | POLLERR)) {
      ssize_t r;
      do {
        r = read(STDIN_FILENO, buf, (size_t)buf_cap);
      } while (r < 0 && errno == EINTR);
      if (r < 0) return -1;
      if (r == 0) {
        *out_nread = 0;
        return 0;
      }
      *out_nread = (int)r;
      return 1;
    }
    /* Otherwise only background audit notifications fired; continue polling! */
  }
}
