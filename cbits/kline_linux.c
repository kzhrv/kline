/* Copyright 2026 Svilen Kozhuharov — Apache-2.0 License. */
/* Direct Linux syscall shims for kline — zero external library dependencies. */

#define _GNU_SOURCE

#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <grp.h>
#include <netdb.h>
#include <poll.h>
#include <sched.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/mman.h>
#include <sys/mount.h>
#include <sys/prctl.h>
#include <sys/resource.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/statvfs.h>
#include <sys/syscall.h>
#include <sys/types.h>
#include <sys/un.h>
#include <sys/wait.h>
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

  struct rlimit next;
  rlim_t target = (val == UINT64_MAX) ? RLIM_INFINITY : (rlim_t)val;
  next.rlim_cur = target;
  if (cur.rlim_max == RLIM_INFINITY) {
    next.rlim_max = target;
  } else if (target == RLIM_INFINITY || target > cur.rlim_max) {
    next.rlim_max = cur.rlim_max;
  } else {
    next.rlim_max = target;
  }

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

int kline_uidgid(uint32_t uid, uint32_t gid) {
  if (setgroups(0, NULL) < 0) {
    /* Inside a rootless userns with /proc/self/setgroups=deny, setgroups returns EPERM. */
    if (!(errno == EPERM && getuid() == (uid_t)uid && getgid() == (gid_t)gid)) {
      return -1;
    }
  }
  if (setresgid((gid_t)gid, (gid_t)gid, (gid_t)gid) < 0) return -1;
  if (setresuid((uid_t)uid, (uid_t)uid, (uid_t)uid) < 0) return -1;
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
  data[0].effective   &= lo;
  data[1].effective   &= hi;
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

#define DENY_NR(nr) \
  BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, (nr), 0, 1), \
  BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | (EPERM & SECCOMP_RET_DATA))

int kline_seccomp_profile(int profile_id) {
#if KLINE_AUDIT_ARCH == 0
  (void)profile_id;
  errno = ENOSYS;
  return -1;
#else
  struct sock_filter filter[64];
  size_t n = 0;

  /* Verify native architecture to defeat 32-bit compat syscall table confusion. */
  filter[n++] = (struct sock_filter)BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, arch));
  filter[n++] = (struct sock_filter)BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, KLINE_AUDIT_ARCH, 1, 0);
  filter[n++] = (struct sock_filter)BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | (EPERM & SECCOMP_RET_DATA));
  filter[n++] = (struct sock_filter)BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, nr));

  if (profile_id == 1 || profile_id == 3) {
#ifdef __NR_ptrace
    filter[n++] = (struct sock_filter)BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_ptrace, 0, 1);
    filter[n++] = (struct sock_filter)BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | (EPERM & SECCOMP_RET_DATA));
#endif
#ifdef __NR_process_vm_readv
    filter[n++] = (struct sock_filter)BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_process_vm_readv, 0, 1);
    filter[n++] = (struct sock_filter)BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | (EPERM & SECCOMP_RET_DATA));
#endif
#ifdef __NR_process_vm_writev
    filter[n++] = (struct sock_filter)BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_process_vm_writev, 0, 1);
    filter[n++] = (struct sock_filter)BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | (EPERM & SECCOMP_RET_DATA));
#endif
  }

  if (profile_id == 2 || profile_id == 3) {
#ifdef __NR_io_uring_setup
    filter[n++] = (struct sock_filter)BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_io_uring_setup, 0, 1);
    filter[n++] = (struct sock_filter)BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | (EPERM & SECCOMP_RET_DATA));
#endif
#ifdef __NR_io_uring_enter
    filter[n++] = (struct sock_filter)BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_io_uring_enter, 0, 1);
    filter[n++] = (struct sock_filter)BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | (EPERM & SECCOMP_RET_DATA));
#endif
#ifdef __NR_io_uring_register
    filter[n++] = (struct sock_filter)BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_io_uring_register, 0, 1);
    filter[n++] = (struct sock_filter)BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | (EPERM & SECCOMP_RET_DATA));
#endif
  }

  if (profile_id == 3) {
    const int extra[] = {
#ifdef __NR_bpf
      __NR_bpf,
#endif
#ifdef __NR_userfaultfd
      __NR_userfaultfd,
#endif
#ifdef __NR_kexec_load
      __NR_kexec_load,
#endif
#ifdef __NR_kexec_file_load
      __NR_kexec_file_load,
#endif
#ifdef __NR_perf_event_open
      __NR_perf_event_open,
#endif
#ifdef __NR_init_module
      __NR_init_module,
#endif
#ifdef __NR_finit_module
      __NR_finit_module,
#endif
#ifdef __NR_delete_module
      __NR_delete_module,
#endif
#ifdef __NR_reboot
      __NR_reboot,
#endif
#ifdef __NR_swapon
      __NR_swapon,
#endif
#ifdef __NR_swapoff
      __NR_swapoff,
#endif
#ifdef __NR_mount
      __NR_mount,
#endif
#ifdef __NR_umount2
      __NR_umount2,
#endif
#ifdef __NR_pivot_root
      __NR_pivot_root,
#endif
      -1
    };
    for (size_t i = 0; extra[i] >= 0; i++) {
      filter[n++] = (struct sock_filter)BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, (uint32_t)extra[i], 0, 1);
      filter[n++] = (struct sock_filter)BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | (EPERM & SECCOMP_RET_DATA));
    }
  } else if (profile_id != 1 && profile_id != 2) {
    errno = EINVAL;
    return -1;
  }

  filter[n++] = (struct sock_filter)BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW);

  struct sock_fprog prog;
  prog.len = (unsigned short)n;
  prog.filter = filter;
  return prctl(PR_SET_SECCOMP, SECCOMP_MODE_FILTER, &prog);
#endif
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
