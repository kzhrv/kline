---
name: kline
description: >-
  Write, statically verify, diff, debug, and run kline (.kl) continuation-passing
  scripts, rootless Linux sandboxes (pivot_root, PID-1 /proc, Landlock, composable
  seccomp), multi-entry recipes, hooks.d/ fragments, REPL scopes, and Haskell Kline
  eDSL programs. Use whenever working with .kl files, kline CLI commands, or
  Kline.* Haskell modules.
---

# `kline` — Continuation-Passing Shell & Linux Isolation Substrate

`kline` (*continuation-line*) is a parse-once, phase-indexed delimited-continuation shell (`Kline (p :: Phase) r a`) and Haskell eDSL. Consecutive `K -> K` process-setup ops fuse in-process as direct Linux syscalls and vanish via `execve()` on the terminal `exec`.

## 1. The Four Surface Rules (`.kl`)

1. **Line separation & terminal `exec`:** Newlines (or `;`) separate statements. The **final** bare external command in any block is implicitly `exec` (`execve`). A **non-final** bare external command is a compile error — use `run <cmd>` (spawn, wait, fail-fast) or `chain <wrapper>` (external Bernstein chain-loader).
2. **Three string forms (zero word-splitting or implicit globbing):**
   - Bare words (`/etc/hosts`, `0755`, `--flag=v`): never split, never globbed.
   - Raw strings (`'...'`, multiline `'''...'''`): zero escapes, zero `$` expansion.
   - Interpolated strings (`"..."`, multiline `"""..."""`): `\n \t \\ \" \$` + lexical `$VAR` / `${VAR}`.
3. **Strict `$scalar` vs `@list` kinds:** `$X` always expands to **1** argv element (even if empty or containing spaces). `@XS` splices **0..N** argv elements (`@args` = script arguments). Mixing kinds is a compile error.
4. **Open vs. Closed phases:** `splice` and `splice match` accept **only `Open` (`K -> K`) prefixes** — `exec`, `exit`, `or`, `repeat`, and tail `match` are statically forbidden inside them. Non-tail `if` / `match` run in an isolated child without leaking `cd`/`env`/`sec.*` to the parent.

---

## 2. Idiomatic `kline` v0.2 Combinators

### Bindings, In-Process `fs.*`, Control Flow & Macros
```text
meta { name = "app"; version = "1.0.0" }        # pure static JSON/--kv (no $vars/cmds)

let {
  MODE   = env.get APP_MODE default="dev"
  SECRET = env.take API_SECRET default="none"   # read AND unset from envp
  OUT    = capture max_bytes=4MiB { uname -s }  # 16 MiB default cap (or unlimited)
  FILES  = fs.glob "*.kl"                       # @list value
}

# Lexically scoped, acyclic, alpha-renamed parameterized macro (inlined at check time)
def write_cfg $dir $file @lines {
  fs.mkdir $dir mode=0755                       # in-process mkdir -p (zero forks)
  let { BODY = capture { printf "%s\n" @lines } }
  fs.write "$dir/$file" "$BODY\n" mode=0644 atomic=true
}

if fs.is_dir /tmp {                             # in-process fs.exists / fs.is_file / fs.is_dir
  write_cfg "/tmp/demo" "app.conf" ["mode=$MODE", "out=$OUT"]
  exit 0
} else {
  exit 1
}

try RC = { test -f /etc/missing }               # capture exit code without aborting
defer { rm -rf /tmp/demo }                      # LIFO cleanup even on error/SIGTERM
repeat ok=[1] max=3 { check-ready }             # bounded loop (passes --bounded)
pipe { cmd1 } { cmd2 }                          # or statement sugar: run cmd1 | cmd2
for x in @FILES jobs=4 { echo $x }              # bounded parallel child loop
each x in @FILES                                # multi-shot: remainder is the loop body
```

- Prefer `fs.exists` / `fs.is_file` / `fs.is_dir` / `fs.mkdir` / `fs.write` over `run test`, `run mkdir -p`, or `fd.heredoc + cat` — they work inside minimal `pivot_root` sandboxes without coreutils.
- Use `atomic=true` on `fs.write` for crash-safe temp-file + `rename(2)` writes; leave default (`atomic=false`) when writing a single file under a single-file Landlock rule.

---

## 3. Canonical Linux Sandbox Order (Static Typestate)

`Kline.Typestate` threads both `SecState` and `FdState` across continuations (conservative `&&`/`||` meet across `splice` arms; child blocks inherit `SecState` and demote protected FDs). Follow this order so `kline check` passes:

```text
# 1. Pre-sandbox FDs (protected by FdState: FdSocket, FdSealed, FdLocked)
fd.listen_tcp 3 "127.0.0.1:8080"
fd.heredoc    4 "secret=$SECRET\n"
fd.open       9 rw /tmp/app.lock
fd.lock       9 exclusive

# 2. Namespaces (include `user` when unprivileged; `pid` forks into true PID 1)
ns.unshare user net mount uts pid map_root=false
ns.hostname "sandbox"

# 3. Minimal rootfs mounts (requires `mount`; `ns.proc` requires `pid` + `mount`)
ns.tmpfs /mnt size=64MiB
ns.bind_ro /usr /mnt/usr
ns.symlink usr/bin /mnt/bin
ns.symlink usr/lib /mnt/lib
ns.symlink usr/lib /mnt/lib64
ns.tmpfs /mnt/dev size=4MiB
ns.bind_rw /dev/null /mnt/dev/null
ns.proc /mnt/proc
ns.bind_rw $WORK /mnt/work
ns.pivot_root /mnt
ns.remount_ro /

# 4. Drop caps, set rlimits, THEN no_new_privs -> landlock -> seccomp
sec.cap_drop all                                # or keep=[NET_BIND_SERVICE] before sec.uidgid
sec.rlimit nofile=1024 core=0
sec.no_new_privs                                # REQUIRED before landlock & seccomp
sec.landlock { ro /usr /proc; rw /work /dev/null; net none; scope signals abstract_unix }
sec.seccomp profile=hardened deny=[clone3]      # 62 validated syscall names, or file=<path>.bpf

# 5. Scrub env and stray FDs WITHOUT clobbering active protected FDs (3, 4, 9)
env.clear keep=[PATH]
fd.close 10..
exec /usr/bin/myapp --listen-fd 3 --secret-fd 4
```

### Common Static Typestate Rejections
- `sec.landlock` / `sec.seccomp` before `sec.no_new_privs`.
- `ns.proc` without both `pid` and `mount` in `ns.unshare`, or after `sec.cap_drop all` / `sec.seccomp`.
- `ns.unshare` after `sec.seccomp profile=hardened` (which blocks `unshare(2)`).
- `fd.close 3..` or `fd.open 3` clobbering an active `fd.lock`, `fd.heredoc` (`fd >= 3`), or `fd.listen_*` FD.
- `exec` / `exit` inside `splice`, `splice match`, or an `env:<stage>` hook (`Prefix r`).

---

## 4. Verification, Diffing & Debugging CLI

Always verify `.kl` changes statically before executing:

```sh
kline check --bounded script.kl                  # parse + types + SecState/FdState + no unbounded repeat
kline check --prefix  prefix.kl                  # verify an Open K -> K fragment (e.g. env:* hook)
kline verify [--json] [--entry=E] script.kl      # extract static VerifySummary capability manifest
kline diff --fail-on-widening old.kl new.kl      # non-zero exit if caps/ns/syscalls/repeat widened
kline plan [--hash] [--entry=E] script.kl        # canonical round-trippable .kl or FIPS 180-4 SHA-256
kline plan script.kl | kline check -             # round-trip sanity check
kline meta [--kv] recipe.kl                      # extract static meta without executing commands
kline entries recipe.kl                          # list named entries in source declaration order
kline run [--entry=E] [--hooks-dir=D --stage=S --target=T] recipe.kl -- args
kline step [--ops] [--entry=E] recipe.kl         # interactive audited entry / op-level debugger
```

Inside `kline repl`:
- `scope push <name> { ... }`, `scope pop`, `scope scratch <mount>`, `scope from-entry <file> [entry]`
- `:load <file>`, `:entries`, `:verify [cmd]`, `:plan [--hash] [cmd]`, `:plan --diff <e1> <e2>`, `:audit <cmd>`, `:step [--ops]`, `:export [--snapshot|--replay] <out.kl>`

---

## 5. Haskell eDSL & Testing Gotchas

- **Four backends sharing `KlineTerm r`:** `Kline.Backend.Posix`, `Kline.Backend.Sim`, `Kline.Backend.Plan`, and `Kline.Backend.Verify` (`verifyReport`, `diffVerifySummaries`, `hasCapWidening`).
- **Single-threaded RTS required:** Build executables with `-rtsopts -with-rtsopts=-V0` so GHC's ticker thread doesn't cause `unshare(CLONE_NEWUSER)` to fail with `EINVAL`.
- **Never call `runPosix` directly in a test runner process:** `execve` replaces the test binary and skips remaining tests, or mutates the runner's mount namespace. Always use `runPosixForeground False` or `runPosixAudited` in live tests.
- **Nested sandbox tests:** When running tests inside `maur`'s `entry check` (`MAUR_STAGE=check` or `KLINE_IN_SANDBOX=1`), gate tests that invoke nested `ns.unshare`, `fd.listen_tcp` (`bind` under `net:none`), nested `seccomp_unotify` (`EBUSY`), or `/dev/pts` PTYs while keeping all pure `Check` / `Verify` / `Sim` / `Plan` / property tests active.
- **Sibling binary lookup:** Locate compiled `kline` in tests via `System.Environment.getExecutablePath` rather than hardcoding `dist-newstyle/` paths.
