# kline

**`kline`** (*continuation-line*) is a process-orchestration shell and Haskell eDSL inspired by Laurent Bercot's `execline`, built directly on the insight that chain-loading scripts are **delimited continuations (`Cont r`)**—extended for modern Linux isolation and supervision.

```text
#!/usr/bin/env kline

let {
  MODE   = env.get APP_MODE default="dev"
  SECRET = env.take API_SECRET default="dev-token"
}

fd.listen_tcp 3 "127.0.0.1:8080"             # pre-bind socket BEFORE sandboxing
fd.heredoc    4 "secret=$SECRET\n"           # kernel-sealed immutable memfd (in-process)

splice match $MODE {                         # open K -> K prefix (exec statically forbidden)
  "prod" | "production" { env.set LOG_LEVEL "warn";  sec.rlimit nofile=65536 as=512MiB }
  _                     { env.set LOG_LEVEL "debug"; sec.rlimit nofile=1024  core=0 }
}

sec.no_new_privs                             # typestate-enforced before landlock & seccomp
sec.landlock { ro /etc; rx /usr /lib; rw /var/lib/app; net none; scope signals }
sec.seccomp profile=hardened

env.clear keep=[PATH, LOG_LEVEL]
fd.close 5..
/usr/bin/myapp --listen-fd 3 --secret-fd 4 @args   # final command => execve; kline vanishes
```

> New to `kline`? Read the **[Primer](PRIMER.md)** for the full rationale, progressive examples (from 4-line launchers to rootless Landlock + seccomp sandboxes), and the Haskell `Cont` / typestate explanation behind every feature, or consult the manual page **`man kline`** ([`doc/kline.1`](doc/kline.1)).

## Core Ideas

- **Phase-indexed continuation monad (`Kline (p :: Phase) r a`):**
  - `Kline 'Open r ()` represents open `K -> K` combinators (`cd`, `envSet`, `fdOpen`, `capture`, `guard`, `splice`, `spliceMatch`, `defer`, `landlock`, `seccomp`, `unshare`, ...).
  - `Kline 'Closed r Void` adds 0-shot terminal handoffs (`exec`, `exit`, `orElse`, `matchTail`, `repeatWhile`, `timeoutTail`).
  - `splice` and `splice match` (the safe, typed successors to `execline`'s undocumented `ifthenelse -s`) only accept `Kline 'Open r ()` arms—statically forbidding `exec` from sneaking into a spliced prefix.
- **Static Linux security & FD typestate (`Kline.Typestate`, `Kline.Frontend.Check`):**
  - Tracks `no_new_privs`, privilege drop (`uidgid`), `cap_drop`, UTS/mount/net/PID namespaces, `landlock`, `seccomp`, and file-descriptor liveness + protected FDs (`FdLocked`, `FdSealed`, `FdSocket`) along continuation paths, computing a sound $n$-ary meet across `splice` and `splice match` arms.
  - Statically rejects `sec.landlock`/`sec.seccomp` before `sec.no_new_privs`, `sec.cap_drop` or privileged port `<1024` binds after `sec.uidgid`, unprivileged non-`user` `ns.unshare`, `ns.tmpfs`/`ns.bind_ro`/`ns.bind_rw`/`ns.proc` without required namespaces, and `fd.close N..` or `fd.open` clobbering active locked/sealed/socket FDs.
- **In-process `fs.*`, parameterized `def` & bounded totality:**
  - In-process `fs.exists`, `fs.is_file`, `fs.is_dir`, `fs.mkdir [mode=]`, and `fs.write [mode=] [atomic=true]` (zero coreutils forks inside minimal `pivot_root` sandboxes).
  - Lexically-scoped, alpha-renamed, acyclic parameterized `def name $x @ys { ... }`, bounded `capture max_bytes=` (16 MiB default), and `repeat max=N` enforced statically by `kline check --bounded`.
- **Native modern Linux syscalls (`cbits/kline_linux.c`):**
  - Adaptive **Landlock** (FS + TCP/UDP ports + ABI v6 signal/abstract-UNIX scopes)
  - Composable **seccomp** cBPF profiles (`hardened`, `no-ptrace`, `no-io-uring`), declarative `deny=[...]` (62 statically validated Linux syscalls), and `.bpf` file loader
  - Rootless **`ns.unshare`** (`user`/`net`/`mount`/`ipc`/`uts`/`pid`/`cgroup`), true PID-1 **`ns.proc`**, `ns.hostname`, **`ns.tmpfs`**, **`ns.bind_ro`** (preserving locked kernel mount flags), **`ns.bind_rw`**, **`ns.pivot_root`**, and **`ns.remount_ro`**
  - Pre-bound socket activation (`fd.listen_tcp`, `fd.listen_unix`), sealed immutable **`memfd_create`** heredocs, `close_range`, and `flock`
  - Monotonic **`sec.rlimit`** (with `KiB`/`MiB`/`GiB`/`s` units), **`sec.cap_drop`**, **`sec.uidgid`**, **`proc.pdeathsig`**, **`proc.subreaper`**, **cgroup v2** (`proc.cgroup`, `proc.cgroup_kill`), and race-free **`pidfd` + `poll()` `timeout`**
- **Static metadata, multi-entry recipes, and phase-checked hooks (`Kline.Frontend.Meta`, `Kline.Hooks`):**
  - Pure static `meta { ... }` blocks (static JSON or `.SRCINFO`-style `--kv` extraction without execution, plus compile-time `meta.get` / `meta.list`).
  - Named `entry <name> { ... }` blocks sharing top-level `meta` and `def` macros.
  - Recursive `include <path>` with cycle detection and `hooks.d/*.kl` orchestration (`runStageWithHooks`, CLI `--hooks-dir`/`--stage`/`--target`) enforcing `Kline 'Open` (`Prefix`) on `env:*` hooks and `Closed` on `pre:`/`post:`/`finally:` hooks.
- **Four pluggable backends sharing the same `Cont` core:**
  - `Kline.Backend.Posix` — fuses all `K -> K` ops in-process and **vanishes via `execve()`** on `exec`, with cold-path `seccomp_unotify` denial capture (`runPosixAudited`, `connect`/`bind`/`sendto` + syscalls + FNV-1a dedup).
  - `Kline.Backend.Sim` — pure, deterministic mock OS for testing continuation, FD, and sandbox laws.
  - `Kline.Backend.Plan` — canonical, round-trippable `.kl` continuation visualizer + pure FIPS 180-4 `planSha256`.
  - `Kline.Backend.Verify` — static typestate verifier, capability manifest extractor (`kline verify [--json]`), and semantic differ (`kline diff [--fail-on-widening]`).
- **Interactive sandbox & supervision REPL (`Kline.Repl`):**
  - Transactional `Prefix` scope stack (`scope push`, `scope pop`, `scope scratch`, `scope load`, `scope from-entry`), where `cd`/`env.set`/`umask`/`let` append to the top frame (surviving `env.clear` and working inside `ns.pivot_root`) and revert cleanly on `scope pop`.
  - Live `SecState` + FD badges in the prompt (`kline[sandbox|nnp+ll+net:none+sc+ns:mnt,pid+lock:fd9]:~/proj>`), built-in raw-termios line editing (`Ctrl-R`, kind-aware `Tab` completion, live typestate hints), full POSIX job control (`&`, `Ctrl-Z`, `jobs`, `fg`, `bg`), built-in `:load`, `:verify`, `:plan [--hash|--diff]`, `:audit` (`seccomp_unotify`), `:step` / `kline step [--ops]` (interactive audited entry & op-level continuation debugger with mid-script `[d]ebug` shells), and lossless `:export [--snapshot|--replay]`.

## Usage

```sh
# Install on Arch Linux via maur from Tangled:
maur -S kzhrv.tngl.sh/kline

# Or build & test from source:
cabal build all
cabal test

cabal run kline -- repl
cabal run kline -- check --bounded examples/sandbox.kl
cabal run kline -- verify          examples/sandbox.kl
cabal run kline -- diff --fail-on-widening old.kl new.kl
cabal run kline -- plan  --hash    examples/sandbox.kl
cabal run kline -- plan            examples/sandbox.kl | kline check -
cabal run kline -- run             examples/sandbox.kl

cabal run kline -- meta            examples/recipe.kl
cabal run kline -- meta --kv       examples/recipe.kl
cabal run kline -- entries         examples/recipe.kl
cabal run kline -- run --entry=build examples/recipe.kl
cabal run kline -- step            examples/recipe.kl
cabal run kline -- step --ops      examples/sandbox.kl
cabal run kline -- -c 'let { MSG = "hi" }; exec echo $MSG'
```

## License

Copyright 2026 Svilen Kozhuharov.

Licensed under the [Apache License, Version 2.0](LICENSE).
