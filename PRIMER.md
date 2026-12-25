# The `kline` Primer

> *What happens when you take Unix chain-loading to its logical conclusion, realize it is the delimited continuation monad `Cont`, and rebuild it for modern Linux?*

This primer explains **why `kline` exists**, the **Haskell / PL theory behind its design**, and walks progressively from a 3-line launcher to rootless `pivot_root` + PID-1 `/proc` + Landlock + composable seccomp sandboxes, compile-time security & FD typestate, static capability verification & diffing (`kline verify` / `kline diff`), an interactive transactional-scope REPL with POSIX job control, and an op-level continuation debugger (`:step`).

---

## 1. Rationale: Why Constrain Shell Execution?

A traditional POSIX shell (`/bin/sh`, `bash`, `zsh`) is a **resident stateful virtual machine**:

1. It stays in memory while your script runs, holding mutable tables, functions, and trap handlers.
2. Its parser and evaluator are **mutually recursive**—runtime data is continuously re-scanned for word splitting (`IFS`), filename globbing, quotes, and expansions. Most shell security vulnerabilities live in that blurred boundary between data and syntax.
3. Because it tries to be a general-purpose programming language, even minimal shells carry thousands of lines of subtle historical semantics.

### What `execline` Proved

Laurent Bercot's `execline` challenged that premise by asking: *what if the interpreter disappears before the first command even runs?*

In `execline`, scripts are parsed once into a flat `argv`, and every command performs one small action and tail-calls `execve()` into the remainder (**Bernstein chaining**). That eliminates the resident interpreter and decouples parsing from execution.

### Where `execline` Buckled—and Why `kline` Diverges

Pushing everything through raw POSIX `argv` forced clever but painful compromises:
- **Newlines are just whitespace:** forgetting `foreground { ... }` silently passes the next line as arguments to the previous command.
- **Blind textual substitution:** because `define` rewrites flat `argv` without knowing about binders, **outermost bindings win** (reverse shadowing!), escaping requires exponential backslash parity (`\\\\\\$X`), and serial substitutions can cross-inject untrusted data unless wrapped in `multisubstitute`.
- **`argv` / `envp` gymnastics:** nested blocks are encoded by prepending leading spaces (`"  echo"`, `""`), positional args pollute `envp` (`#:1`, `0:1`), and every tiny step (`cd`, `export`, `redirfd`) pays a full `execve()`.
- **Untyped prefix splicing:** `ifthenelse -s` (conditional state setup before a shared continuation) was left undocumented because passing a non-chain-loader silently eats the rest of the script.
- **1998 POSIX primitives:** no Landlock, seccomp, rootless namespaces, sealed `memfd`s, `close_range`, `pidfd` timeouts, or guaranteed cleanup (`defer`).

### The Haskell Insight Behind `kline`

If you model `execline` in Haskell, a startlingly clean mathematical structure emerges. Every `execline` script is a computation in the **delimited continuation monad `Cont`**:

```haskell
newtype Cont r a = Cont { runCont :: (a -> r) -> r }
```

Set the answer type `r` to a closed process `Proc = IO ExitCode` (call it `K`), and **every single command in the language is classified by how it treats its continuation `k`** (the rest of the script):

| Continuation Shape | How `k` Is Called | `kline` Combinators |
|---|---|---|
| **1-shot state (`K -> K`)** | Mutate kernel state, call `k ()` once | `fs.cd`, `fs.mkdir`, `fs.write`, `env.set`, `fd.redir`, `sec.landlock`, `ns.unshare` |
| **1-shot binder (`(Val -> K) -> K`)** | Produce a value, β-reduce `k val` once | `env.get`, `env.take`, `capture`, `fs.glob`, `pipe`, `spawn` |
| **0-shot abort (`K`)** | Discard `k` completely | `exec`, `exit`, `or`, `repeat` |
| **0-or-1-shot guard** | Call `k ()` iff condition holds, else abort | `guard`, `run`, `try_exec`, `timeout` |
| **Multi-shot (`0..N`)** | Call `k v` once per element (in child processes) | `each`, `each_line`, `for` |
| **Bracketed** | Run `k` in a child, always run cleanup afterward | `defer` |
| **Delimiter (`reset`)** | Close an open continuation into a thunk `K` | `{ ... }` blocks |

`kline` (*continuation-line*) preserves this exact model as a **phase-indexed `Cont` monad** (`Kline (p :: Phase) r a`), pairs it with a clean parse-once `.kl` syntax, fuses consecutive `K -> K` combinators in-process (eliminating intermediate `execve()` churn), and **still vanishes completely via `execve()` on the terminal `exec`**.

---

## 2. The Four Rules of `.kl` Syntax

Before diving into examples, the entire surface language rests on four rules:

1. **Newlines (or `;`) separate steps.** Built-in `K -> K` combinators flow into the next line. The **final** bare external command in any block is implicitly `exec` (tail-call `execve`). A **non-final** bare external command is a compile error—you must explicitly write `run` (spawn & wait, fail-fast) or `chain` (external Bernstein chain-loader).
2. **Three string kinds—zero backslash-parity puzzles:**
   - Bare words (`/etc/app.conf`, `8080`, `--flag=value`): never split, never globbed.
   - Raw strings (`'...'`, multiline `'''...'''`): **zero** escapes, **zero** `$` interpolation.
   - Interpolated strings (`"..."`, multiline `"""..."""`): standard escapes (`\n`, `\t`, `\\`, `\"`, `\$`) + lexical `$VAR` / `${VAR}`.
3. **Typed `$scalar` vs `@list`:** `$VAR` always expands to **exactly 1 argument** (even if empty or containing spaces). `@LIST` explicitly splices **0..N arguments** (`@args` holds script arguments). Mixing them is a compile-time error.
4. **Parse once, check statically, verify, and run on any backend:** `kline check` verifies scoping, types, cycles, dead code, `splice` phases, FD liveness, and Linux security typestate before a single syscall executes (add `--bounded` to reject unbounded `repeat` loops). `kline plan [--hash]` prints the canonical continuation assembly (or its SHA-256), `kline verify [--json]` extracts a static capability manifest, and `kline diff [--fail-on-widening]` compares two scripts semantically without touching the OS.

---

## 3. Progressive Walkthrough (Simple to Advanced)

Every example below is valid `.kl` code you can check with `kline check`, inspect with `kline plan`, or execute with `kline run`.

---

### Level 1: Linear Chain-Loading

```text
#!/usr/bin/env kline

fs.cd /tmp
env.set APP_ENV "staging"
fs.umask 0027
env
```

**What happens at runtime:**
`kline` fuses `chdir("/tmp")`, `setenv("APP_ENV", "staging")`, and `umask(0027)` **in-process** as direct syscalls, then replaces itself with `execve("env", ["env"])` on the final line (implicit `exec`). Once `env` starts, `kline` is no longer in memory and `env` keeps the exact PID.

**Haskell rationalization:**
```haskell
level1 :: KlineTerm r => Kline 'Closed r Void
level1 = do
  cd (lit "/tmp")
  envSet "APP_ENV" (lit "staging")
  umask 0o027
  exec (lit "env") []
```
In `Kline`, `cd`, `envSet`, and `umask` are 1-shot `K -> K` combinators (`liftOpen :: (r -> r) -> Kline p r ()`). Sequencing them with `>>` is literally right-associated function composition: `(kCd "/tmp" . kEnvSet "APP_ENV" "staging" . kUmask 0o027) (kExec "env" [])`. Because `exec` ignores its continuation (`\_ -> kExec ...`), nothing can run after it.

---

### Level 2: Hygienic Bindings, Raw Strings, and `$scalar` vs `@list`

```text
#!/usr/bin/env kline

let {
  X      = "outer"
  X      = "inner"                              # inner lexically shadows outer
  USER   = env.get USER default="guest"
  SECRET = env.take API_SECRET default="none"   # read AND unset from envp
  HOST   = capture { hostname }                 # fail-fast + chomps trailing \n (16 MiB default cap; override via max_bytes=4MiB|unlimited)
  RAW    = '$SECRET is never expanded here'
  PARTS  = str.split ":" $USER                  # list value -> use as @PARTS
}

run echo "hello $X $USER@$HOST"
run echo $RAW
echo "extra:" @PARTS @args
```

**What `kline` prevents statically and at runtime:**
- **No reverse shadowing:** `$X` evaluates to `"inner"` (unlike `execline`'s blind `argv` rewriting where outer `define X` wins).
- **No serial cross-injection:** even if `USER` at runtime literally contains the bytes `"$SECRET"`, `kline` never re-scans a bound value for other variable names.
- **No accidental word-splitting:** `"hello $X $USER@$HOST"` is always 1 argument; `@args` splices positional arguments cleanly without `"$@"` quoting quirks. Writing `fs.cd @args` or `for i in $USER { ... }` fails at compile time.

**Haskell rationalization:**
Value binders have type `(Val r -> r) -> r` (`liftBind`). Instead of rewriting raw strings on `argv`, `>>=` passes the runtime value directly into the Haskell continuation closure `k :: Val r -> r`—true lexical β-reduction. And because `Val r` and `ListVal r` are distinct **injective associated data families** (`data Val r`, `data ListVal r` in [Algebra.hs](src/Kline/Algebra.hs)), GHC and `Kline.Frontend.Check` distinguish scalars from lists statically with zero ambiguity.

---

### Level 3: Control Flow, In-Process `fs.*`, and Parameterized `def`

```text
#!/usr/bin/env kline

# Reusable non-recursive thunk (zero-arg or parameterized with $scalar / @list params)
def detect-host {
  or {
    fd.redir 2 > /dev/null
    hostname -f
  } {
    echo "localhost"
  }
}

# Lexically scoped, alpha-renamed parameterized macro (inlined & cycle-checked at compile time)
def write-stamp $dir $name @tags {
  fs.mkdir $dir mode=0755
  let { LINE = capture { echo "tags:" @tags } }
  fs.write "$dir/$name" "$LINE\n" mode=0644 atomic=true
}

let {
  HOST = capture { detect-host }
}

# In-process filesystem predicates (`fs.exists`, `fs.is_dir`, `fs.is_file`) — no `test` fork!
if fs.is_dir /tmp {
  write-stamp "/tmp/kline-demo" "stamp.txt" ["v0.2", "ok"]
  exit 0
} else {
  exit 1
}

# `run cmd` is sugar for `guard { exec cmd }`: aborts the whole script if non-zero
run cat /tmp/kline-demo/stamp.txt

# `try` captures an exit code without aborting
try CHECK_RC = { test -f /etc/nonexistent }
run echo "host=$HOST check_rc=$CHECK_RC"

# Bounded retry loop (passes `kline check --bounded`)
# repeat ok=[1] max=3 { check-service }

# Atomic exec fallback: only continues if the first binary fails to execve
try_exec { /nonexistent/custom-tool @args }
echo "fell back cleanly on $HOST"
```

**Haskell rationalization:**
- **`guard`** (`kGuard`): runs a delimited child block (`Closed r`). If exit is `0`, it calls `k ()`; otherwise it **drops `k`** and returns the child's exit code. That's a 0-or-1-shot continuation—equivalent to `set -e` without shell's notoriously inconsistent subshell exceptions.
- **`or`** (`kOrElse`): runs the first `Closed r` in a child; if non-zero, tail-calls the second `Closed r` directly in the current process.
- **In-process `fs.*` (`fs.exists`, `fs.is_file`, `fs.is_dir`, `fs.mkdir`, `fs.write`):** execute directly via `stat(2)`/`mkdir(2)`/`open(2)`+`write(2)` (or temp-file + `rename(2)` when `atomic=true`) without spawning `test`, `mkdir`, or `/bin/sh`—critical inside minimal `pivot_root` sandboxes that don't ship coreutils.
- **Parameterized `def` (`def name $x @ys { ... }`):** lexically scoped (capturing earlier `let` bindings at definition site), alpha-renamed on expansion so internal `let` bindings never collide with caller variables, and verified acyclic by `ceActiveDefs` in [Check.hs](src/Kline/Frontend/Check.hs)—so `def` inlines cleanly without recursion or a runtime call stack.
- **`repeat max=N` & `--bounded`:** `repeat` optionally takes `max=N` to cap iterations statically; `kline check --bounded` rejects any script containing an unbounded `repeat`.
- **`try_exec`**: catches `ExecFailure` (e.g., `ENOENT`) on `executeFile` and falls through to `k`; if `execve` succeeds, the process image is replaced and `k` never runs.

---

### Level 4: `if` / `match` (Isolated) vs. `splice` / `splice match` (Open `K -> K` Prefix)

This is one of the deepest ideas in `kline`. Consider setting up process state conditionally before a shared command:

```text
#!/usr/bin/env kline

let {
  MODE = env.get APP_MODE default="dev"
}

# `if` (or `match`) followed by more statements runs the chosen branch in an
# ISOLATED child: `env.set` inside `if` does NOT leak to the parent!
if $MODE == "prod" {
  env.set ISOLATED "only-in-child"
  exit 0
} else {
  exit 0
}

# `splice match` chooses an OPEN K -> K prefix across multiple arms—mutating
# THIS continuation's state! (Binary `splice ... else splice ... else` also works.)
splice match $MODE {
  "prod" | "production" {
    env.set LOG_LEVEL "warn"
    fs.umask 0027
  }
  "staging" {
    env.set LOG_LEVEL "info"
    fs.umask 0027
  }
  _ {
    env.set LOG_LEVEL "debug"
    fs.umask 0022
  }
}

let {
  LVL = env.get LOG_LEVEL
}

# Tail `match` dispatches directly without an extra child process
match $MODE {
  "prod" | "production" { echo "prod mode=$MODE log_level=$LVL" }
  "staging"             { echo "staging mode=$MODE log_level=$LVL" }
  _                     { echo "dev mode=$MODE log_level=$LVL" }
}
```

If you accidentally write a terminal command inside `splice` or `splice match`:
```text
splice match $MODE {
  "prod" { exec echo "oops" }      # COMPILE ERROR!
  _      { env.set LOG_LEVEL "debug" }
}
echo "never reached"
```
`kline check` rejects it before execution:
```text
script.kl:2:12: 'exec' is a terminal action and cannot appear inside an open prefix (such as 'splice')
```

**Haskell rationalization (Why `Phase` Exists):**
In `execline`, `ifthenelse -s` (`magicscope`) was left undocumented because nothing prevented a branch from ending in a non-chain-loader that silently swallowed the rest of the script. Even in Haskell, giving `exec` return type `Kline r Void` isn't quite enough—a user could write `do _ <- exec ...; pure ()` to discard `Void` and sneak `exec` into a `Kline r ()` branch!

`kline` closes that loophole completely using a **phantom `Phase` index** ([Cont.hs](src/Kline/Cont.hs)):

```haskell
data Phase = Open | Closed

newtype Kline (p :: Phase) r a = Kline { runKline :: (a -> r) -> r }
type Prefix r = Kline 'Open r ()
```

- Every open combinator (`cd`, `envSet`, `envGet`, `capture`, `splice`, `spliceMatch`, `guard`, ...) is polymorphic in `p`: `Kline p r a`.
- Every terminal combinator (`exec`, `exit`, `orElse`, `matchTail`, `repeatWhile`) fixes `p ~ 'Closed`: `Kline 'Closed r Void`.
- Both `splice` and `spliceMatch` require `Prefix r = Kline 'Open r ()` for every arm:
  ```haskell
  splice      :: KlineOpen r => Cond r (Val r) -> Prefix r -> Prefix r -> Kline p r ()
  spliceMatch :: KlineOpen r => Val r -> [([Val r], Prefix r)] -> Prefix r -> Kline p r ()
  ```
Because `'Closed` never unifies with `'Open`, **it is mathematically impossible to smuggle `exec` into `splice` or `splice match`**—yet arms can still reference outer `Val r` bindings (because `r` is the same type variable) and use normal `do`-notation! And [Lower.hs](src/Kline/Frontend/Lower.hs) lowers `.kl` `splice` / `splice match` arms to `Prefix r`, so GHC itself double-checks our static checker.

---

### Level 5: Pipelines, Multi-Shot Continuations (`each` / `for`), and `defer`

```text
#!/usr/bin/env kline

let {
  ITEMS = ["alpha", "beta", "gamma"]
}

# Variadic pipeline: stages 1..N-1 fork with pipes; final stage runs in-process
run echo "== pipeline =="
pipe {
  fd.heredoc 0 """
alpha
beta
gamma
"""
  cat
} {
  grep "a"
} {
  tr "a-z" "A-Z"
}

# Statement-level `|` sugar desugars to the exact same `pipeAll` AST
run echo "hello world" | tr "a-z" "A-Z" | cut -d " " -f1

# Bounded parallel loop (single-threaded forkProcess + getAnyProcessStatus)
run echo "== parallel for (jobs=2) =="
for item in @ITEMS jobs=2 {
  echo "job: $item"
}

# Guaranteed cleanup even if the rest of the block fails!
defer {
  echo "== cleanup ran =="
}

# Direct multi-shot continuation: the ENTIRE remainder is the loop body!
each item in @ITEMS
echo "continuation item: $item"
```

**Haskell rationalization:**
Why couldn't `kline` just be `IO` or `StateT`? Look at `each` and `defer`:

```haskell
-- In `IO`, `a >>= k` ALWAYS runs `k` once in the current process.
-- In `Cont`, `each` invokes `k` N times (each in an isolated child)!
kEach :: Maybe Int -> ListVal r -> (Val r -> r) -> r

-- And `defer` runs `k` in a child first, then ALWAYS runs `cleanup`:
kDefer :: Closed r -> r -> r
```

And look at `pipeAll` in [Algebra.hs](src/Kline/Algebra.hs):
```haskell
pipeAll :: KlineTerm r => [Closed r] -> Kline 'Closed r Void
pipeAll []       = exit 0
pipeAll [final]  = liftAbort final
pipeAll (p : ps) = pipe p >> pipeAll ps
```
Each `pipe p` spawns `p` writing to a fresh pipe, moves the read end onto `stdin` (`fd 0`) of the current process, and calls `k pid`. By the time `pipeAll` reaches `[final]`, `final` runs directly in the current process with its `stdin` already wired—zero extra supervisor shell!

---

### Level 6: Immutable Secrets (`fd.heredoc`), `fd.lock`, and External `chain`

```text
#!/usr/bin/env kline

let {
  TOKEN = env.take API_TOKEN default="local-dev-token"
}

# Scrub caller environment so nothing stray leaks to the child
env.clear keep=[PATH, HOME]

# Pass secret via a kernel-sealed immutable memfd on fd 3:
#   - in-process (memfd_create + MFD_ALLOW_SEALING, no fork)
#   - never appears in `ps` (argv) or `/proc/pid/environ` (envp)
#   - F_SEAL_WRITE | F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_SEAL prevents tampering
fd.heredoc 3 """
token=$TOKEN
"""

# Advisory flock without spawning an external lock wrapper
fd.open 4 rw /tmp/kline-demo.lock
fd.lock 4 exclusive

# Close all stray fds >= 5 atomically via Linux close_range(5, ~0U)
fd.close 5..

# Interoperate seamlessly with external Bernstein chain-loaders
chain /usr/bin/env KLINE_WRAPPED=1
/bin/sh -c 'printf "wrapped=%s secret=%s\n" "$KLINE_WRAPPED" "$(cat <&3)"'
```

**Haskell & Static FD Typestate Rationalization:**
- **Static FD liveness & protected-FD tracking ([Typestate.hs](src/Kline/Typestate.hs)):** alongside `SecState`, `kline` threads an `FdState` recording known-open descriptors (`FdStd`, `FdRegular`, `FdSealed` from `fd.heredoc`, `FdSocket` from `fd.listen_*`, `FdLocked` from `fd.lock`) and bulk-close watermarks (`fd.close N..`). Accidentally writing `fd.close 3..` (which would close the sealed secret on FD 3 and release the `flock(2)` lock on FD 4!) or duplicating/locking an already-closed FD is a **compile-time error**. Inside forked child blocks (`guard`, `capture`, `defer`, ...), protected tags are demoted to `FdRegular` because closing an FD in a child cannot release the parent's `flock(2)`.
- **Chain-loader fusion:** in [Posix.hs](src/Kline/Backend/Posix.hs), `kChain` accumulates external chain-loader prefixes in `PosixCtx` (`posixChainPrefix`) rather than immediately re-execing `kline`. When `kExec` fires, it emits a single `executeFile` (`execve`) into the outermost wrapper with the final command appended—composing cleanly with `nice`, `s6-setuidgid`, `s6-setlock`, or `chroot`.

---

### Level 7: Full Modern Linux — Rootless Sandbox, Socket Activation & Security Typestate

Every modern Linux isolation primitive (`unshare`, `cap_drop`, `rlimit`, `no_new_privs`, `landlock`, `seccomp`, `uidgid`) is a **monotonic, irreversible `K -> K` transition** applied right before `execve()`. This script (see [examples/sandbox.kl](examples/sandbox.kl)) runs **completely unprivileged (no root, no Docker daemon)**:

```text
#!/usr/bin/env kline

let {
  ROLE = env.get SANDBOX_ROLE default="worker"
}

# 1. Pre-bind a listening TCP socket on fd 3 BEFORE locking down networking
fd.listen_tcp 3 "127.0.0.1:0"

# 2. Sealed immutable config on fd 4
fd.heredoc 4 """
role=$ROLE
sandbox=kline
"""

# 3. Rootless user + net + uts namespace isolation, then drop all userns caps
ns.unshare user net uts
ns.hostname "kline-sandbox"
sec.cap_drop all

# 4. Monotonic resource limits + Landlock + seccomp (order verified statically!)
sec.rlimit nofile=256 core=0 cpu=10s
sec.no_new_privs
sec.landlock {
  ro /etc /proc
  rx /usr /lib /lib64 /bin
  rw /dev/null
  net none                       # blocks new bind()/connect(); fd 3 still works!
  scope signals abstract_unix    # ABI v6+: blocks cross-domain kill() & abstract sockets
}
sec.seccomp profile=hardened deny=[clone3]  # native-arch cBPF: hardened profile + extra denied syscalls

# 5. Scrub environment & stray FDs, then run under race-free pidfd timeout
env.clear keep=[PATH]
fd.close 5..

timeout 5s {
  python3 -c 'import socket, os; s=socket.fromfd(3, socket.AF_INET, socket.SOCK_STREAM); ip, port = s.getsockname(); cfg = os.read(4, 256).decode().strip().replace("\n", ", "); print(f"host={os.uname().nodename} uid={os.getuid()} listen={ip}:{port} cfg=[{cfg}]")'
}
```

For privileged daemons, PID-isolated subtrees, or cgroup-managed jobs, you also have:
- `ns.unshare user pid mount` + `ns.proc /proc` (forks into true PID 1 inside a fresh PID namespace with `PR_SET_PDEATHSIG(SIGKILL)`, mounts a private `/proc`, and lets the kernel atomically reap all descendants on exit)
- Composable `sec.seccomp [profile=hardened|no-ptrace|no-io-uring] deny=[...]` (62 statically validated Linux syscall names compiled into one unified native-arch cBPF filter, or raw `file=<path>.bpf`)
- `sec.uidgid user=1000 group=1000` (with `sec.cap_drop all keep=[NET_BIND_SERVICE]` if needed)
- `fd.listen_unix 4 "/run/app.sock"`
- `proc.subreaper` and `proc.pdeathsig TERM`
- `proc.cgroup "/sys/fs/cgroup/my-job"` paired with `defer { proc.cgroup_kill "/sys/fs/cgroup/my-job"; exit 0 }` for atomic kernel-level subtree cleanup!

**Haskell & Static Typestate Rationalization:**
Raw Linux sandboxing has sharp ordering requirements that normally blow up with `EPERM` at runtime. Because `.kl` has no dynamic `eval` and finite control flow, [Typestate.hs](src/Kline/Typestate.hs) defines a single shared `Typestate` (`SecState` + `FdState`) threaded by [Check.hs](src/Kline/Frontend/Check.hs), [Verify.hs](src/Kline/Backend/Verify.hs), and [Sim.hs](src/Kline/Backend/Sim.hs):

```haskell
data SecState = SecState
  { secNoNewPrivs     :: !Bool      -- required before landlock / seccomp
  , secPriv           :: !PrivState -- PrivNormal -> PrivUnpriv on sec.uidgid
  , secKeptNetBind    :: !Bool      -- NET_BIND_SERVICE retained?
  , secHasUtsNs       :: !Bool      -- uts namespace entered?
  , secHasMountNs     :: !Bool      -- mount namespace entered?
  , secHasNetNs       :: !Bool      -- net namespace entered?
  , secHasPidNs       :: !Bool      -- pid namespace entered (PID 1)?
  , secUserNsCaps     :: !Bool      -- fresh userns capabilities active?
  , secCapsDropped    :: !Bool      -- SYS_ADMIN dropped?
  , secLandlocked     :: !Bool
  , secNetDenied      :: !Bool      -- Landlock net none without tcp_bind?
  , secSeccomped      :: !Bool
  , secMountBlocked   :: !Bool      -- seccomp denies mount/pivot_root?
  , secUnshareBlocked :: !Bool      -- seccomp denies unshare(2)?
  }
```

Across `splice` and `splice match` arms, `joinTypestate` (`joinSec` + `joinFd`) computes the conservative $n$-ary meet:
- **Positive guarantees** (`secNoNewPrivs`, `secHasUtsNs`, `secHasMountNs`, `secHasNetNs`, `secHasPidNs`, `secKeptNetBind`) use **`&&`**—all arms (including `_`, or the pre-match state if `_` is omitted) must establish them for downstream code to rely on them.
- **Irreversible losses/restrictions** (`secPriv == PrivUnpriv`, `secCapsDropped`, `secNetDenied`, `secMountBlocked`, `secUnshareBlocked`) use **`||`**—if *either* branch drops privileges, drops `SYS_ADMIN`, blocks networking, or blocks `mount`/`unshare`, downstream code cannot assume otherwise.
- **Isolated child blocks** (`guard`, `capture`, `for`, `if`, `timeout`) inherit the parent's `SecState` (matching Linux `fork()`), without leaking child transitions back to the parent, and demote protected FD tags via `fdForChild`.

That catches real kernel bugs at `kline check` time:
- `sec.landlock` or `sec.seccomp` before `sec.no_new_privs` → **compile error**
- `sec.cap_drop` after `sec.uidgid` (unless a fresh `ns.unshare user` granted userns caps) → **compile error**
- `fd.listen_tcp` on port `< 1024` after `sec.uidgid` / `sec.cap_drop all` (without keeping `NET_BIND_SERVICE`, which `kline` preserves across `sec.uidgid` via `PR_SET_KEEPCAPS` + ambient caps) → **compile error**
- `fd.listen_tcp` after `sec.landlock { net none }` (without an explicit `tcp_bind` exception) → **compile error**
- `ns.unshare net` (without `user`) or `ns.hostname` (without `uts` or after `sec.cap_drop all`) after `sec.uidgid`, or `ns.unshare` after `sec.seccomp` blocks `unshare` → **compile error**
- `ns.tmpfs`, `ns.bind_ro`, `ns.bind_rw`, `ns.pivot_root`, `ns.remount_ro`, or `ns.proc` before `ns.unshare ... mount` (and `ns.proc` without `pid`!), or after `sec.seccomp` blocks `mount` / `sec.cap_drop all` → **compile error**
- `fd.close 3..` or `fd.open 3` overwriting an active `fd.lock`, `fd.heredoc`, or `fd.listen_*` FD, or using a closed FD → **compile error**

*(Systems note: Linux returns `EINVAL` from `unshare(CLONE_NEWUSER)` if the process has >1 OS thread. `kline` builds with `-rtsopts -with-rtsopts=-V0` to disable GHC's background `ghc_ticker` thread so `unshare` runs in-process with PID stability, and [Posix.hs](src/Kline/Backend/Posix.hs) also includes a fork fallback when embedded as a library without `-V0`.)*

---

### Example 8 — Multi-Entry Recipes, Static `meta`, Rootless Mounts & Phase-Checked Hooks

Real build/packaging/deployment workflows need more than a single script: tools must inspect declarative metadata **without executing untrusted code**, invoke distinct lifecycle stages (`build`, `test`, `package`), mount ephemeral scratch spaces + read-only source trees rootlessly, and compose external `hooks.d/*.kl` extensions safely.

```text
meta {
  name    = "demo-pkg"
  version = "1.2.0"
  tags    = ["sandbox", "rootless"]
  sandbox = { network = false, tmpfs_mib = 16 }
}

def harden {
  sec.cap_drop all
  sec.no_new_privs
  sec.seccomp profile=hardened
}

entry build {
  let {
    NAME = meta.get name
    VER  = meta.get version
    SRC  = capture { mktemp -d }
    WORK = capture { mktemp -d }
  }
  defer { rm -rf $SRC $WORK }

  run /bin/sh -c 'printf "%s-%s\n" "$1" "$2" > "$3/source.txt"' _ $NAME $VER $SRC

  ns.unshare user net mount uts
  ns.tmpfs $WORK size=16MiB
  run mkdir -p "$WORK/src"
  ns.bind_ro $SRC "$WORK/src"
  harden

  cat "$WORK/src/source.txt"
}

entry test {
  let { TAGS = meta.list tags }
  echo @TAGS
}
```

See the full runnable version in [examples/recipe.kl](examples/recipe.kl).

**What happens:**
- `kline meta examples/recipe.kl` (or `--kv` for `.SRCINFO`-style lines) extracts `meta { ... }` **statically without executing commands**—the parser statically forbids `$var` or commands inside `meta`.
- `meta.get` and `meta.list` fold into compile-time literals during `kline check`.
- `ns.unshare user mount` switches mount propagation to `MS_REC | MS_PRIVATE` and satisfies `secHasMountNs` in the typestate checker; `ns.bind_ro` automatically preserves locked kernel mount flags from `statvfs(2)` so unprivileged `MS_REMOUNT | MS_RDONLY` succeeds on modern Linux.
- `defer { rm -rf $SRC $WORK }` runs in the parent host namespace after the isolated build child exits.

**External Fragments (`include`) & Phase-Checked Hooks (`Kline.Hooks`):**
- `include "common.kl"` expands fragments recursively at load time (with relative path resolution and cycle detection) before static/phase checking—so an `include` inside `splice` is still checked strictly in the `Open` phase.
- [Kline.Hooks](src/Kline/Hooks.hs) discovers and sorts `hooks.d/*.kl` files by `meta { stage, priority, targets }` and composes them around any stage via `runStageWithHooks`:
  - `env:<stage>` hooks are statically verified as **`Prefix r`** (`Kline 'Open r ()`)—they can set env vars, `rlimit`s, or mounts, but can **never** call `exec` or `exit`.
  - `pre:<stage>`, `post:<stage>`, and `finally:<stage>` hooks are verified as **`Closed r`** and wired with `guard` and `defer` (with `post` running cleanly outside the stage's sandbox, and `finally` running in priority order even on failure).
  - From the CLI, pass `--hooks-dir=<dir> --stage=<stage> [--target=<name>]` to `kline run`, `kline plan`, or `kline verify` to compose and inspect hooks without writing Haskell glue.

---

### Level 9: Rootless `ns.pivot_root` + PID-1 `/proc`, Capability Verification (`Verify`) & `seccomp_unotify` Auditing

Landlock denies access to forbidden host paths (`EACCES`), but **rootless `ns.pivot_root`** removes them from the mount table entirely—so host `/home`, `/root`, `/run`, and hardware `/dev/*` nodes return **`ENOENT`** before Landlock even runs. Pairing it with **`pid` + `ns.proc`** isolates process visibility and ensures the kernel kills every leftover descendant automatically when PID 1 exits:

```text
#!/usr/bin/env kline

let {
  WORK = capture { mktemp -d }
}
defer { rm -rf $WORK }

# 1. Enter unprivileged user + mount + pid (PID 1) + net + uts namespaces (keeping real UID!)
ns.unshare user net mount uts pid map_root=false
ns.hostname "kline-pivot"

# 2. Assemble a minimal read-only rootfs skeleton in an ephemeral tmpfs
ns.tmpfs /mnt size=64MiB
ns.bind_ro /usr /mnt/usr
ns.symlink usr/bin /mnt/bin
ns.symlink usr/lib /mnt/lib
ns.symlink usr/lib /mnt/lib64
ns.tmpfs /mnt/dev size=4MiB
ns.bind_rw /dev/null /mnt/dev/null
ns.proc /mnt/proc                  # private /proc for the new PID namespace
ns.bind_rw $WORK /mnt/work

# 3. Swap rootfs, drop old host mounts, and lock / read-only
ns.pivot_root /mnt
ns.remount_ro /

# 4. Defense-in-depth: drop userns caps + Landlock + hardened/custom seccomp
sec.cap_drop all
sec.no_new_privs
sec.landlock { ro /usr /proc; rw /work /dev/null; net none; scope signals abstract_unix }
sec.seccomp profile=hardened deny=[clone3]

fs.cd /work
/bin/sh -c 'ls / ; test ! -d /home && echo "host /home is ENOENT"'
```

**Canonical Round-Trippable Plans & Static Capability Verification (`Plan` + `Verify`):**
Every `kline plan` output (and Haskell `renderPlan` / `renderModulePlan`) emits strictly valid, parseable `.kl` assembly, and **`Kline.Backend.Verify`** interprets any continuation statically to extract and diff its kernel capability envelope:
```sh
kline plan   examples/sandbox.kl | kline check -
kline plan   --hash examples/sandbox.kl            # FIPS 180-4 SHA-256 of canonical plan
kline verify examples/sandbox.kl                   # human-readable capability manifest (--json for CI)
kline diff   --fail-on-widening old.kl new.kl      # exits non-zero if privileges/caps/syscalls widened
```
`kline diff` detects namespace removal (including `pid`), `pivot_root` removal, `net:none` removal, Landlock/kept-cap widening, per-syscall `seccomp` removals, new host mounts, and newly introduced unbounded `repeat` loops—all without executing the script.

**Cold-Path `seccomp_unotify` Auditing (`runPosixAudited`):**
When you want to see *why* a sandboxed binary failed without weakening enforcement, `Kline.Backend.Posix.runPosixAudited` (and `:audit` / `:step` in the REPL) installs a `SECCOMP_FILTER_FLAG_NEW_LISTENER` supervisor in the parent process:
- Allowed syscalls stay **100% kernel fast-path** (no hot-path overhead).
- Denied `sec.seccomp` syscalls (from `hardened`, `no-ptrace`, `no-io-uring`, or custom `deny=[...]`) and offline `net:none` IPv4/IPv6 `connect(2)`, `bind(2)`, and `sendto(2)` attempts trap cleanly to the parent, record deduplicated `(comm, syscall/target)` events (FNV-1a dedup before the 128-event cap), and reply `-EPERM` / `-EACCES`—zero enforcement bypass!

---

### Level 10: Interactive Sandbox & Supervision Shell (`kline repl`)

In batch mode, `kline` mutates the current process and vanishes on `execve()`. An interactive shell must stay alive—and **must never irreversibly Landlock or seccomp itself**.

`kline`'s `Open` vs. `Closed` phase split solves this cleanly by dividing session state in two:
1. **Reversible host state** (when no scope is active): `cd`, `env.set`, `env.unset`, `umask`, `let` bindings (`$scalar` / `@list`), `def` thunks, and `:load`ed `meta`/entries.
2. **A transactional stack of checked `Prefix` frames (`ScopeFrame`)**: irreversible kernel transitions (`ns.unshare`, `ns.pivot_root`, `sec.no_new_privs`, `sec.landlock`, `sec.seccomp`, `env.clear`, `fd.heredoc`) are pushed onto the active scope stack instead of mutating the shell process. Every command runs in a forked child with full fused setup + `execve()`, while the parent shell stays alive and un-sandboxed.

When a scope is active, `cd`, `env.set`, `env.unset`, `umask`, and `let` append **transactionally** to the top scope frame—so `env.set` survives an earlier `env.clear`, `cd /work` works inside `ns.pivot_root` (even if `/work` doesn't exist on the host!), and everything reverts cleanly on `scope pop`.

```text
$ kline
kline:~/proj> let { FILES = fs.glob "*.kl" }
kline:~/proj> scope scratch /work                       # persistent host temp dir bound at /work
pushed scratch scope 'scratch': /tmp/kline-scratch-1234-0 -> /work

kline[scratch|ns:mnt+scratch]:~/proj> scope push box {
...   sec.no_new_privs
...   sec.landlock { ro /etc; rx /usr /lib /lib64 /bin; rw /work; net none }
...   sec.seccomp profile=hardened
... }

# Live SecState + FD badge in the prompt (also surfaces `ns:pid`, `map_root`, `lock:fdN`, `sealed:fdN`)!
kline[scratch/box|nnp+ll+net:none+sc+ns:mnt+scratch]:~/proj> ls /work
kline[scratch/box|nnp+ll+net:none+sc+ns:mnt+scratch]:~/proj> :verify
kline[scratch/box|nnp+ll+net:none+sc+ns:mnt+scratch]:~/proj> :plan --hash curl https://example.com
kline[scratch/box|nnp+ll+net:none+sc+ns:mnt+scratch]:~/proj> :audit python3 -c 'import ctypes; ctypes.CDLL(None).syscall(425, 1, 0)'
[audit] exit=0, 1 kernel denial(s):
  seccomp(python3): io_uring_setup (#425)

# Turn an interactive session into a standalone execve() .kl script!
kline[scratch/box|nnp+ll+net:none+sc+ns:mnt+scratch]:~/proj> :export --replay run-box.kl
kline[scratch/box|nnp+ll+net:none+sc+ns:mnt+scratch]:~/proj> scope pop
kline[scratch|ns:mnt+scratch]:~/proj> scope pop         # deletes /tmp/kline-scratch-1234-0
```

**Interactive features built into `Kline.Repl`:**
- **Built-in raw-termios line editor (`Kline.Repl.LineEdit`):** single-threaded `poll()` loop (`-V0` safe), standard bindings (`Ctrl-A/E/K/U/W/L`, word movement), persistent history at `$XDG_STATE_HOME/kline/history` with `Ctrl-R` incremental reverse search, and multiline `{ ... }` / `"""..."""` continuations.
- **Kind-aware Tab completion & live typestate preview (`Kline.Repl.Complete`):** `$` completes *only* `KindScalar` variables; `@` completes *only* `KindList` variables; namespaces (`sec.`, `ns.`, `fd.`, ...), `scope` subcommands, `:step` / `:run` module entries, `def` thunks, and `%job` IDs all complete cleanly. While typing, `computeLiveHint` checks your buffer against `currentCheckEnv` in microseconds and displays dim inline typestate/kind errors or `prefix ok: +nnp +sc` previews.
- **Full POSIX job control + resumable `:audit`:** foreground `setpgid` / `tcsetpgrp` handoff, trailing `&`, `Ctrl-Z`, `jobs`, `fg [%id]`, and `bg [%id]`. Even backgrounded `:audit <cmd> &` jobs keep their `seccomp_unotify` listener FDs drained inside the prompt's `poll()` loop so audited children never stall in the kernel.
- **Recipe inspection & static verification:** `:load <file.kl>`, `:entries`, `:run [entry] [&]`, `:verify [cmd]`, `:plan [--hash] [cmd]`, `:plan --diff <entry1> <entry2>`, `scope load <prefix.kl>`, and `scope from-entry [--full] <file.kl> [entry]` let you inspect capability manifests, diff entries semantically, or drop straight into any recipe entry's exact sandbox!

---

### Level 11: Interactive Audited Entry & Op-Level Continuation Debugger (`:step` / `kline step`)

Because every `.kl` recipe is already a statically checked list of entries (`cmEntryOrder` or `meta.steps`) and every entry is a flat list of `CheckedOpen` ops followed by a `CheckedTerm`, `kline` ships a built-in two-level audited debugger—usable both standalone (`kline step`) and inside the REPL (`:step`):

#### 1. Entry-Level Stepping (`kline step examples/recipe.kl`)
Walks entries in `meta.steps` order (falling back to source declaration order `cmEntryOrder`), showing each entry's static `[SecState]` badge and running every step under `seccomp_unotify` auditing:

```text
$ kline step examples/recipe.kl
==> [1/2] build  [nnp+sc+ns:mnt,net,uts+tmpfs:ephemeral] (10 op(s))
Step [build]: [R]un / [v]iew / [d]ebug / [o]ps / [s]kip / [q]uit? d
kline debug shell [entry: build] (:quit or Ctrl-D to return to stepper)
kline[build|...]:~/proj> :plan
kline[build|...]:~/proj> :quit
Step [build]: [R]un / [v]iew / [d]ebug / [o]ps / [s]kip / [q]uit? r
demo-pkg-1.2.0
==> [1/2] build: ok (exit 0)
```
On failure, `kline step` prints any captured `seccomp_unotify` denials and enters a recovery loop (`[r]etry / [d]ebug / [o]ps / [v]iew / [s]kip / [q]uit`).

#### 2. Op-Level Continuation Stepping (`kline step --ops` or `[o]ps`)
Because `CheckedClosed` is literally `[CheckedOpen]` + `CheckedTerm`, you can **pause between any two kernel transitions** in a script—for example, *after* `ns.pivot_root` and *before* `sec.seccomp`—and drop into a live `[d]ebug` shell at that exact continuation point:

```text
$ kline step --ops examples/sandbox.kl
[1/13] let { ROLE = env.get SANDBOX_ROLE default=worker }
Op [1/13]: [S]tep / [c]ontinue / [d]ebug / [v]iew / [k]ip / [q]uit?
  -> bound $ROLE = "worker"
...
[5/13] ns.unshare user net uts
Op [5/13]: [S]tep / [c]ontinue / [d]ebug / [v]iew / [k]ip / [q]uit?
  -> sec: [ns:net,uts]
...
[9/13] sec.no_new_privs  [ns:net,uts]
Op [9/13]: [S]tep / [c]ontinue / [d]ebug / [v]iew / [k]ip / [q]uit? d
kline debug shell [step:script before op 9/13] (:quit or Ctrl-D to return)
kline[step:script|ns:net,uts]:~/proj> hostname
kline-sandbox
kline[step:script|ns:net,uts]:~/proj> :quit
Op [9/13]: [S]tep / [c]ontinue / [d]ebug / [v]iew / [k]ip / [q]uit? c
  -> completed (exit 0)
```

Notice how faithful this is to continuation semantics:
- Pre-sandbox `let` bindings (like `let { TMP = capture { mktemp -d } }`) are evaluated **once** and frozen so subsequent stepped ops and `[d]ebug` commands share the exact same temp directory.
- `defer { ... }` blocks are snapshotted with the prefix active at registration time and run in LIFO order inside `finally` when op-stepping exits (even on `[q]uit`).
- Pressing `[c]ontinue` fuses all remaining ops + terminal action into a single audited execution.

---

## 4. Using `kline` Directly as a Haskell eDSL (One Program, Four Backends)

Because the `.kl` frontend lowers into the exact same `KlineTerm r` algebra, you can write orchestration scripts directly in Haskell and run the **exact same polymorphic program** on all four backends:

```haskell
import Kline
import Kline.Backend.Plan   (planSha256, renderPlan)
import Kline.Backend.Posix  (runPosix)
import Kline.Backend.Sim    (MockOS (..), defaultMockOS, runSim)
import Kline.Backend.Verify (renderVerifySummary, verifyReport)

workerLauncher :: KlineTerm r => Kline 'Closed r Void
workerLauncher = do
  mode <- envGetOr "APP_MODE" (lit "dev")

  -- Type-checked open prefix splice: `exec` is statically impossible here!
  splice (CondEq mode (lit "prod"))
    (envSet "LOG_LEVEL" (lit "warn") >> rlimit [(RlimNofile, 4096), (RlimCore, 0)])
    (envSet "LOG_LEVEL" (lit "debug"))

  noNewPrivs
  landlock [LLPath LLRead (lit "/etc"), LLScope LLScopeSignals]

  lvl <- envGet "LOG_LEVEL"
  exec (lit "echo") [arg (concatVals [lit "launching mode=", mode, lit " log=", lvl])]
```

Now instantiate `r` four ways—zero code changes:

1. **Inspect & hash the canonical continuation plan without touching the OS:**
   ```haskell
   putText (renderPlan (closed workerLauncher))
   putText (planSha256 (closed workerLauncher))
   ```
2. **Statically verify typestate invariants & extract/diff capabilities (`Verify`):**
   ```haskell
   either (mapM_ putText) (putText . renderVerifySummary) (verifyReport (closed workerLauncher))
   ```
3. **Unit-test purely in memory with simulated fork isolation, FD tracking & Landlock (`Sim`):**
   ```haskell
   let (code, finalOS) = runSim defaultMockOS (closed workerLauncher)
   -- code == 0, simStdout finalOS == "launching mode=dev log=debug\n"
   -- simNoNewPrivs finalOS == True, length (simLandlock finalOS) == 1
   ```
4. **Execute on Linux—fusing syscalls in-process and vanishing on `execve()` (`Posix`):**
   ```haskell
   code <- runPosix [] (closed workerLauncher)
   ```

*(All four backends and the parser/checker are continuously cross-checked by a deterministic zero-dependency property/fuzz test suite in [test/Props.hs](test/Props.hs) that verifies plan round-tripping, idempotent plan rendering, `Check` ↔ `Verify` ↔ `Sim` agreement, and `--bounded` termination across hundreds of generated programs.)*

---

## 5. Architecture & Combinator Quick Reference

### Module Map

| Module | Role |
|---|---|
| [Kline.Cont](src/Kline/Cont.hs) | `Phase` (`Open`/`Closed`), `Kline p r a`, `closed` (`reset`), `prefix` (`K -> K`) |
| [Kline.Types](src/Kline/Types.hs) | `OpenMode`, `RlimitKind`, `LandlockRule`, `Cap`, `NsKind`, `SeccompSpec`, `knownSeccompSyscalls`, `Sig`, `Arg`, `Cond` |
| [Kline.Typestate](src/Kline/Typestate.hs) | Shared monotonic `SecState` + `FdState` typestate lattice & conservative `joinTypestate` meet |
| [Kline.Algebra](src/Kline/Algebra.hs) | Tagless-final `KlineOpen` / `KlineTerm` + monadic combinators |
| [Kline.Backend.Posix](src/Kline/Backend/Posix.hs) | In-process syscall fuser, PID-1 `ns.proc`, `execve` vanishing, job control & `seccomp_unotify` audit (`cbits/kline_linux.c`) |
| [Kline.Backend.Sim](src/Kline/Backend/Sim.hs) | Pure deterministic mock OS with fork isolation, FD tracking & simulated Landlock / `pivot_root` |
| [Kline.Backend.Plan](src/Kline/Backend/Plan.hs) | Canonical, round-trippable `.kl` assembly, multi-entry module serializer & pure FIPS 180-4 `sha256Hex` / `planSha256` |
| [Kline.Backend.Verify](src/Kline/Backend/Verify.hs) | Tagless-final static typestate verifier, capability manifest extractor (`VerifySummary`) & semantic differ (`diffVerifySummaries`) |
| [Kline.Frontend.Meta](src/Kline/Frontend/Meta.hs) | Pure static `meta { ... }` data model + JSON / `--kv` serializers |
| [Kline.Frontend.*](src/Kline/Frontend/Check.hs) | Single-pass `Lexer`, LL(1) `Parser`, static + typestate `Check` (parameterized `def`, `cmEntryOrder`), `Lower` to `Kline` |
| [Kline.Hooks](src/Kline/Hooks.hs) | Recursive `include` loader with cycle detection + phase-checked `hooks.d/` orchestration |
| [Kline.Repl](src/Kline/Repl.hs) | Transactional `Prefix` scope stack, job control, `:verify`, `:plan --hash|--diff`, `:audit`, `:export`, and `:step` / `runStep` debugger |
| [Kline.Repl.Complete](src/Kline/Repl/Complete.hs) | Pure kind-aware `$scalar`/`@list` + seccomp syscall Tab completion & inline live typestate preview |
| [Kline.Repl.LineEdit](src/Kline/Repl/LineEdit.hs) | Built-in raw-termios line editor, single-threaded `poll()` multiplexer, persistent history & `Ctrl-R` |

### CLI Cheatsheet

```sh
kline                                                           # interactive sandbox REPL (on TTY)
kline repl [--load=<f>] [--scope-entry=<f>:<e>]                 # launch REPL with preloaded module/scope
kline step [--ops] [--entry=NAME] recipe.kl [e...]              # audited entry or op-level continuation debugger
kline check [--prefix|--bounded] script.kl|-                    # parse + static/typestate verify (- reads stdin)
kline verify [--json] [--entry=NAME] [--hooks-dir=D --stage=S] script.kl|-  # extract static capability manifest
kline diff [--fail-on-widening] [--entry=NAME] old.kl new.kl    # semantic capability diff between two scripts
kline meta  [--kv]     recipe.kl|-                              # extract static meta { ... } without execution
kline entries          recipe.kl|-                              # list named entry blocks (source declaration order)
kline plan  [--hash] [--entry=NAME] [--hooks-dir=D --stage=S] script.kl|-   # print canonical plan or SHA-256
kline run   [--entry=NAME] [--hooks-dir=D --stage=S --target=T] script.kl -- args  # run via Posix fuser
kline script.kl arg1 arg2                                       # direct shebang execution
kline -c 'let { A = "hi" }; echo $A'
```
