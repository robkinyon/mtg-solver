# Repository instructions

Run builds, verification and test suites in CI whenever possible. The
laptop has limited memory and CPU capacity. If CI is unavailable, use
another suitable host. Reserve the laptop for lightweight checks that
fit its available resources.

**No process here may ever be OOM-killed.** On the laptop, or any shared
host, run every build, verification, proof and test suite through
`tools/capped`, for example `tools/capped lake build`. It stops the job
deliberately, with exit status 99, before memory runs out. A memory limit
alone is not enough: a job that reaches one is OOM-killed, and that can take
the whole terminal session with it. A verifier's resource limit (Verus
`rlimit`, a Dafny time limit) does not bound memory. When `tools/capped`
stops a job, run it in CI or split the work; do not raise the limit.
[PHYSICAL_RECOMMENDATIONS.md](PHYSICAL_RECOMMENDATIONS.md) says what each
activity needs.

Before every commit, review the complete proposed change and the affected
code for anything superfluous or unneeded. Remove unnecessary code before
committing, including unused declarations, helpers, imports, state fields,
branches, duplicated logic, proof constraints, lemmas, and obsolete comments
or documentation. Prefer existing shared implementations and standard
library utilities where they preserve the required behavior.
Favor performance improvements that apply across deck configurations.

Keep each commit focused on its intended change. Verify that the cleanup
preserves required behavior and proof obligations, and run the relevant
verification and tests before committing. For Dafny result or performance
comparisons, use the end-to-end fixtures and add any missing regression case.

Full verification and the end-to-end suites run in CI, on every pull request
that touches `dafny/`. Verify only what you are changing
(`dafny/run.sh verify --filter-symbol NAME`) and run the tests that cover it,
then open a pull request (a draft is fine) for the full check.

Asked to review a pull request as the adversary, follow `adversary/README.md`
as it is on that pull request's branch.

## Setting up a development machine

The host needs Linux on x86-64 with a systemd user session (`tools/capped`
uses one). Install `git`, the GitHub CLI `gh`, `python3` with `venv`, `curl`,
`unzip`, `zip` and `pkg-config`. Sign in again with `gh auth login` and in each
agent; do not copy credential files between machines. Set the Git user name and
email. [PHYSICAL_RECOMMENDATIONS.md](PHYSICAL_RECOMMENDATIONS.md) gives the
memory and disk to allow.

The pins below live in the files named, and CI installs from the workflows in
`.github/workflows/`. Where this list and those disagree, they are right.

| Code | Install | Pinned in | Full check |
| --- | --- | --- | --- |
| `lean/` | [elan](https://github.com/leanprover/elan) | `lean/lean-toolchain` | `lean/check.sh` |
| `haskell/` | [ghcup](https://www.haskell.org/ghcup/): GHC 9.12.5, cabal 3.16.1.0 | `.github/workflows/haskell.yml` | `haskell/check.sh` |
| `cpp/` | g++ 15.2; a Python venv from `cpp/requirements.txt` on `PATH`; vcpkg, with `VCPKG_ROOT` set | `cpp/vcpkg.json` (vcpkg baseline) | `cpp/check.sh` |
| `rust-verus/` | [rustup](https://rustup.rs/), then `rustup toolchain install` in `rust-verus/`; `check.sh` fetches Verus and cargo-llvm-cov | `rust-verus/rust-toolchain.toml`, `rust-verus/scripts/tools.sh` | `rust-verus/check.sh` |
| `dafny/` | Dafny 4.11.0 from its release archive, which holds Z3 4.12.1 (set `Z3_SOLVER_PATH` to it); Go 1.26; Rust 1.93.1 | `.github/workflows/dafny.yml` | see `dafny/README.md` |

Run every local build, check and test through `tools/capped`, on a large
machine too. `LIMIT_MB` (default 5000) is the most a job may hold and
`FLOOR_MB` (default 2500) the memory it must leave free. Set them once for the
host, to what it can spare, and do not raise them to get a stopped job through.

Reviews by the adversary use a second agent, Codex CLI
([adversary/README.md](adversary/README.md)). Start a session for it in the
checkout and name it `mtg-solver-adversary`. A request can then be sent with
`codex queue --thread mtg-solver-adversary --message "Review PR #N per its
adversary/README.md." --resume`.

## Moving work between machines

Git carries only what is committed and pushed. On the old machine, first:

1. List branches with commits on no remote:
   `git log --branches --not --remotes --oneline`. Push each one.
2. Check every worktree (`git worktree list`) for uncommitted and untracked
   files (`git status`). Commit and push, or copy by hand.
3. Check `git stash list`. A stash is not pushed: apply it to a branch and push
   that, or drop it.

Then copy what Git does not carry. Clone to the same path as before, under the
same user name, so that these keep working:

- Claude Code's memory and session history for this repository:
  `~/.claude/projects/<the checkout's path, with each / as ->/`. It holds the
  user's standing decisions and where the work stands. It is private: never
  commit it here.
- Claude Code's settings, if wanted: `~/.claude/settings.json`,
  `~/.claude/statusline.sh` and `~/.claude/keybindings.json`.

Create worktrees again with `git worktree add`. Build trees are not worth
copying.
