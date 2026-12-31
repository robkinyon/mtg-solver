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
