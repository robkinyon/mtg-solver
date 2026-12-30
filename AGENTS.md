# Repository instructions

Run builds, verification and test suites in CI whenever possible. The
laptop has limited memory and CPU capacity. If CI is unavailable, use
another suitable host. Reserve the laptop for lightweight checks that
fit its available resources.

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
