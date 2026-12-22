# Repository instructions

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
