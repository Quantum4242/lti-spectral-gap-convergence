# Complete proof audit — 2026-12-09

## Verified checkpoint

- Proof-source commit: `2f9694a7b43c2259c48684ecf829846bacc5e505`
- [Workflow run 48259298957](https://github.com/Quantum4242/lti-spectral-gap-convergence/actions/runs/48259298957), conclusion success, completed 2026-12-09 08:18:24 UTC.
- Job 148148786028.
- [Audit artifact 16261814845](https://github.com/Quantum4242/lti-spectral-gap-convergence/actions/runs/48259298957/artifacts/16261814845).
- Artifact ZIP SHA-256 (GitHub artifact metadata): `493fc8ba943b30c066c45e0656b37983ce8344613c6317bbb31c460574de7de7`.
- Previously verified prefix: 870 requested reports, restored by exact source/toolchain/dependency fingerprint; prefix built and saved during [run 48256710642](https://github.com/Quantum4242/lti-spectral-gap-convergence/actions/runs/48256710642).
- Fresh final compilation: 23 requested reports, all standard axioms; complete combined audit checked 893 distinct requested declarations against the exact source-derived name set.
- Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`. No `sorryAx` in the accepted audit.
- Main theorem: `LTI.MainConvergence.ltiSpectralGapConvergence`.

## Remaining release gate

A clean project rebuild of the identical proof sources is required before a new release. The workflow supports manual dispatch or a push whose commit message contains `[clean-audit]`, both bypassing project-prefix restoration. The current documentation/workflow-only change does not alter any Lean source or toolchain declaration.

A passing Lean audit establishes the stated formal theorem, not the originality of the result, independent refereeing, or equivalence to a broader informal conjecture without a statement-level comparison. The paper and final release must retain the exact hypotheses and definitions.
