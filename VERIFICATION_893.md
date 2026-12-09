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

## Clean rebuild — passed

- [Run 48261002709](https://github.com/Quantum4242/lti-spectral-gap-convergence/actions/runs/48261002709), success, completed 2026-12-09 08:37:11 UTC.
- Commit `940efea8f49678ecc4259d965d7f37b9581d8e86`; identical Lean sources to the proof-source commit. Job 148154581493.
- Project-prefix restore and save both skipped. Mathlib dependency cache used, all 97 project modules freshly compiled.
- 893 reports, 893 distinct names, 893 standard-axiom reports. Both final declarations passed.
- [Artifact 16263033347](https://github.com/Quantum4242/lti-spectral-gap-convergence/actions/runs/48261002709/artifacts/16263033347), SHA-256 `593bbe39d7ab2d31f58b97619b49d539fb7a8c39d9718c2465495b4d589a9ba7`.
- The exact declaration/axiom list extracted from that job's decoded log is preserved in [audit/axioms-clean.tsv](audit/axioms-clean.tsv).
- Local reproduction: `bash scripts/audit-clean.sh` from a checkout with Elan and Python 3. This script is derived from the passing CI workflow; it has not been separately executed in this chat environment.

## Publication review

A passing Lean audit establishes the stated formal theorem, not the originality of the result, independent refereeing, or equivalence to a broader informal conjecture without a statement-level comparison. The paper and final release must retain the exact hypotheses and definitions.
