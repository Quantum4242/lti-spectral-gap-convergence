# LTI spectral-gap convergence

**Complete main theorem kernel-verified; release review in progress.** The strict 893/893 audit passed on [2026-12-09, run 48259298957](https://github.com/Quantum4242/lti-spectral-gap-convergence/actions/runs/48259298957), at proof-source commit `2f9694a7b43c2259c48684ecf829846bacc5e505`. This build restored the exactly fingerprinted, previously compiled 870-theorem prefix and recompiled the final 23 audited declarations. The main theorem uses only `propext`, `Classical.choice`, and `Quot.sound`. A [separate clean project rebuild](https://github.com/Quantum4242/lti-spectral-gap-convergence/actions/runs/48261002709) also passed 893/893 on 9 December 2026, without the project-prefix cache.

## Research question

Completeness of the unrestricted locally translation-invariant (LTI) semidefinite hierarchy for spectral-gap certification in frustration-free nearest-neighbour spin chains.

Primary reference: Rai et al., *A Hierarchy of Spectral Gap Certificates for Frustration-Free Spin Systems*, Quantum 10, 2065 (2026), [arXiv:2411.03680v3](https://arxiv.org/abs/2411.03680v3), sections 2 and 5. Related open-problem catalogue: [problem 058](https://github.com/jgmcm/problems/blob/6eea3514ab25dc2c3f19bc7bebbd80aef7066ce4/catalogue/problems/058_lti_sdp_gap_hierarchy_completeness.txt).

## Kernel-verified theorem

For a nonzero positive-contraction nearest-neighbour interaction annihilating the two-site tensor of an injective translation-invariant MPS, and a unique infinite frustration-free centered density family, the exact LTI SDP optima and the least strictly positive periodic eigenvalues converge to the same infinite-chain local variational gap.

See [`LTI.MainConvergence.ltiSpectralGapConvergence`](LTI/MainConvergence.lean) for the precise statement, including the finite-dimensional typeclass hypotheses and the injection condition at a positive block length. The periodic spectral-gap limit is a conclusion, not an assumption.

The formalized statement has passed its kernel and dependency-axiom audit. Independent mathematical review, comparison with the original literature's exact scope, priority investigation, and the final manuscript remain release tasks. No claim of priority or peer review is made.

## Verification and reproducibility

- Lean and Mathlib v4.36.0.
- [Current proof verification record](VERIFICATION_893.md).
- [CI workflow](.github/workflows/lean.yml): explicit dependency-order compilation and exact comparison of all 893 requested axiom reports; only the three standard axioms are accepted.
- Run the workflow manually or use `bash scripts/audit-clean.sh` for a clean project audit (no cached project proof prefix). Mathlib's pinned dependency cache is still used. The local script reproduces the CI steps but has not been independently run here.
- The default early `LTI.lean` module is not the full theorem entry point; use the CI compilation order and import `LTI.MainConvergence` after compiling its dependencies.

The earlier [v0.1-preview](https://github.com/Quantum4242/lti-spectral-gap-convergence/tree/v0.1-preview) remains a historical partial-formalization snapshot (158 audited declarations), not the current result. Its manuscript and verification record are retained at that revision. See [FORMALIZATION.md](FORMALIZATION.md) for historical checkpoints and [RELEASE_SCOPE.md](RELEASE_SCOPE.md) for release criteria.
