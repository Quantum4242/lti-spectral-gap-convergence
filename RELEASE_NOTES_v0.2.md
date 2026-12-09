# v0.2 — LTI spectral-gap certification: obstructions and injective-MPS convergence

This research release contains the revised anonymous English and Chinese manuscripts, their LaTeX sources, the complete Lean proof, and reproducibility records.

## Results

- For the classical periodic Ising chain, the unrestricted LTI certificate optimum is 1 at every considered level, while the periodic gap is 2.
- For a cyclic q-state diagonal nearest-neighbour chain (q ≥ 3), the certificate optimum is 1/q and the periodic gap is 1. These examples have multiple infinite frustration-free states; they refute universal convergence under the periodic-gap convention, not the unique-state catalogue problem or universal gap detection.
- Under the explicit injective-MPS, two-site annihilation, nonzero positive-contraction and unique infinite frustration-free density-family hypotheses, both the exact unrestricted LTI SDP optima and the least strictly positive periodic eigenvalues converge to the same local variational gap. The periodic limit need not be assumed.

The positive theorem is `LTI.MainConvergence.ltiSpectralGapConvergence`. The two classical examples are direct analytical calculations, outside the Lean audit.

## Verification

- Proof-source commit: `2f9694a7b43c2259c48684ecf829846bacc5e505`.
- [Clean project rebuild](https://github.com/Quantum4242/lti-spectral-gap-convergence/actions/runs/48261002709): **893/893** distinct axiom reports passed, including the main theorem. Project proof cache was not restored; Mathlib dependency cache was used.
- All accepted audited declarations depend only on propext, Classical.choice and Quot.sound.
- The release workflow checks that the audited Lean source tree, root module, toolchain and Lake configuration have identical Git object hashes, and that both manuscript source hashes match the reviewed versions. Release PDFs are rebuilt from those exact sources; their binary hashes may differ from the locally compiled PDFs.
- The archived clean axiom list and reproduction script are in the source archive. See VERIFICATION_893.md.

## Scope

The primary source is Rai et al., Quantum 10, 2065 (2026), §5. The convergence theorem addresses the explicit unique injective-MPS case of catalogue problem 058. The manuscript explains the correspondence of hypotheses; no claim is made of external peer review, priority, universal gap detection, restricted Appendix D completeness, or a quantitative convergence rate.

This work was researched with the assistance of Codex. No author byline is included. No license is newly granted by this release.
