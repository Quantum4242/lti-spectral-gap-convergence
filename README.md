# LTI spectral-gap convergence

**v0.1-preview — analytical research preprint with partial Lean verification.**

[Read the manuscript](MANUSCRIPT.md) · [Verification record](VERIFICATION.md)

This project investigates convergence of the unrestricted LTI SDP hierarchy of Rai et al. for frustration-free chains with a unique infinite eventually injective MPS state. The manuscript presents a buffered-sewing argument for qualitative convergence to the local variational gap, and a finite-level relative energy comparison on unnormalized LTI dual matrices.

The complete analytical argument is provided for mathematical review. It is not independently refereed or fully Lean-certified. This version does not claim priority or a verified solution of catalogue problem 058.

## Reproduce the partial formalization

The Lean source tree is frozen at a successful checkpoint: [158/158 standard-axiom audits](https://github.com/Quantum4242/lti-spectral-gap-convergence/actions/runs/48031125358), code commit `293329ad8da4d12716e53938df1be42045559cc3`. See VERIFICATION.md and the pinned toolchain and CI workflow. Development continues separately on main.

The quantitative refinement is outside this first preview. Project repository: [Quantum4242/lti-spectral-gap-convergence](https://github.com/Quantum4242/lti-spectral-gap-convergence). Authorship and licensing metadata have not been assigned in this preparation.
