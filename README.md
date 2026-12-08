# LTI spectral-gap convergence

**Research development branch.** A first analytical preprint and reproducible partial-formalization snapshot is prepared on [v0.1-preview](https://github.com/Quantum4242/lti-spectral-gap-convergence/tree/v0.1-preview). Read the [manuscript](https://github.com/Quantum4242/lti-spectral-gap-convergence/blob/v0.1-preview/MANUSCRIPT.md) and [verification record](https://github.com/Quantum4242/lti-spectral-gap-convergence/blob/v0.1-preview/VERIFICATION.md).

The main branch contains ongoing formalization work and may fail CI. The preview's frozen code passed 158/158 strict axiom audits; latest development run [48035495122](https://github.com/Quantum4242/lti-spectral-gap-convergence/actions/runs/48035495122) produced 211 standard reports but failed overall. The complete convergence theorem is not yet Lean-certified or independently refereed. No priority claim.


Private research and formal-verification workspace.

## Research question

We investigate completeness of the unrestricted locally translation-invariant (LTI) semidefinite hierarchy for spectral-gap certification in frustration-free nearest-neighbour spin chains.

Primary reference: Rai et al., *A Hierarchy of Spectral Gap Certificates for Frustration-Free Spin Systems*, Quantum 10, 2065 (2026), [arXiv:2411.03680v3](https://arxiv.org/abs/2411.03680v3), sections 2 and 5. Related open-problem catalogue: [problem 058](https://github.com/jgmcm/problems/blob/6eea3514ab25dc2c3f19bc7bebbd80aef7066ce4/catalogue/problems/058_lti_sdp_gap_hierarchy_completeness.txt).

## Intended theorem (not yet certified)

For a nonzero positive-contraction nearest-neighbour interaction with a unique infinite frustration-free state represented by an eventually injective translation-invariant MPS, the exact LTI lower certificates and the periodic spectral gaps above the entire zero eigenspace converge to the same infinite-chain local variational gap.

The analytical argument is a candidate, not a completed or independently refereed proof. The original unrestricted hierarchy and its precise cutoff must be retained. No novelty or priority claim is made.

## Verification status (2026-12-08)

- Last entirely successful audited build: [158/158](https://github.com/Quantum4242/lti-spectral-gap-convergence/actions/runs/48031125358), commit `293329ad8da4d12716e53938df1be42045559cc3`.
- Subsequent run [48034178056](https://github.com/Quantum4242/lti-spectral-gap-convergence/actions/runs/48034178056) produced 184 standard-axiom reports, but the overall build failed.
- Current code checkpoint `7534682525e83d8594f58558cc2cdbb1fd14ddd5`: 223 requested axiom audits; [run 48035495122](https://github.com/Quantum4242/lti-spectral-gap-convergence/actions/runs/48035495122) was in progress when this status was written.

A theorem count is not a fraction of the main theorem proved. Conditional interfaces are not instances of the intended physical construction.

## Reproducibility

Lean and Mathlib v4.36.0. See the pinned toolchain, Lake configuration, and [workflow](.github/workflows/lean.yml). The CI builds modules in dependency order and checks the exact set of requested axiom reports. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted; proof holes are rejected. A passing partial build does not imply the main theorem.

See [FORMALIZATION.md](FORMALIZATION.md) for historical checkpoints and [RELEASE_SCOPE.md](RELEASE_SCOPE.md) for first-release criteria.
