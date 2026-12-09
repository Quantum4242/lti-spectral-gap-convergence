# LTI spectral-gap convergence

**[alphaXiv AI Track — revised English manuscript](https://www.alphaxiv.org/abs/2612.lti-spectral-gap-injective-mps)** (public research note; not peer reviewed). The original GitHub research release and formal verification records are retained; the alphaXiv manuscript includes subsequent editorial and disclosure updates.

[![Release v0.2](https://img.shields.io/badge/release-v0.2-blue)](https://github.com/Quantum4242/lti-spectral-gap-convergence/releases/tag/v0.2) [![Lean audit 893/893](https://img.shields.io/badge/Lean%20audit-893%2F893-success)](https://github.com/Quantum4242/lti-spectral-gap-convergence/actions/runs/48261002709) [![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-gray)](lean-toolchain)

**Complete main theorem kernel-verified; [v0.2 research release published](https://github.com/Quantum4242/lti-spectral-gap-convergence/releases/tag/v0.2) (9 December 2026).** The strict 893/893 audit passed on [2026-12-09, run 48259298957](https://github.com/Quantum4242/lti-spectral-gap-convergence/actions/runs/48259298957), at proof-source commit `2f9694a7b43c2259c48684ecf829846bacc5e505`. This build restored the exactly fingerprinted, previously compiled 870-theorem prefix and recompiled the final 23 audited declarations. The main theorem uses only `propext`, `Classical.choice`, and `Quot.sound`. A [separate clean project rebuild](https://github.com/Quantum4242/lti-spectral-gap-convergence/actions/runs/48261002709) also passed 893/893 on 9 December 2026, without the project-prefix cache.

## Papers and research package

**Limits of LTI spectral-gap certification and completeness for injective matrix product state chains**

《LTI 谱隙认证的局限性与单射矩阵乘积态量子链的完备性》

| Resource | PDF / download | Source |
|---|---|---|
| English manuscript | [Read PDF](paper/paper-en.pdf) · [Download](https://github.com/Quantum4242/lti-spectral-gap-convergence/releases/download/v0.2/paper-en.pdf) | [LaTeX](paper/paper-en.tex) |
| 中文论文 | [阅读 PDF](paper/paper-zh.pdf) · [下载](https://github.com/Quantum4242/lti-spectral-gap-convergence/releases/download/v0.2/paper-zh.pdf) | [LaTeX](paper/paper-zh.tex) |
| Research package | [ZIP](https://github.com/Quantum4242/lti-spectral-gap-convergence/releases/download/v0.2/LTI-v0.2-research-package.zip) | [Release notes](https://github.com/Quantum4242/lti-spectral-gap-convergence/releases/tag/v0.2) |

[Release checksums](https://github.com/Quantum4242/lti-spectral-gap-convergence/releases/download/v0.2/SHA256SUMS) · [Manuscript directory](paper/) · [Clean verification record](VERIFICATION_893.md)

## Main results

The research began with the general convergence question in Rai et al., Quantum 10, 2065 (2026), §5. It has two complementary results under the convention that the periodic gap is the least strictly positive eigenvalue above the entire zero eigenspace.

| Model or hypothesis | LTI optimum | Periodic thermodynamic gap |
|---|---:|---:|
| Classical Ising chain | 1 at every considered level | 2 |
| Classical directed cyclic q-state chain (q ≥ 3) | 1/q at every considered level | 1 |
| Unique infinite frustration-free state, injective MPS tensor and the explicit two-site annihilation hypothesis | converges to g | converges to g |

The first two examples have multiple infinite frustration-free states, so they disprove unrestricted universal convergence but do not refute catalogue problem 058 or universal positive-gap detection. The last result proves the positive convergence theorem for the precise injective-MPS class. Its proof uses buffered sewing, relative energy comparison for unnormalized LTI matrices, and asymptotically isometric endpoint maps. Only this positive theorem and its Lean development are included in the 893-declaration audit; the classical examples have direct analytical proofs.

**v0.2 manuscript update (9 December 2026):** [English LaTeX](paper/paper-en.tex) · [中文 LaTeX](paper/paper-zh.tex) · [Manuscript build instructions and revision record](paper/README.md) · [Readable analytical exposition](MANUSCRIPT.md) · [Scope review](SCOPE_REVIEW.md).

Both anonymous manuscripts were compiled locally twice with XeLaTeX (10 pages each, three vector figures), checked for unresolved references and overfull boxes, and retain the historical AI acknowledgement (the revised alphaXiv manuscript corrects the research-tool attribution to OpenAI ChatGPT). The committed source blobs match the locally reviewed sources exactly. The published v0.2 PDFs were rebuilt from the reviewed source files and are available through the links above. See [v0.2 release notes](RELEASE_NOTES_v0.2.md), the [v0.2 release page](https://github.com/Quantum4242/lti-spectral-gap-convergence/releases/tag/v0.2), and the [publication workflow](.github/workflows/publish-v02.yml). This research release is not a peer-reviewed publication.

## Research question

Completeness of the unrestricted locally translation-invariant (LTI) semidefinite hierarchy for spectral-gap certification in frustration-free nearest-neighbour spin chains.

Primary reference: Rai et al., *A Hierarchy of Spectral Gap Certificates for Frustration-Free Spin Systems*, Quantum 10, 2065 (2026), [arXiv:2411.03680v3](https://arxiv.org/abs/2411.03680v3), sections 2 and 5. Related open-problem catalogue: [problem 058](https://github.com/jgmcm/problems/blob/6eea3514ab25dc2c3f19bc7bebbd80aef7066ce4/catalogue/problems/058_lti_sdp_gap_hierarchy_completeness.txt).

## Kernel-verified theorem

For a nonzero positive-contraction nearest-neighbour interaction annihilating the two-site tensor of an injective translation-invariant MPS, and a unique infinite frustration-free centered density family, the exact LTI SDP optima and the least strictly positive periodic eigenvalues converge to the same infinite-chain local variational gap.

See [`LTI.MainConvergence.ltiSpectralGapConvergence`](LTI/MainConvergence.lean) for the precise statement, including the finite-dimensional typeclass hypotheses and the injection condition at a positive block length. The periodic spectral-gap limit is a conclusion, not an assumption.

The formalized statement has passed its kernel and dependency-axiom audit. The exact scope comparison and local manuscript review are documented; external independent mathematical review and a comprehensive priority investigation are still outstanding. No claim of priority or peer review is made.

## Verification and reproducibility

- Lean and Mathlib v4.36.0.
- [Current proof verification record](VERIFICATION_893.md).
- [CI workflow](.github/workflows/lean.yml): explicit dependency-order compilation and exact comparison of all 893 requested axiom reports; only the three standard axioms are accepted.
- Run the workflow manually or use `bash scripts/audit-clean.sh` for a clean project audit (no cached project proof prefix). Mathlib's pinned dependency cache is still used. The local script reproduces the CI steps but has not been independently run here.
- The default early `LTI.lean` module is not the full theorem entry point; use the CI compilation order and import `LTI.MainConvergence` after compiling its dependencies.

The earlier [v0.1-preview](https://github.com/Quantum4242/lti-spectral-gap-convergence/tree/v0.1-preview) remains a historical partial-formalization snapshot (158 audited declarations), not the current result. Its manuscript and verification record are retained at that revision. See [FORMALIZATION.md](FORMALIZATION.md) for historical checkpoints and [RELEASE_SCOPE.md](RELEASE_SCOPE.md) for release criteria.
