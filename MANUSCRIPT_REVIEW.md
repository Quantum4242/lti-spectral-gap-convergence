# v0.2 manuscript review — 9 December 2026

The proved statement and its exact finite-matrix hypotheses are frozen at proof-source commit `2f9694a7b43c2259c48684ecf829846bacc5e505`. The [clean audit](https://github.com/Quantum4242/lti-spectral-gap-convergence/actions/runs/48261002709) at commit `940efea8f49678ecc4259d965d7f37b9581d8e86` passed all 893 prescribed reports without project-prefix caching.

## Statement and proof review

- The original published PDF, [Rai et al., arXiv:2411.03680v3](https://arxiv.org/pdf/2411.03680), was inspected at PDF pages 4 and 13, including the locality cutoff and open completeness question. Equation (9), with interaction range 2, has separations 1 through locality minus 3, exactly matching the Lean objective after the index shift by one. The arbitrary Hermitian coboundary variable allows either overall sign convention.
- Catalogue #058 is a narrower case than the original article's general question. Unique infinite FF density family, injection at a positive length and two-site tensor annihilation are the exact formal hypotheses. The conventional injective-MPS interpretation is explained in the manuscript; it is not a separate formalization of infinite operator-algebraic state theory.
- Checked the input/output coordinate order against PhysicalSewing.inputOrder and outputOrder, and the inverse outer/buffer reset against SewingGauge.actualReset. The inner inverse factor is ordered right then left.
- The relative comparison only needs the parent-positive normalized inputs. Zero parent expectation satisfies the comparison automatically. The buffer/input/endpoint order of limits is preserved, as is the separate zero-gap argument.
- A product-vacuum commuting model provides an exact normalization check below. It is not an extra general theorem or an extension of the Lean audit.

## Exact normalization check

Take p = |1><1| and h = (p⊗I + I⊗p)/2, so that H_N = Σ p_i and Δ_N = 1. The infinite product vacuum is the D=1 injective MPS, with local variational gap 1.

For locality n≥5 use γ=1 and Y=-p_1/4 on n-1 sites. The primal slack equals

    p_1 p_2 + (p_1 p_3 + p_2 p_3)/2 + Σ_{s=2}^{n-3}{h_1,h_{1+s}},

which is positive. The unnormalized dual matrix formed by summing all single-excitation basis projectors is LTI (each edge partial trace gives the vacuum projector plus the sum of remaining single-excitation projectors), with Tr(ρh_1)=1 and Tr(ρC_n)=1. Thus γ_n=1 exactly. The accompanying integer-arithmetic script was run on all binary configurations for n=5,...,12; every case passed.

## Literature screen

Repeated targeted searches combining Rai, LTI, spectral gap, completeness, convergence, injective MPS, buffered sewing and GitHub did not surface an earlier proof matching the exact statement. The original published paper explicitly leaves the general 1D completeness question open. [Sujit Rao's distinct finite-system hierarchy](https://arxiv.org/abs/2510.08427v2), first posted 9 October 2025 and revised 2 October 2026, uses NPA and an exterior-power representation. It does not establish the fixed-locality thermodynamic LTI limit proved here. The searches are not exhaustive, and this self-review is not external refereeing or proof of priority.

## Release status

The bilingual anonymous LaTeX manuscripts are prepared locally with two vector schematic figures and the requested Codex acknowledgement. PDF/source files have not been uploaded to GitHub in this step. All Lean sources are unchanged. No new CI run or release tag has been triggered. A formal journal submission can have separate authorship and AI disclosure requirements.
