# Scope and priority review — 9 December 2026

## Source comparison

The exact catalogue statement is [problem 058, pinned revision](https://github.com/jgmcm/problems/blob/6eea3514ab25dc2c3f19bc7bebbd80aef7066ce4/catalogue/problems/058_lti_sdp_gap_hierarchy_completeness.txt). The primary source is Rai et al., Quantum 10, 2065 (2026), DOI 10.22331/q-2026-04-13-2065. Equations (9)–(12) give the unrestricted LTI program, and section 5 explicitly leaves its completeness unresolved.

| Catalogue hypothesis | Verified theorem / interpretation |
|---|---|
| Finite on-site dimension | Finite nonempty physical index type |
| Algebraic PSD interaction, norm one | Arbitrary complex nonzero PSD contraction; norm-one PSD is a special case |
| Translation invariant nearest-neighbour periodic chain | `periodicBond h 1` and sum over ring |
| Unique infinite injective-MPS ground state | Exact theorem assumes uniqueness of all centered infinite FF density families, injective positive block length, and two-site tensor annihilation; correspondence explained in manuscript §1 |
| Positive existing periodic thermodynamic gap | Not required as an input; convergence of actual least positive eigenvalues proved |
| Optimal unrestricted LTI certificates | `ExactSDP.primalValue h n`, with paper locality = n+1 |
| Convergence to periodic thermodynamic gap | Both sequences tend to `PhysicalRayleighUpper.localGap h ω` |

The cutoff in paper Eq. (9) is 1 ≤ separation ≤ locality−3 for two-site h; Lean uses 1 ≤ separation ≤ n−2, exactly the same after locality=n+1. The auxiliary Hermitian variable is supported on one fewer site in both. Paper Eq. (17) adds the furthest disjoint pair; if using that convention, its positivity gives a sandwich between the verified lower optimum and the periodic gap, for sufficiently large volumes. The latter alternative is a mathematical observation, not a separately audited theorem. Appendix D's extra restriction is not covered.

## Literature search

Queries included the exact title and combinations of Rai, LTI, spectral gap, completeness, injective MPS, convergence and sewing. Sources: [published article](https://doi.org/10.22331/q-2026-04-13-2065), [catalogue](https://jgmcm.github.io/problems/), [Rao arXiv:2510.08427v2](https://arxiv.org/abs/2510.08427). Rao's finite-system NPA construction on an exterior-power representation differs from the fixed-locality LTI certificate in the thermodynamic limit. No matching prior solution surfaced in this targeted search. The result is provisional; it is not a comprehensive citation-network or repository search and does not establish novelty.

## Classical obstructions (analytical, not Lean-audited)

The revised manuscript adds the Ising chain with certificate optimum 1 and periodic gap 2, and a cyclic q-state diagonal chain with optimum 1/q and periodic gap 1. Both violate infinite-state uniqueness. The direct calculations address the broader convergence question in Rai et al. §5 and do not refute catalogue #058. They do not show failure of positive-gap detection. The original 893-declaration audit scope is unchanged.

## Release checklist

- [x] Main theorem kernel-verified and exact 893-name axiom audit accepted.
- [x] Original unrestricted program and catalogue statement compared.
- [x] Revised analytical manuscript with collar-action description and theorem-to-code map.
- [x] No-project-cache rebuild completed: run 48261002709, 893/893.
- [x] Local manuscript self-review and targeted literature search; anonymous manuscript and Codex acknowledgement selected by the repository owner.
- [ ] External independent review and comprehensive priority investigation (not a prerequisite for a research release; no priority or peer-review claim).
- [x] Typeset English and Chinese manuscripts locally; final narrative-revised sources and reproduction instructions committed.
- [x] Explicit audited build order and reproduction script retained; the full theorem entry is `import LTI.MainConvergence` after the audit build.
- [x] v0.2 release workflow prepared with exact proof/source hash checks and PDF assets.

The release is an explicitly scoped research release, not a claim of peer-reviewed publication. The publication workflow must succeed before a release tag is reported as completed.
