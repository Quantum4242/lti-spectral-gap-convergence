# Formalization history (archived development checkpoints)

**Current status: complete.** The 97 project modules and all 893 declared axiom reports, including `LTI.MainConvergence.ltiSpectralGapConvergence`, passed the clean project audit [48261002709](https://github.com/Quantum4242/lti-spectral-gap-convergence/actions/runs/48261002709). The earlier checkpoints below are preserved as historical records, not outstanding tasks. See [VERIFICATION_893.md](VERIFICATION_893.md) for current verification and [RELEASE_NOTES_v0.2.md](RELEASE_NOTES_v0.2.md) for release scope.

---

# Private verification checkpoint

Target: catalogue problem 058, convergence of the unrestricted nearest-neighbour LTI SDP hierarchy for a unique injective MPS FF state and a positive periodic gap. Source: Rai et al., Quantum 10, 2065 (2026), https://arxiv.org/html/2411.03680v3.

Candidate stronger theorem: the hierarchy and periodic gaps converge to the local variational gap, with candidate O(log(n)^3/n) error for positive gap.

## Stage 1: scalar infrastructure
LTI.lean proves conditional real-number and finite-sum lemmas from the candidate proof. No result here asserts the physical theorem. CI compiles this file and audits all six theorem dependencies. Do not label the main problem solved on the basis of this stage.

## Outstanding (not imported as axioms)
- Define spin-chain local matrices, embeddings, partial trace, LTI primal/dual and prove strong duality/soundness.
- Primitive MPS transfer convergence, support intersection and standard parent gap (identify exact literature hypotheses).
- Prove buffered virtual sewing, mass bounds, exact boundary annihilation, fixed local excitation representation.
- Infinite-state compactness and local relative energy comparison without a trace bound.
- Local variational inequalities and periodic ground-space compression, including zero gap branch.
- Assemble original problem statement, then quantitative weighted PSD coboundary comparison.
- Full axiom audit and priority search.

No external review or full Lean verification yet. Repository is private for research validation.

## Checkpoint 2 and 3

Run 47996241128: all nine scalar and real reset/Gram lemmas compiled and passed the standard-axiom audit. See the linked workflow log. Stage 3 introduces actual complex matrix tensors and unnormalized chain operators. The three new MPS results concern contraction, context annihilation, and complex reset mass. The chain module defines physical words, partial traces, exact local consistency, positive matrices, embedded bonds, and the dual objective. The pairing identity is a first step toward proving shifted expectations. These do not yet establish the physical Gram bounds, compactness comparison, or convergence theorem. Stage 3 status: pending CI.

## Checkpoint 4

Run 47996781178 completed successfully: all 13 audited theorems depend only on propext, Classical.choice and Quot.sound. Stage 4 adds the explicit periodic trace contraction and the injective-block local excitation representation, including the quantification over arbitrary finite buffer spaces after the local operator has been chosen. It also adds right partial-trace pairing and the complement compression matrix identity. These are pending CI. The full physical sewing and local energy comparison remain open formalization tasks.

## Checkpoint 5 (pending CI)

CenteredLimit defines the concrete family of matrix marginals on odd centered intervals, and proves compact extraction under uniform entry bounds, eventual positivity and trace-one preservation, consistency under outer-site partial trace, and passage of fixed local expectation limits/lower bounds. GramEntry establishes the required bound for normalized Gram factors; arbitrary positive-matrix factorization and construction of the actual compressed finite-volume sequence remain to be connected. The theorem about physical relative energy comparison has not yet been established in Lean.

## Checkpoint 6/7

Run 47997347930 verified 16 of 18 theorems; the remaining two were blocked by an unscoped matrix-vector notation. Commit 59740f4 replaced this by Matrix.mulVec. Stage 7 adds actual rectangular virtual Kraus matrices, their total mass identity, contraction with the inserted buffer, exact sewn-window coefficient identity for products of endpoint windows, and the boundary second-moment bound on complex vectors. The latter takes the physical norm bound and exact annihilation as explicit hypotheses; their derivation for the full whitened physical maps remains outstanding. No full physical theorem is claimed. Stage 7 pending CI.

## Checkpoint 9 (pending CI)

Define a genuine infinite density family via positive trace-one compatible centered marginals, and infinite FF via vanishing expectation of every embedded bond (not just translation-invariant states). Two compactness contradiction theorems connect these definitions to the uniqueness assumption: no anomalous compressed marginals, and no uniformly deviating local expectation along asymptotically FF states. The finite-volume compression/marginal construction, uniform trace estimates, and transfer-matrix limit are still required; these theorems do not establish the LTI relative comparison by themselves.

Dependency investigation: LionSR/TNLean main uses Lean/mathlib v4.36.0-rc1, plus QICLean, cslib and other pinned dependencies; quantum-atlas-ai/qatlib main uses v4.35.0 with Physlib v4.35.0. Neither matches this repository's v4.36.0. Both advertise Apache-2.0. Do not import their results without version porting, exact statement matching and axiom audit.

## Checkpoint 11/12 (pending CI)

Run 47999121566: all Chain theorems (including the two compactness contradictions) and all MPS theorems except sewnWindowIdentity produced standard axiom reports; that identity failed because the nested finite sums were aligned in the wrong index order. Commit 08624af corrected the permutation. Stage 12 adds a bridge from the explicit Chain.Positive predicate to Mathlib PSD, trace pairing, positivity of the unnormalized energy pairing, complement compression positivity and exact trace pairing, and entry bounds for arbitrary normalized positive matrices. These new theorems require CI; the construction of the actual compressed sequence from the LTI energy bounds remains outstanding.

## Checkpoint 13: batch repair, pending CI

Run 48000841087 failed in the new MatrixBridge; the previous 32 theorems and expectationTrace had standard axiom records. Repairs: explicit complex order (rather than abstract RCLike projection), Matrix.Norms.L2Operator scope, decidable physical indices, explicit trace rotation, real coercion of powers. Added positivity/trace preservation for physical one-site and centered partial traces, and the resulting normalized entry estimate. These address the concrete finite-to-infinite density-family construction; the uniform sewn-mass bound, actual relative comparison, MPS transfer and SDP duality remain unfinished. No local Lean executable available; these edits were statically reviewed against Mathlib v4.36.0, not locally compiled. CI now restricts push triggers to code/config, cancels superseded runs, and requires an exact match of audited declaration names, accepting both standard dependencies and genuinely axiom-free reports. No weakening of kernel audit.

## Checkpoint 14: explicit finite-volume marginal family

Run 48002096056 completed successfully; all 45 audited declarations passed, including the full sewn-window coefficient identity and MatrixBridge. This batch constructs all centered marginals by recursive partial trace from a single finite positive matrix, pads unavailable intervals by zero, proves trace and consistency, normalizes by the common mass, and combines the construction with the previously verified compactness contradiction in noFiniteAnomalousSequence. It removes independent consistency, trace-one and entry-bound assumptions from that contradiction. Remaining physical inputs are explicit construction of the support-compressed LTI counterexample sequence, local-observable lifting and energy preservation through restriction, and the uniform mass bound from whitened physical sewing. This batch is static-reviewed only, pending one CI run. No claim of completion of #058.

## Checkpoint 15: physical observable restriction and compression mass (pending CI)

Run 48003165841 failed. The previous 45 declarations and five independent new restriction/scaling lemmas have standard axiom reports. The remaining seven depend on the cast reflexivity and matrix-versus-function scalar action errors. This batch explicitly types recursive marginals and their normalization as matrices, uses cast reflexivity and an explicit trace_smul rewrite. It additionally formalizes the adjoint of physical centered partial trace via an environment-word bijection, iterated local observable embeddings, exact trace pairing, and support-compression mass and unit lower bound. The upper bound on mass from buffered sewing is still unproved. The main theorem is not yet formalized. No local Lean compiler; all changes in this batch await one CI run.

## Checkpoint 16: physical buffered Kraus mass (pending CI)

Run 48004489503 completed successfully: 65/65 audited declarations have only standard axiom dependencies. This batch introduces tensorBlock and proves multiplicativity of the lower and upper Gram bounds for arbitrary entangled vectors; proves orthogonal support/complement mass splitting and the append-vector mass identity; defines the rectangular physical Kraus matrix action; derives the combined mass bounds from input/output block Gram bounds and the explicit reset map. The physicalKrausMassBounds statement includes Win*G*P=P, the Hermitian projection identities, and block Gram estimates as explicit hypotheses; it does not assert that the whitened MPS maps already satisfy these inputs. Remaining: MPS transfer primitivity and whitening; exact annihilation for the full whitened map and interior intertwining; operator trace estimates, the physical LTI comparison, strong duality, and the convergence theorem. All new code is statically reviewed only, no local Lean available. One batched CI-triggering commit, no polling.

## Checkpoint 19: selected channel batch (pending CI)

Run 48005748693 failed with 70/74 standard-axiom reports: the unavailable Complex.sum_re lemma and rectangular multiplication elaboration blocked four declarations. Both have been repaired in one batch. The selected first 13 Kraus declarations establish channel trace pairing, positivity, monotonicity, and conditional interior square bounds. They were statically reviewed, and the numerical audit was rerun (100 random channel cases, worst relative residual 1.1769e-14; 50 transfer cases and 24 exact Gram identities). Local Lean unavailable. Remaining three Kraus boundary theorems, Transfer and Intertwine drafts (31 declarations) deliberately held out of this commit. Full MPS assembly, primitivity/whitening, mass and intertwining instantiation, relative comparison and SDP duality remain unfinished. No release, no claim that problem 058 has been formally solved.

## Checkpoint 21: finite transfer module (pending CI)

Run 48008363425 completed with 86/87 standard-axiom reports. The Kraus module passed. The sole failed declaration physicalKrausMatrix had a residual reflexive-looking equality after simplification; added a final reflexivity tactic. This batch submits nine exact transfer/Gram declarations from the prior reviewed local draft. The endpoint whitening/limit declarations, GaugeReset, Intertwine and remaining boundary-energy declarations are deliberately held back. The new local PerronMinorization draft derives rank-one strict positivity directly from a uniform block Gram lower bound; 100 random complex cases passed an independent numerical check (amplitude residual 3.424e-16). The general positive-matrix minorization, existence of Perron eigenvectors and primitive limit still need formal proof. No local Lean compiler. The new CI is not yet verified. No complete main theorem or priority claim.

## Checkpoint 24: repaired transfer and conditional whitening (pending CI)

Run 48009502653: 91/96 standard-axiom reports. Fixed the finite sum ordering by explicit nested congruence and a separate contraction calc. Submitted seven conditional endpoint-product/whitening lemmas and four Gram-factor strict-positivity estimates. The latter are not yet the PSD-order minorization theorem. Locally drafted a positive-cone geometric series limit via normalized Gram entry bounds, monotonicity of positive unital maps, summability and entrywise vanishing remainder (ten declarations, not submitted). Reran the earlier series audit: 3100 iterates, relative expansion residual 2.180e-14; 288 exact finite-iteration rational identities. These are tests, not Lean verification. Compact Perron attainment, normalization, general PSD minorization, primitive limit, complete physical sewing and main LTI convergence are still unfinished. No local Lean compiler; one batched CI-triggering commit, no polling.

## Checkpoint 29: finite Perron maximum batch (pending CI)

Run 48011925097 completed successfully, 107/107 audited declarations with standard axioms. Submit 13 independent declarations for injective mass bounds, maximal subeigenvector slack contradiction, positive trace and density compactness, and compact maximum attainment. The original local drafts were reviewed and explicit matrix/sum expressions clarified. Do not treat these new declarations as verified until CI completes. The weighted geometric convergence and complex four-Gram extension remain local drafts; the latter's numeric test recorded 100 random matrices, 500 positive-map iterates and 24 exact Gaussian-integer identities (see batch28 NUMERICAL.txt). The spectral trace cap, positive seed, full PSD minorization and composition theorem remain unsubmitted, as do the assembly of physical sewing, relative comparison and SDP strong duality. No local Lean compiler. No claim of main theorem completion.
