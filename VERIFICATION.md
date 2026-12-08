# Verification record — v0.1-preview

## Frozen code

The release-preview branch is based on commit `293329ad8da4d12716e53938df1be42045559cc3`, whose [GitHub Actions run 48031125358](https://github.com/Quantum4242/lti-spectral-gap-convergence/actions/runs/48031125358) succeeded with 158/158 requested axiom reports. The release-preparation commit changes documentation only. This is a reproducible partial verification checkpoint, not a Lean theorem proving the main convergence statement.

The code uses Lean and Mathlib v4.36.0. Reproduce with the workflow in .github/workflows/lean.yml, which compiles each module in dependency order and matches the requested axiom audit exactly. Standard allowed dependencies are propext, Classical.choice, Quot.sound. Errors, missing reports, and sorryAx are rejected.

## Relation to the manuscript

| Manuscript step | Code at the frozen checkpoint | Scope |
|---|---|---|
| Scalar/local moment and second-moment estimates | LTI.lean | Conditional finite-sum/scalar lemmas |
| MPS contractions and fixed local excitation | LTI/MPS.lean | Finite tensor identities, not the full physical construction |
| Finite marginals and compactness | LTI/Chain.lean | Centered density-family construction and conditional contradiction |
| Channel energy inequalities | LTI/Kraus.lean | Trace pairing, positivity and conditional interior bounds |
| Transfer and Gram identities | LTI/Transfer.lean | Exact identities and conditional whitening |
| Perron minorization, compactness and weighted convergence | LTI/InjectiveGram.lean, LTI/Perron*.lean | Positive matrix and Perron interfaces up to the weighted positive limit |

The full complex-to-single-site transfer assembly, constructive whitening, actual physical sewing, full local comparison, variational gap and SDP convergence are not certified as one theorem by this branch. Standard cited literature theorems and SDP duality are not yet formalized in this project.

## Later development

Run [48035495122](https://github.com/Quantum4242/lti-spectral-gap-convergence/actions/runs/48035495122) on commit 7534682525e83d8594f58558cc2cdbb1fd14ddd5 produced 215 reports, 211 with standard dependencies, and failed its complete 223-target audit. These are later work, not part of the green snapshot. No incomplete code is represented as successfully built here.

The analytical manuscript is available for external review; neither review nor exhaustive novelty assessment has been completed.
