# Release scope and historical plan

**Current v0.2 scope:** [RELEASE_NOTES_v0.2.md](RELEASE_NOTES_v0.2.md). The qualitative theorem is kernel-verified (893/893 clean audit); the two classical counterexamples are analytical. The repository is public and the research release has been authorized by the owner. External peer review and priority remain unconfirmed. The original v0.1 planning text below is historical only.

---

# First public release scope — proposed v0.1

Status: planning document; repository remains private. No tag, public release, or claim that catalogue problem 058 is solved is authorized by this document.

## Scientific target

The first research release should focus on the qualitative convergence theorem, not the number of auxiliary formalized lemmas. Under the exact physical hypotheses, prove that the unrestricted LTI SDP optimum and the periodic gap converge to the local variational gap. The candidate quantitative rates are deferred.

The qualitative proof takes the buffer length to infinity at fixed input, then the original chain length to infinity at fixed endpoint size, and finally the endpoint size to infinity. It only needs a strictly positive parent-Hamiltonian gap for each fixed sufficiently large endpoint window, not a uniform lower bound in window size. Uniform parent gaps and exponential rates are required only for the proposed quantitative refinement.

## Release gates

1. Complete the Perron/whitening and uniform Gram mass interfaces, with one green exact-axiom audit.
2. Instantiate physical buffered sewing on the actual MPS chain: complementary branch, boundary annihilation, interior intertwining, fixed local excitation representation, periodic marginal limits.
3. Establish exact finite parent support intersection and fixed-window positive gap; connect the local relative-energy comparison to the compactness contradiction.
4. Close the local variational inequalities, periodic-gap upper bound, exact primal/dual LTI formulation, soundness, strong duality, and both positive- and zero-gap convergence cases. No assumed conclusion or missing bridge.
5. Prepare a self-contained analytical manuscript with exact hypotheses, sources, reproducibility instructions, a theorem-to-code map, and explicit separation of imported literature results, kernel-verified statements, and unverified statements. Review the argument and investigate priority before making a claim about problem 058.
6. Freeze one successful commit; run the entire strict audit and check the release tree, toolchain, dependencies, license and authorship information.

A research-preview release with an explicitly incomplete proof could be considered separately, but it is not a completed solution. Auxiliary Perron results alone are not the intended scientific first release.

No calendar deadline is asserted. Unresolved proof interfaces and actual kernel results govern readiness.

## Deferred

Quantitative O(log(n)^3/n) candidate bound, uniform parent gap formalization and exponential error estimates; generalizations outside the original problem. Do not expand scope before qualitative convergence is secured.
