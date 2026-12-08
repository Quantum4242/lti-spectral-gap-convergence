import LTI.ActualSDP
import LTI.PhysicalOptimumBounds

/-! The exact unrestricted hierarchy is eventually monotone at its
actual cutoff. This is a reduction of the all-volume convergence proof:
it suffices to establish the lower limit on odd physical chain lengths. -/
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.HierarchyMonotonicity
open LTI.Chain (Op bond expectation traceLast)
open LTI.ExactSDP (DualFeasible objective primalValue dualValue)
open LTI.Kraus (energy)
open LTI.FiniteCorrelation (pairValue)
open LTI.PhysicalLTIMoments (lastProductLift cutoffRange disjointPairNonneg)
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
set_option maxHeartbeats 3000000

theorem feasibleTraceLast (h : Matrix (d × d) (d × d) ℂ) (n : ℕ) (hn : 1≤n)
    (rho : Op d (n+2)) (hr : DualFeasible h (n+1) rho) :
    DualFeasible h n (traceLast rho) := by
  refine ⟨?_,LTI.RelativeSelection.traceLastLTI n rho hr.2.1,?_⟩
  · exact (LTI.Chain.positiveIffPSD _).mp
      (LTI.Chain.traceLastPositive rho ((LTI.Chain.positiveIffPSD _).mpr hr.1))
  · rw [LTI.RelativeSelection.traceLastBond h (n+1) 0 rho (by omega)]
    exact hr.2.2

theorem lastProductEnergy (h : Matrix (d × d) (d × d) ℂ) (n i j : ℕ)
    (hi : i+1<n+1) (hj : j+1<n+1) (rho : Op d (n+2)) :
    energy (traceLast rho) (bond h (n+1) i*bond h (n+1) j)=
      energy rho (bond h (n+2) i*bond h (n+2) j) := by
  change expectation (traceLast rho) _ = expectation rho _
  rw [← lastProductLift h (n+1) i j hi hj,LTI.ParentWindowGap.lastExpectation]

theorem lastPairEnergy (h : Matrix (d × d) (d × d) ℂ) (n i j : ℕ)
    (hi : i+1<n+1) (hj : j+1<n+1) (rho : Op d (n+2)) :
    pairValue (traceLast rho) (bond h (n+1) i) (bond h (n+1) j)=
      pairValue rho (bond h (n+2) i) (bond h (n+2) j) := by
  unfold pairValue
  simp only [LTI.SewingEnergyAssembly.energyAdd]
  rw [lastProductEnergy h n i j hi hj rho,lastProductEnergy h n j i hj hi rho]

/-- There is precisely one extra offset in the next level: n−1. It is
not at distance one, so positivity is guaranteed for n≥3. -/
theorem objectiveIncrement (h : Matrix (d × d) (d × d) ℂ) (n : ℕ) (hn : 3≤n)
    (rho : Op d (n+2)) :
    expectation rho (objective h (n+1)) =
      expectation (traceLast rho) (objective h n) +
      pairValue rho (bond h (n+2) 0) (bond h (n+2) (n-1)) := by
  let F : ℕ → ℝ := fun j => pairValue rho (bond h (n+2) 0) (bond h (n+2) j)
  change energy rho (objective h (n+1))=energy (traceLast rho) (objective h n)+F (n-1)
  unfold objective
  rw [LTI.SewingEnergyAssembly.energyAdd rho,
      LTI.SewingEnergyAssembly.energyAdd (traceLast rho),
      LTI.FiniteCorrelation.energySum rho,
      LTI.FiniteCorrelation.energySum (traceLast rho),
      lastProductEnergy h n 0 0 (by omega) (by omega) rho]
  have hsum : (∑ s ∈ Finset.Icc 1 (n-2), energy (traceLast rho)
        (bond h (n+1) 0*bond h (n+1) s+bond h (n+1) s*bond h (n+1) 0)) =
      ∑ s ∈ Finset.Icc 1 (n-2), F s := by
    apply Finset.sum_congr rfl
    intro s hs
    have hs' := Finset.mem_Icc.mp hs
    exact lastPairEnergy h n 0 s (by omega) (by omega) rho
  have hcut : Finset.Icc 1 (n+1-2)=insert (n-1) (Finset.Icc 1 (n-2)) := by
    ext s
    simp only [Finset.mem_Icc,Finset.mem_insert]
    omega
  have hnot : n-1 ∉ Finset.Icc 1 (n-2) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hsum]
  change _ + (∑ s ∈ Finset.Icc 1 (n+1-2), F s)=_+_+F (n-1)
  rw [hcut,Finset.sum_insert hnot]
  abel

theorem objectiveMonotone (h : Matrix (d × d) (d × d) ℂ) (hp : h.PosSemidef)
    (n : ℕ) (hn : 3≤n) (rho : Op d (n+2)) (hr : DualFeasible h (n+1) rho) :
    expectation (traceLast rho) (objective h n)≤expectation rho (objective h (n+1)) := by
  rw [objectiveIncrement h n hn rho]
  exact le_add_of_nonneg_right (disjointPairNonneg h hp (n+2) 0 (n-1) rho hr.1
    (by omega) (by omega) (by omega))

theorem exactLevelMonotone (h : Matrix (d × d) (d × d) ℂ) (hp : h.PosSemidef)
    (hh : h≠0) (hcap : h*h≤h) (n : ℕ) (hn : 3≤n) :
    primalValue h n≤primalValue h (n+1) := by
  obtain ⟨heq,hcert⟩ := LTI.ActualSDP.actualStrongDuality h hp hh hcap n hn
  have hnext := (LTI.ActualSDP.actualStrongDuality h hp hh hcap (n+1) (by omega)).1
  obtain ⟨rho,hr,_⟩ := LTI.ActualSDP.positiveDualExists h hp hh (n+1) (by omega)
  rw [hnext,heq]
  apply LTI.ExactSDP.lowerDualValue h (n+1) ⟨rho,hr⟩
  intro R hR
  exact (LTI.ExactSDP.weakDuality h n (traceLast R) (feasibleTraceLast h n (by omega) R hR)
    _ hcert).trans (objectiveMonotone h hp n hn R hR)

/-- An eventual lower bound at even hierarchy indices (odd physical
chain lengths) already gives the eventual lower bound at every index. -/
theorem lowerEvenLevelsAll (h : Matrix (d × d) (d × d) ℂ) (hp : h.PosSemidef)
    (hh : h≠0) (hcap : h*h≤h) (g : ℝ)
    (heven : ∀ ε>0, ∃ N : ℕ, ∀ m≥N, g-ε≤primalValue h (2*m)) :
    ∀ ε>0, ∃ N : ℕ, ∀ n≥N, g-ε≤primalValue h n := by
  intro ε hε
  obtain ⟨N,hN⟩ := heven ε hε
  refine ⟨2*N+4,?_⟩
  intro n hn
  have hp' : ∃ m : ℕ, n=2*m ∨ n=2*m+1 := ⟨n/2,by omega⟩
  obtain ⟨m,he|he⟩ := hp'
  · subst n
    exact hN m (by omega)
  · subst n
    exact (hN m (by omega)).trans (exactLevelMonotone h hp hh hcap (2*m) (by omega))
end LTI.HierarchyMonotonicity

#print axioms LTI.HierarchyMonotonicity.feasibleTraceLast
#print axioms LTI.HierarchyMonotonicity.lastProductEnergy
#print axioms LTI.HierarchyMonotonicity.lastPairEnergy
#print axioms LTI.HierarchyMonotonicity.objectiveIncrement
#print axioms LTI.HierarchyMonotonicity.objectiveMonotone
#print axioms LTI.HierarchyMonotonicity.exactLevelMonotone
#print axioms LTI.HierarchyMonotonicity.lowerEvenLevelsAll
