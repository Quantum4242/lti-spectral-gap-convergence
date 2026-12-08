import Mathlib
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.PerronCompact
variable {D : Type*} [Fintype D] [DecidableEq D]
abbrev Mat (D : Type*) := Matrix D D ℂ
set_option maxHeartbeats 1000000
theorem psdTraceReal (X : Mat D) (hX : X.PosSemidef) :
    Matrix.trace X = ((Matrix.trace X).re : ℂ) := by
  have hh := (Complex.nonneg_iff.mp hX.trace_nonneg).2
  apply Complex.ext
  · simp
  · simpa using hh.symm
theorem psdTracePositive (X : Mat D) (hX : X.PosSemidef) (hn : X ≠ 0) :
    0 < (Matrix.trace X).re := by
  have hn0 := (Complex.nonneg_iff.mp hX.trace_nonneg).1
  apply lt_of_le_of_ne hn0
  intro h
  have hz : Matrix.trace X = 0 := by
    rw [psdTraceReal X hX, ← h]
    simp
  exact hn (hX.trace_eq_zero_iff.mp hz)
theorem densityEntry (X : Mat D) (hX : X.PosSemidef) (ht : Matrix.trace X = 1)
    (x y : D) : ‖X x y‖ ≤ 1 := by
  obtain ⟨A, ha⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  let B := A.conjTranspose
  have hB : X = B * B.conjTranspose := by
    simpa [B, Matrix.star_eq_conjTranspose] using ha
  have htr : (∑ i : D, ∑ j : D, ‖B i j‖ ^ 2) = 1 := by
    have hre := congrArg Complex.re ht
    rw [hB] at hre
    simpa [Matrix.trace, Matrix.mul_apply, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow] using hre
  have row (i : D) : (∑ j : D, ‖B i j‖ ^ 2) ≤ 1 := by
    rw [← htr]
    exact Finset.single_le_sum (f := fun k : D => ∑ j : D, ‖B k j‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [hB]
  calc
    ‖(B * B.conjTranspose) x y‖ ≤ ∑ j : D, ‖B x j * star (B y j)‖ := by
      rw [Matrix.mul_apply]
      exact norm_sum_le _ _
    _ = ∑ j : D, ‖B x j‖ * ‖B y j‖ := by simp
    _ ≤ ∑ j : D, (‖B x j‖ ^ 2 + ‖B y j‖ ^ 2) / 2 := by
      apply Finset.sum_le_sum
      intro j _
      nlinarith [sq_nonneg (‖B x j‖ - ‖B y j‖)]
    _ = ((∑ j : D, ‖B x j‖ ^ 2) + ∑ j : D, ‖B y j‖ ^ 2) / 2 := by
      simp only [div_eq_mul_inv, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ 1 := by linarith [row x, row y]
def densities (D : Type*) [Fintype D] : Set (Mat D) :=
  {X | X.PosSemidef ∧ Matrix.trace X = 1}
theorem traceContinuous : Continuous (fun X : Mat D => Matrix.trace X) := by
  unfold Matrix.trace
  fun_prop
theorem densitiesCompact : IsCompact (densities D) := by
  let S : Set (Mat D) := Set.pi Set.univ (fun _ : D =>
    Set.pi Set.univ (fun _ : D => Metric.closedBall (0 : ℂ) 1))
  have hc : IsCompact S := isCompact_univ_pi (fun _ =>
    isCompact_univ_pi (fun _ => isCompact_closedBall _ _))
  have hclosed : IsClosed (densities D) := by
    exact Matrix.posSemidef_is_closed.inter
      (isClosed_eq traceContinuous continuous_const)
  refine hc.of_isClosed_subset hclosed ?_
  intro X hX
  change X.PosSemidef ∧ Matrix.trace X = 1 at hX
  change X ∈ Set.pi Set.univ (fun _ : D =>
    Set.pi Set.univ (fun _ : D => Metric.closedBall (0 : ℂ) 1))
  rw [Set.mem_pi]
  intro x _
  rw [Set.mem_pi]
  intro y _
  rw [Metric.mem_closedBall, dist_zero_right]
  exact densityEntry X hX.1 hX.2 x y
theorem subeigenTraceBound (T : Mat D →ₗ[ℂ] Mat D) (X : Mat D) (μ : ℝ)
    (htr : Matrix.trace X = 1)
    (hsub : (T X - (μ : ℂ) • X).PosSemidef) :
    μ ≤ (Matrix.trace (T X)).re := by
  have h := (Complex.nonneg_iff.mp hsub.trace_nonneg).1
  rw [Matrix.trace_sub, Matrix.trace_smul, htr] at h
  simp [smul_eq_mul, Complex.sub_re] at h
  linarith
/-- Compact attainment, using a feasible positive seed. -/
theorem maximalSubeigenAttained (T : Mat D →ₗ[ℂ] Mat D)
    (X0 : Mat D) (lam0 : ℝ) (h0 : 0 < lam0)
    (hX0 : X0.PosSemidef) (htr0 : Matrix.trace X0 = 1)
    (hs0 : (T X0 - (lam0 : ℂ) • X0).PosSemidef) :
    ∃ R : Mat D, ∃ lam : ℝ, 0 < lam ∧ R.PosSemidef ∧ Matrix.trace R = 1 ∧
      (T R - (lam : ℂ) • R).PosSemidef ∧
      (∀ X : Mat D, ∀ μ : ℝ, X.PosSemidef → Matrix.trace X = 1 →
        (T X - (μ : ℂ) • X).PosSemidef → μ ≤ lam) := by
  let S := densities D
  have hcS : IsCompact S := densitiesCompact
  have hmem0 : X0 ∈ S := ⟨hX0, htr0⟩
  have hT : Continuous T := T.continuous_of_finiteDimensional
  let f : Mat D → ℝ := fun X => (Matrix.trace (T X)).re
  have hf : Continuous f := Complex.continuous_re.comp (traceContinuous.comp hT)
  obtain ⟨B, hB, hmaxB⟩ := hcS.exists_isMaxOn ⟨X0, hmem0⟩ hf.continuousOn
  let M := f B
  have hcap (X : Mat D) (hX : X ∈ S) : f X ≤ M := hmaxB hX
  let C : Set (Mat D × ℝ) := {p | p.1 ∈ S ∧ lam0 ≤ p.2 ∧
    (T p.1 - (p.2 : ℂ) • p.1).PosSemidef}
  have hC0 : (X0, lam0) ∈ C := ⟨hmem0, le_rfl, hs0⟩
  have hCclosed : IsClosed C := by
    have hg : Continuous (fun p : Mat D × ℝ => T p.1 - (p.2 : ℂ) • p.1) :=
      (hT.comp continuous_fst).sub
        ((Complex.continuous_ofReal.comp continuous_snd).smul continuous_fst)
    exact (hcS.isClosed.preimage continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (Matrix.posSemidef_is_closed.preimage hg))
  have hcC : IsCompact C := by
    refine (hcS.prod (isCompact_Icc : IsCompact (Set.Icc lam0 M))).of_isClosed_subset hCclosed ?_
    intro p hp
    change p.1 ∈ S ∧ lam0 ≤ p.2 ∧ (T p.1 - (p.2 : ℂ) • p.1).PosSemidef at hp
    have htr : Matrix.trace p.1 = 1 := hp.1.2
    exact ⟨hp.1, hp.2.1, (subeigenTraceBound T p.1 p.2 htr hp.2.2).trans (hcap p.1 hp.1)⟩
  obtain ⟨p, hp, hmax⟩ := hcC.exists_isMaxOn ⟨(X0, lam0), hC0⟩ continuous_snd.continuousOn
  change p.1 ∈ S ∧ lam0 ≤ p.2 ∧ (T p.1 - (p.2 : ℂ) • p.1).PosSemidef at hp
  refine ⟨p.1, p.2, h0.trans_le hp.2.1, hp.1.1, hp.1.2, hp.2.2, ?_⟩
  intro X μ hX ht hs
  by_cases hμ : lam0 ≤ μ
  · exact hmax (show (X,μ) ∈ C from ⟨⟨hX,ht⟩,hμ,hs⟩)
  · exact (le_of_lt (lt_of_not_ge hμ)).trans hp.2.1
end LTI.PerronCompact
#print axioms LTI.PerronCompact.psdTraceReal
#print axioms LTI.PerronCompact.psdTracePositive
#print axioms LTI.PerronCompact.densityEntry
#print axioms LTI.PerronCompact.traceContinuous
#print axioms LTI.PerronCompact.densitiesCompact
#print axioms LTI.PerronCompact.subeigenTraceBound
#print axioms LTI.PerronCompact.maximalSubeigenAttained
