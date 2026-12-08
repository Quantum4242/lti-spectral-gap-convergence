import LTI.PerronCompact
import LTI.PerronMaximum
import LTI.PerronMinorization
import LTI.InjectiveGram
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.PerronExistence
variable {D W : Type*} [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W]
abbrev Mat (D : Type*) := Matrix D D ℂ
set_option maxHeartbeats 1000000
theorem imageNonzero (T : Mat D →ₗ[ℂ] Mat D) (delta : ℝ) (hd : 0 < delta)
    (hminor : ∀ X : Mat D, X.PosSemidef →
      (T X - ((delta * (Matrix.trace X).re : ℝ) : ℂ) • (1 : Mat D)).PosSemidef)
    (R : Mat D) (hR : R.PosSemidef) (htr : Matrix.trace R = 1) : T R ≠ 0 := by
  intro hz
  have hh := hminor R hR
  rw [hz, htr] at hh
  have ht := (Complex.nonneg_iff.mp hh.trace_nonneg).1
  have hn : 0 < (Fintype.card D : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card D)
  simp [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    Complex.mul_re, Complex.sub_re] at ht
  nlinarith [mul_pos hd hn]

theorem strictlyPositiveEigenmatrix (T : Mat D →ₗ[ℂ] Mat D) (delta : ℝ)
    (hd : 0 < delta)
    (hpos : ∀ X : Mat D, X.PosSemidef → (T X).PosSemidef)
    (hminor : ∀ X : Mat D, X.PosSemidef →
      (T X - ((delta * (Matrix.trace X).re : ℝ) : ℂ) • (1 : Mat D)).PosSemidef) :
    ∃ R : Mat D, ∃ lam : ℝ, 0 < lam ∧ R.PosSemidef ∧ Matrix.trace R = 1 ∧
      T R = (lam : ℂ) • R ∧
      ((delta / lam : ℝ) : ℂ) • (1 : Mat D) ≤ R := by
  obtain ⟨X, mu, hmu, hX, htX, hs⟩ := LTI.PerronCompact.positiveSeed T delta hd hminor
  obtain ⟨R, lam, hlam, hR, htR, hsub, hmax⟩ :=
    LTI.PerronCompact.maximalSubeigenAttained T X mu hmu hX htX hs
  have he := LTI.PerronMaximum.maximalSubeigenvector T R lam delta hd hR htR hsub hmax
    hminor hpos LTI.PerronCompact.psdTracePositive LTI.PerronCompact.psdTraceReal
    LTI.PerronCompact.psdTraceCap (imageNonzero T delta hd hminor R hR htR)
  refine ⟨R, lam, hlam, hR, htR, he, ?_⟩
  apply Matrix.le_iff.mpr
  have hm := hminor R hR
  rw [he, htR] at hm
  have hm' : ((lam : ℂ) • R - (delta : ℂ) • (1 : Mat D)).PosSemidef := by
    simpa using hm
  have hi : 0 ≤ ((lam⁻¹ : ℝ) : ℂ) := Complex.nonneg_iff.mpr
    ⟨by simpa using inv_nonneg.mpr hlam.le, by simp⟩
  have hscale := hm'.smul hi
  rw [smul_sub, smul_smul, smul_smul] at hscale
  have hlam1 : ((lam⁻¹ : ℝ) : ℂ) * (lam : ℂ) = 1 := by
    have h : lam⁻¹ * lam = (1 : ℝ) := inv_mul_cancel₀ (ne_of_gt hlam)
    exact_mod_cast h
  have hdl : ((lam⁻¹ : ℝ) : ℂ) * (delta : ℂ) = ((delta / lam : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    rw [div_eq_mul_inv, mul_comm]
  rw [hlam1, one_smul, hdl] at hscale
  exact hscale

/-- An actual injective block yields a strictly positive Perron eigenmatrix. -/
theorem injectiveBlockEigenmatrix (A : W → Mat D)
    (hA : Function.Injective (LTI.PerronMinorization.block A).mulVecLin) :
    ∃ R : Mat D, ∃ lam l : ℝ, 0 < lam ∧ 0 < l ∧ R.PosSemidef ∧
      Matrix.trace R = 1 ∧ LTI.PerronMinorization.cpLinear A R = (lam : ℂ) • R ∧
      ((l / lam : ℝ) : ℂ) • (1 : Mat D) ≤ R := by
  obtain ⟨l, hl, hG⟩ := LTI.InjectiveGram.injectiveMassLower
    (LTI.PerronMinorization.block A) hA
  have hg : ∀ v, l * LTI.PerronMinorization.mass v ≤
      LTI.PerronMinorization.mass (Matrix.mulVec (LTI.PerronMinorization.block A) v) := by
    intro v
    exact hG v
  obtain ⟨R, lam, hlam, hR, ht, he, hb⟩ := strictlyPositiveEigenmatrix
    (LTI.PerronMinorization.cpLinear A) l hl
    (LTI.PerronMinorization.cpLinearPositive A)
    (LTI.PerronMinorization.cpLinearMinorization A l hl.le hg)
  exact ⟨R, lam, l, hlam, hl, hR, ht, he, hb⟩
end LTI.PerronExistence
#print axioms LTI.PerronExistence.imageNonzero
#print axioms LTI.PerronExistence.strictlyPositiveEigenmatrix
#print axioms LTI.PerronExistence.injectiveBlockEigenmatrix
