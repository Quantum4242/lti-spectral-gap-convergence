import Mathlib
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.PerronMaximum
variable {D : Type*} [Fintype D] [DecidableEq D]
abbrev Mat (D : Type*) := Matrix D D ℂ
/-- Strict positivity excludes nonzero slack at the maximum. -/
theorem maximalSubeigenvector
    (T : Mat D →ₗ[ℂ] Mat D) (R : Mat D) (lam δ : ℝ)
    (hδ : 0 < δ) (hR : R.PosSemidef) (htr : Matrix.trace R = 1)
    (hsub : (T R - (lam : ℂ) • R).PosSemidef)
    (hmax : ∀ (X : Mat D) (μ : ℝ), X.PosSemidef → Matrix.trace X = 1 →
      (T X - (μ : ℂ) • X).PosSemidef → μ ≤ lam)
    (hminor : ∀ X : Mat D, X.PosSemidef →
      (T X - ((δ * (Matrix.trace X).re : ℝ) : ℂ) • (1 : Mat D)).PosSemidef)
    (hpos : ∀ X : Mat D, X.PosSemidef → (T X).PosSemidef)
    (htracepos : ∀ X : Mat D, X.PosSemidef → X ≠ 0 → 0 < (Matrix.trace X).re)
    (htraceReal : ∀ X : Mat D, X.PosSemidef → Matrix.trace X = ((Matrix.trace X).re : ℂ))
    (hcap : ∀ X : Mat D, X.PosSemidef →
      (((Matrix.trace X).re : ℂ) • (1 : Mat D) - X).PosSemidef)
    (hTR : T R ≠ 0) : T R = (lam : ℂ) • R := by
  classical
  let S : Mat D := T R - (lam : ℂ) • R
  by_contra hne
  have hs : S ≠ 0 := sub_ne_zero.mpr hne
  have hpS : S.PosSemidef := hsub
  have htS : 0 < (Matrix.trace S).re := htracepos S hpS hs
  let X : Mat D := T R
  have hpX : X.PosSemidef := hpos R hR
  let t : ℝ := (Matrix.trace X).re
  have ht : 0 < t := htracepos X hpX hTR
  let e : ℝ := δ * (Matrix.trace S).re / t
  have he : 0 < e := div_pos (mul_pos hδ htS) ht
  have hminorS := hminor S hpS
  have hcapX := hcap X hpX
  have hescale : (e : ℂ) * (t : ℂ) = ((δ * (Matrix.trace S).re : ℝ) : ℂ) := by
    have hh : e * t = δ * (Matrix.trace S).re := div_mul_cancel₀ _ (ne_of_gt ht)
    exact_mod_cast hh
  have hen : 0 ≤ (e : ℂ) := Complex.nonneg_iff.mpr ⟨by simpa using he.le, by simp⟩
  have hscaled := hcapX.smul hen
  have hslack : (T S - (e : ℂ) • X).PosSemidef := by
    have h := hminorS.add hscaled
    change ((T S - ((δ * (Matrix.trace S).re : ℝ) : ℂ) • (1 : Mat D)) +
      (e : ℂ) • ((t : ℂ) • (1 : Mat D) - X)).PosSemidef at h
    rw [smul_sub, smul_smul, hescale] at h
    convert h using 1 <;> abel
  have hTx : T S = T X - (lam : ℂ) • X := by
    simp [S, X, map_sub, map_smul]
  have hbetter : (T X - ((lam+e : ℝ) : ℂ) • X).PosSemidef := by
    rw [hTx] at hslack
    rw [Complex.ofReal_add, add_smul]
    convert hslack using 1 <;> abel
  let Y : Mat D := ((t⁻¹ : ℝ) : ℂ) • X
  have htn : 0 ≤ ((t⁻¹ : ℝ) : ℂ) :=
    Complex.nonneg_iff.mpr ⟨by exact_mod_cast (inv_nonneg.mpr ht.le), by simp⟩
  have hpY : Y.PosSemidef := hpX.smul htn
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
  have htY : Matrix.trace Y = 1 := by
    change Matrix.trace (((t⁻¹ : ℝ) : ℂ) • X) = 1
    rw [Matrix.trace_smul, htraceReal X hpX]
    change ((t⁻¹ : ℝ) : ℂ) * (t : ℂ) = 1
    have hreal : t⁻¹ * t = (1 : ℝ) := inv_mul_cancel₀ (ne_of_gt ht)
    exact_mod_cast hreal
  have hbetterY : (T Y - ((lam+e : ℝ) : ℂ) • Y).PosSemidef := by
    have h := hbetter.smul htn
    change (T (((t⁻¹ : ℝ) : ℂ) • X) - ((lam+e : ℝ) : ℂ) •
      (((t⁻¹ : ℝ) : ℂ) • X)).PosSemidef
    rw [map_smul]
    change (((t⁻¹ : ℝ) : ℂ) •
      (T X - ((lam+e : ℝ) : ℂ) • X)).PosSemidef at h
    rw [smul_sub, smul_smul] at h
    rw [smul_smul, mul_comm ((lam+e : ℝ) : ℂ) ((t⁻¹ : ℝ) : ℂ)]
    exact h
  have hcontra := hmax Y (lam+e) hpY htY hbetterY
  linarith
end LTI.PerronMaximum
#print axioms LTI.PerronMaximum.maximalSubeigenvector
