import LTI.PerronCompact
import LTI.PerronSeries
import LTI.PerronSeriesBound

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
open Filter
namespace LTI.PerronWeighted
open LTI.PerronCompact
open LTI.PerronSeries (iterate)
open LTI.PerronSeriesBound (traceMono positiveEntryTrace positiveMapMono geometricCoefficientSummable geometricMatrixRemainder)
variable {D : Type*} [Fintype D] [DecidableEq D]
set_option maxHeartbeats 1000000

theorem weightedIterateCap (V : Mat D →ₗ[ℂ] Mat D) (R X : Mat D)
    (hV : V R = R) (hp : ∀ Z : Mat D, Z.PosSemidef → (V Z).PosSemidef)
    (hX : X.PosSemidef) (t : ℝ) (hc : X ≤ (t : ℂ) • R) (n : ℕ) :
    (iterate V X n).PosSemidef ∧ iterate V X n ≤ (t : ℂ) • R := by
  induction n with
  | zero => exact ⟨hX,hc⟩
  | succ n ih =>
      refine ⟨hp _ ih.1, ?_⟩
      have h := positiveMapMono V hp _ _ ih.2
      simpa only [iterate, map_smul, hV] using h

theorem weightedCap (R X : Mat D) (hX : X.PosSemidef) (r : ℝ) (hr : 0 < r)
    (hR : (r : ℂ) • (1 : Mat D) ≤ R) :
    X ≤ (((Matrix.trace X).re / r : ℝ) : ℂ) • R := by
  let t := (Matrix.trace X).re
  have ht : 0 ≤ t := (Complex.nonneg_iff.mp hX.trace_nonneg).1
  have hs : 0 ≤ (((t/r : ℝ) : ℂ)) :=
    Complex.nonneg_iff.mpr ⟨by simpa using div_nonneg ht hr.le, by simp⟩
  have hh := (Matrix.le_iff.mp hR).smul hs
  rw [smul_sub, smul_smul, ← Complex.ofReal_mul, div_mul_cancel₀ _ (ne_of_gt hr)] at hh
  exact (Matrix.le_iff.mpr (psdTraceCap X hX)).trans (Matrix.le_iff.mpr hh)

theorem weightedIterateTrace (V : Mat D →ₗ[ℂ] Mat D) (R X : Mat D)
    (hV : V R = R) (hp : ∀ Z : Mat D, Z.PosSemidef → (V Z).PosSemidef)
    (hX : X.PosSemidef) (htR : Matrix.trace R = 1) (t : ℝ)
    (hc : X ≤ (t : ℂ) • R) (n : ℕ) :
    (iterate V X n).PosSemidef ∧ (Matrix.trace (iterate V X n)).re ≤ t := by
  obtain ⟨hpos,hcap⟩ := weightedIterateCap V R X hV hp hX t hc n
  refine ⟨hpos, ?_⟩
  have h := traceMono _ _ hcap
  simpa [Matrix.trace_smul, htR, smul_eq_mul] using h

theorem weightedIterateEntry (V : Mat D →ₗ[ℂ] Mat D) (R X : Mat D)
    (hV : V R = R) (hp : ∀ Z : Mat D, Z.PosSemidef → (V Z).PosSemidef)
    (hX : X.PosSemidef) (htR : Matrix.trace R = 1) (t : ℝ)
    (hc : X ≤ (t : ℂ) • R) (n : ℕ) (a b : D) :
    ‖iterate V X n a b‖ ≤ t := by
  obtain ⟨hpos,htrace⟩ := weightedIterateTrace V R X hV hp hX htR t hc n
  exact (positiveEntryTrace _ hpos a b).trans htrace

theorem weightedExpansion (U V : Mat D →ₗ[ℂ] Mat D) (R : Mat D) (q : ℂ)
    (f : Mat D → ℂ) (hU : U R = R)
    (hdec : ∀ Z, U Z = q • V Z + f Z • R) (X : Mat D) (n : ℕ) :
    iterate U X n = q^n • iterate V X n +
      (∑ j ∈ Finset.range n, q^j * f (iterate V X j)) • R := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
      change U (iterate U X n) = _
      rw [ih, map_add, map_smul, map_smul, hU, hdec (iterate V X n),
        smul_add, smul_smul, smul_smul, pow_succ, Finset.sum_range_succ, add_smul]
      change (q^n*q) • iterate V X (n+1) +
        (q^n*f (iterate V X n)) • R +
        (∑ j ∈ Finset.range n, q^j*f (iterate V X j)) • R = _
      abel

theorem weightedPositiveLimit (U V : Mat D →ₗ[ℂ] Mat D) (R X : Mat D) (q η : ℂ)
    (hq : ‖q‖ < 1) (hU : U R = R) (hV : V R = R)
    (hp : ∀ Z : Mat D, Z.PosSemidef → (V Z).PosSemidef)
    (hdec : ∀ Z, U Z = q • V Z + (η * Matrix.trace Z) • R)
    (hX : X.PosSemidef) (htR : Matrix.trace R = 1) (r : ℝ) (hr : 0 < r)
    (hR : (r : ℂ) • (1 : Mat D) ≤ R) :
    Tendsto (iterate U X) atTop
      (𝓝 ((∑' n : ℕ, q^n * (η * Matrix.trace (iterate V X n))) • R)) := by
  let t := (Matrix.trace X).re / r
  have hc : X ≤ (t : ℂ) • R := weightedCap R X hX r hr hR
  have hf (n : ℕ) : ‖η * Matrix.trace (iterate V X n)‖ ≤ ‖η‖ * t := by
    obtain ⟨hpos,htrace⟩ := weightedIterateTrace V R X hV hp hX htR t hc n
    have hn := (Complex.nonneg_iff.mp hpos.trace_nonneg).1
    have he : ‖Matrix.trace (iterate V X n)‖ = (Matrix.trace (iterate V X n)).re := by
      conv_lhs => rw [psdTraceReal _ hpos]
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
    rw [norm_mul, he]
    exact mul_le_mul_of_nonneg_left htrace (norm_nonneg η)
  have hs := geometricCoefficientSummable q hq (fun n => η * Matrix.trace (iterate V X n)) _ hf
  have hr' := geometricMatrixRemainder q hq (iterate V X) t
    (fun n a b => weightedIterateEntry V R X hV hp hX htR t hc n a b)
  have ht := hs.hasSum.tendsto_sum_nat.smul (tendsto_const_nhds (x := R))
  have h := hr'.add ht
  simpa only [zero_add, ← weightedExpansion U V R q (fun Z => η * Matrix.trace Z) hU hdec X] using h

def traceRank (R : Mat D) : Mat D →ₗ[ℂ] Mat D :=
  (Matrix.traceLinearMap D ℂ ℂ).smulRight R

theorem traceRankApply (R X : Mat D) : traceRank R X = Matrix.trace X • R := rfl

noncomputable def residualMap (U : Mat D →ₗ[ℂ] Mat D) (R : Mat D) (η : ℝ) :
    Mat D →ₗ[ℂ] Mat D :=
  (((1-η : ℝ) : ℂ)⁻¹) • (U - (η : ℂ) • traceRank R)

theorem residualMapApply (U : Mat D →ₗ[ℂ] Mat D) (R X : Mat D) (η : ℝ) :
    residualMap U R η X =
      (((1-η : ℝ) : ℂ)⁻¹) • (U X - ((η : ℂ) * Matrix.trace X) • R) := by
  simp only [residualMap, LinearMap.smul_apply, LinearMap.sub_apply,
    traceRankApply, smul_smul]

theorem residualProperties (U : Mat D →ₗ[ℂ] Mat D) (R : Mat D) (η : ℝ)
    (hη : 0 < η) (hη1 : η < 1) (hR : R.PosSemidef) (htR : Matrix.trace R = 1)
    (hU : U R = R)
    (hminor : ∀ X : Mat D, X.PosSemidef →
      (U X - ((η * (Matrix.trace X).re : ℝ) : ℂ) • (1 : Mat D)).PosSemidef) :
    residualMap U R η R = R ∧
      (∀ X : Mat D, X.PosSemidef → (residualMap U R η X).PosSemidef) ∧
      (∀ X : Mat D, U X = ((1-η : ℝ) : ℂ) • residualMap U R η X +
        ((η : ℂ) * Matrix.trace X) • R) := by
  let q : ℂ := ((1-η : ℝ) : ℂ)
  have hq : 0 < 1-η := sub_pos.mpr hη1
  have hqC : q ≠ 0 := by
    change ((1-η : ℝ) : ℂ) ≠ 0
    exact_mod_cast (ne_of_gt hq)
  have hqinv : 0 ≤ q⁻¹ := by
    have hreal : 0 ≤ (1-η : ℝ)⁻¹ := inv_nonneg.mpr hq.le
    have hC : 0 ≤ (((1-η : ℝ)⁻¹ : ℝ) : ℂ) :=
      Complex.nonneg_iff.mpr ⟨by simpa only [Complex.ofReal_re] using hreal, by simp⟩
    change 0 ≤ (((1-η : ℝ) : ℂ)⁻¹)
    simpa only [Complex.ofReal_inv] using hC
  have hcap : ((1 : Mat D)-R).PosSemidef := by
    have h := psdTraceCap R hR
    simpa [htR] using h
  have hdec (X : Mat D) : U X = q • residualMap U R η X +
      ((η : ℂ) * Matrix.trace X) • R := by
    rw [residualMapApply]
    change U X = q • (q⁻¹ • (U X - ((η : ℂ) * Matrix.trace X) • R)) +
      ((η : ℂ) * Matrix.trace X) • R
    rw [smul_smul, mul_inv_cancel₀ hqC, one_smul, sub_add_cancel]
  refine ⟨?_, ?_, hdec⟩
  · rw [residualMapApply, hU, htR, mul_one]
    have he : R - (η : ℂ) • R = q • R := by
      calc
        R - (η : ℂ) • R = (1 : ℂ) • R - (η : ℂ) • R := by rw [one_smul]
        _ = q • R := by rw [← sub_smul]; simp [q, Complex.ofReal_sub]
    rw [he]
    change q⁻¹ • (q • R) = R
    rw [smul_smul, inv_mul_cancel₀ hqC, one_smul]
  · intro X hX
    let c : ℝ := η * (Matrix.trace X).re
    have hc : 0 ≤ c := mul_nonneg hη.le (Complex.nonneg_iff.mp hX.trace_nonneg).1
    have hcC : 0 ≤ (c : ℂ) := Complex.nonneg_iff.mpr ⟨by simpa using hc, by simp⟩
    have h := (hminor X hX).add (hcap.smul hcC)
    change ((U X - (c : ℂ) • (1 : Mat D)) + (c : ℂ) • (1-R)).PosSemidef at h
    rw [smul_sub] at h
    have hs : (U X - (c : ℂ) • R).PosSemidef := by
      convert h using 1 <;> abel
    have he : (c : ℂ) = (η : ℂ) * Matrix.trace X := by
      conv_rhs => rw [psdTraceReal X hX]
      exact Complex.ofReal_mul _ _
    rw [he] at hs
    rw [residualMapApply]
    exact hs.smul hqinv

theorem normalizedWeightedLimit (U : Mat D →ₗ[ℂ] Mat D) (R X : Mat D)
    (η r : ℝ) (hη : 0 < η) (hη1 : η < 1) (hr : 0 < r)
    (hR : R.PosSemidef) (htR : Matrix.trace R = 1) (hU : U R = R)
    (hminor : ∀ Z : Mat D, Z.PosSemidef →
      (U Z - ((η * (Matrix.trace Z).re : ℝ) : ℂ) • (1 : Mat D)).PosSemidef)
    (hRlower : (r : ℂ) • (1 : Mat D) ≤ R) (hX : X.PosSemidef) :
    ∃ s : ℂ, Tendsto (iterate U X) atTop (𝓝 (s • R)) := by
  obtain ⟨hv,hpos,hdec⟩ := residualProperties U R η hη hη1 hR htR hU hminor
  have hq : ‖((1-η : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hη1.le)]
    linarith
  exact ⟨_, weightedPositiveLimit U (residualMap U R η) R X _ _ hq hU hv
    hpos hdec hX htR r hr hRlower⟩

end LTI.PerronWeighted
#print axioms LTI.PerronWeighted.weightedIterateCap
#print axioms LTI.PerronWeighted.weightedCap
#print axioms LTI.PerronWeighted.weightedIterateTrace
#print axioms LTI.PerronWeighted.weightedIterateEntry
#print axioms LTI.PerronWeighted.weightedExpansion
#print axioms LTI.PerronWeighted.weightedPositiveLimit
#print axioms LTI.PerronWeighted.traceRankApply
#print axioms LTI.PerronWeighted.residualMapApply
#print axioms LTI.PerronWeighted.residualProperties
#print axioms LTI.PerronWeighted.normalizedWeightedLimit
