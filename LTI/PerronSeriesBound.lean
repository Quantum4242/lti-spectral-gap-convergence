import LTI.PerronCompact
import LTI.PerronSeries

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
open Filter
namespace LTI.PerronSeriesBound
open LTI.PerronCompact
open LTI.PerronSeries (iterate iterateLimit)

variable {D : Type*} [Fintype D] [DecidableEq D]
set_option maxHeartbeats 1000000

theorem traceMono (X Y : Mat D) (h : X ≤ Y) :
    (Matrix.trace X).re ≤ (Matrix.trace Y).re := by
  have hp : (Y-X).PosSemidef := Matrix.le_iff.mp h
  have hh := (Complex.nonneg_iff.mp hp.trace_nonneg).1
  rw [Matrix.trace_sub, Complex.sub_re] at hh
  exact sub_nonneg.mp hh

theorem positiveEntryTrace (X : Mat D) (hp : X.PosSemidef) (a b : D) :
    ‖X a b‖ ≤ (Matrix.trace X).re := by
  by_cases hz : X = 0
  · simp [hz]
  let t : ℝ := (Matrix.trace X).re
  have ht : 0 < t := psdTracePositive X hp hz
  let Y : Mat D := ((t⁻¹ : ℝ) : ℂ) • X
  have hY : Y.PosSemidef := hp.smul (Complex.nonneg_iff.mpr
    ⟨by simpa using inv_nonneg.mpr ht.le, by simp⟩)
  have htr : Matrix.trace Y = 1 := by
    change Matrix.trace (((t⁻¹ : ℝ) : ℂ) • X) = 1
    rw [Matrix.trace_smul, psdTraceReal X hp]
    change ((t⁻¹ : ℝ) : ℂ) * (t : ℂ) = 1
    have hreal : t⁻¹ * t = (1 : ℝ) := inv_mul_cancel₀ (ne_of_gt ht)
    exact_mod_cast hreal
  have h := densityEntry Y hY htr a b
  have hYX : X = (t : ℂ) • Y := by
    dsimp only [Y]
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt ht),
      Complex.ofReal_one, one_smul]
  calc
    ‖X a b‖ = t * ‖Y a b‖ := by
      conv_lhs => rw [hYX]
      simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg ht.le]
    _ ≤ t * 1 := mul_le_mul_of_nonneg_left h ht.le
    _ = _ := mul_one t

theorem positiveMapMono (V : Mat D →ₗ[ℂ] Mat D)
    (hp : ∀ X : Mat D, X.PosSemidef → (V X).PosSemidef)
    (X Y : Mat D) (h : X ≤ Y) : V X ≤ V Y := by
  apply Matrix.le_iff.mpr
  simpa only [map_sub] using hp (Y-X) (Matrix.le_iff.mp h)

theorem iteratePositiveCap (V : Mat D →ₗ[ℂ] Mat D) (hV : V 1 = 1)
    (hp : ∀ X : Mat D, X.PosSemidef → (V X).PosSemidef)
    (X : Mat D) (hX : X.PosSemidef) (t : ℝ)
    (hcap : X ≤ (t : ℂ) • (1 : Mat D)) (n : ℕ) :
    (iterate V X n).PosSemidef ∧
    iterate V X n ≤ (t : ℂ) • (1 : Mat D) := by
  induction n with
  | zero => exact ⟨hX,hcap⟩
  | succ n ih =>
      constructor
      · exact hp _ ih.1
      · have h := positiveMapMono V hp _ _ ih.2
        simpa only [iterate, map_smul, hV] using h

theorem iterateEntryBound (V : Mat D →ₗ[ℂ] Mat D) (hV : V 1 = 1)
    (hp : ∀ X : Mat D, X.PosSemidef → (V X).PosSemidef)
    (X : Mat D) (hX : X.PosSemidef) (n : ℕ) (a b : D) :
    ‖iterate V X n a b‖ ≤ (Matrix.trace X).re * Fintype.card D := by
  have hc : X ≤ ((Matrix.trace X).re : ℂ) • (1 : Mat D) :=
    Matrix.le_iff.mpr (psdTraceCap X hX)
  obtain ⟨hpos,hcap⟩ := iteratePositiveCap V hV hp X hX _ hc n
  have he := traceMono _ _ hcap
  have ht : (Matrix.trace (((Matrix.trace X).re : ℂ) • (1 : Mat D))).re =
      (Matrix.trace X).re * Fintype.card D := by
    simp [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Complex.mul_re]
  exact (positiveEntryTrace _ hpos a b).trans (he.trans_eq ht)

theorem geometricCoefficientSummable (q : ℂ) (hq : ‖q‖ < 1)
    (f : ℕ → ℂ) (M : ℝ) (hf : ∀ n, ‖f n‖ ≤ M) :
    Summable (fun n => q^n * f n) := by
  have hs : Summable (fun n : ℕ => M * ‖q‖^n) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left M
  apply hs.of_norm_bounded
  intro n
  rw [norm_mul, norm_pow, mul_comm M (‖q‖ ^ n)]
  exact mul_le_mul_of_nonneg_left (hf n) (pow_nonneg (norm_nonneg q) _)

theorem geometricMatrixRemainder (q : ℂ) (hq : ‖q‖ < 1)
    (F : ℕ → Mat D) (M : ℝ) (hF : ∀ n a b, ‖F n a b‖ ≤ M) :
    Tendsto (fun n : ℕ => q^n • F n) atTop (𝓝 (0 : Mat D)) := by
  change Tendsto (fun n : ℕ => fun a b : D => q^n * F n a b)
    atTop (𝓝 (fun _ _ : D => (0 : ℂ)))
  apply tendsto_pi_nhds.mpr
  intro a
  apply tendsto_pi_nhds.mpr
  intro b
  have hpow : Tendsto (fun n : ℕ => ‖q‖^n * M) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (x := ‖q‖) (by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg q)] using hq)).mul
      (tendsto_const_nhds (x := M))
    simpa only [zero_mul] using h
  rw [Metric.tendsto_atTop] at hpow ⊢
  intro ε hε
  obtain ⟨N,hN⟩ := hpow ε hε
  refine ⟨N, fun n hn => ?_⟩
  have hh := hN n hn
  rw [dist_zero_right, Real.norm_eq_abs] at hh
  change dist ((q^n) * F n a b) 0 < ε
  rw [dist_zero_right, norm_mul, norm_pow]
  calc
    ‖q‖^n * ‖F n a b‖ ≤ ‖q‖^n * M :=
      mul_le_mul_of_nonneg_left (hF n a b) (pow_nonneg (norm_nonneg q) _)
    _ ≤ |‖q‖^n * M| := le_abs_self _
    _ < ε := hh

theorem positiveIterateLimit (U V : Mat D →ₗ[ℂ] Mat D) (q : ℂ)
    (hq : ‖q‖ < 1) (f : Mat D → ℂ) (hU : U 1 = 1) (hV : V 1 = 1)
    (hp : ∀ X : Mat D, X.PosSemidef → (V X).PosSemidef)
    (hdec : ∀ Z, U Z = q • V Z + f Z • (1 : Mat D))
    (X : Mat D) (hX : X.PosSemidef) (M : ℝ)
    (hf : ∀ n, ‖f (iterate V X n)‖ ≤ M) :
    Tendsto (iterate U X) atTop
      (𝓝 ((∑' n : ℕ, q^n * f (iterate V X n)) • (1 : Mat D))) := by
  have hs := geometricCoefficientSummable q hq (fun n => f (iterate V X n)) M hf
  have hr := geometricMatrixRemainder q hq (iterate V X)
    ((Matrix.trace X).re * Fintype.card D) (fun n a b => iterateEntryBound V hV hp X hX n a b)
  exact iterateLimit U V q f hU hdec X _ hs.hasSum hr

theorem traceCoefficientBound (V : Mat D →ₗ[ℂ] Mat D) (hV : V 1 = 1)
    (hp : ∀ X : Mat D, X.PosSemidef → (V X).PosSemidef)
    (X : Mat D) (hX : X.PosSemidef) (η : ℂ) (n : ℕ) :
    ‖η * Matrix.trace (iterate V X n)‖ ≤
      ‖η‖ * ((Matrix.trace X).re * Fintype.card D) := by
  have hc : X ≤ ((Matrix.trace X).re : ℂ) • (1 : Mat D) :=
    Matrix.le_iff.mpr (psdTraceCap X hX)
  obtain ⟨hpos,hcap⟩ := iteratePositiveCap V hV hp X hX _ hc n
  have htr := traceMono _ _ hcap
  have ht : (Matrix.trace (((Matrix.trace X).re : ℂ) • (1 : Mat D))).re =
      (Matrix.trace X).re * Fintype.card D := by
    simp [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Complex.mul_re]
  have hreal := psdTraceReal _ hpos
  have hn := (Complex.nonneg_iff.mp hpos.trace_nonneg).1
  have habs : ‖Matrix.trace (iterate V X n)‖ = (Matrix.trace (iterate V X n)).re := by
    conv_lhs => rw [hreal]
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
  rw [norm_mul, habs]
  exact mul_le_mul_of_nonneg_left (htr.trans_eq ht) (norm_nonneg η)

theorem positiveDepolarizedLimit (U V : Mat D →ₗ[ℂ] Mat D) (q η : ℂ)
    (hq : ‖q‖ < 1) (hU : U 1 = 1) (hV : V 1 = 1)
    (hp : ∀ X : Mat D, X.PosSemidef → (V X).PosSemidef)
    (hdec : ∀ Z, U Z = q • V Z + (η * Matrix.trace Z) • (1 : Mat D))
    (X : Mat D) (hX : X.PosSemidef) :
    Tendsto (iterate U X) atTop
      (𝓝 ((∑' n : ℕ, q^n * (η * Matrix.trace (iterate V X n))) • (1 : Mat D))) := by
  exact positiveIterateLimit U V q hq (fun Z => η * Matrix.trace Z) hU hV hp hdec X hX _
    (traceCoefficientBound V hV hp X hX η)

end LTI.PerronSeriesBound
#print axioms LTI.PerronSeriesBound.traceMono
#print axioms LTI.PerronSeriesBound.positiveEntryTrace
#print axioms LTI.PerronSeriesBound.positiveMapMono
#print axioms LTI.PerronSeriesBound.iteratePositiveCap
#print axioms LTI.PerronSeriesBound.iterateEntryBound
#print axioms LTI.PerronSeriesBound.geometricCoefficientSummable
#print axioms LTI.PerronSeriesBound.geometricMatrixRemainder
#print axioms LTI.PerronSeriesBound.positiveIterateLimit
#print axioms LTI.PerronSeriesBound.traceCoefficientBound
#print axioms LTI.PerronSeriesBound.positiveDepolarizedLimit
