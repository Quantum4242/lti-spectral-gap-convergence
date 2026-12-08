import LTI.PerronExistence
import LTI.PerronWeighted
import LTI.PerronExtension
import LTI.PerronUnblock
import LTI.PerronTransferBridge
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
open Filter
namespace LTI.PerronAssembly
open LTI.PerronCompact (Mat psdTraceCap psdTraceReal)
open LTI.PerronSeries (iterate)
open LTI.PerronSeriesBound (positiveMapMono traceMono)
variable {D d : Type*} [Fintype D] [DecidableEq D] [Nonempty D] [Fintype d]
set_option maxHeartbeats 1000000

theorem normalizeMinorization (T : Mat D →ₗ[ℂ] Mat D) (lam l : ℝ)
    (hlam : 0 < lam) (hl : 0 < l)
    (hm : ∀ X : Mat D, X.PosSemidef →
      (T X - ((l * (Matrix.trace X).re : ℝ) : ℂ) • (1 : Mat D)).PosSemidef) :
    ∀ X : Mat D, X.PosSemidef →
      ((((lam⁻¹ : ℝ) : ℂ) • T) X -
        (((l / lam) * (Matrix.trace X).re : ℝ) : ℂ) • (1 : Mat D)).PosSemidef := by
  intro X hX
  have hn : 0 ≤ ((lam⁻¹ : ℝ) : ℂ) := Complex.nonneg_iff.mpr
    ⟨by simpa using inv_nonneg.mpr hlam.le, by simp⟩
  have h := (hm X hX).smul hn
  rw [smul_sub, smul_smul, ← Complex.ofReal_mul] at h
  have he : lam⁻¹ * (l * (Matrix.trace X).re) = (l / lam) * (Matrix.trace X).re := by
    rw [div_eq_mul_inv]
    ring
  rw [he] at h
  simpa only [LinearMap.smul_apply] using h

theorem weakenMinorization (U : Mat D →ₗ[ℂ] Mat D) (r eta : ℝ)
    (he : eta ≤ r)
    (hm : ∀ X : Mat D, X.PosSemidef →
      (U X - ((r * (Matrix.trace X).re : ℝ) : ℂ) • (1 : Mat D)).PosSemidef) :
    ∀ X : Mat D, X.PosSemidef →
      (U X - ((eta * (Matrix.trace X).re : ℝ) : ℂ) • (1 : Mat D)).PosSemidef := by
  intro X hX
  let t := (Matrix.trace X).re
  have ht : 0 ≤ t := (Complex.nonneg_iff.mp hX.trace_nonneg).1
  have hc : 0 ≤ (((r-eta)*t : ℝ) : ℂ) := Complex.nonneg_iff.mpr
    ⟨by simpa using mul_nonneg (sub_nonneg.mpr he) ht, by simp⟩
  have h := (hm X hX).add (Matrix.PosSemidef.one.smul hc)
  change ((U X - ((r*t : ℝ) : ℂ) • (1 : Mat D)) +
    (((r-eta)*t : ℝ) : ℂ) • (1 : Mat D)).PosSemidef at h
  have heq : (((r-eta)*t : ℝ) : ℂ) = ((r*t : ℝ) : ℂ) - ((eta*t : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sub]
    congr 1
    ring
  rw [heq, sub_smul] at h
  convert h using 1 <;> abel

theorem limitCoefficientLower (U : Mat D →ₗ[ℂ] Mat D) (R : Mat D)
    (F : Mat D →ₗ[ℂ] ℂ) (eta : ℝ) (heta : 0 < eta)
    (hR : R.PosSemidef) (htR : Matrix.trace R = 1) (hfix : U R = R)
    (hp : ∀ X : Mat D, X.PosSemidef → (U X).PosSemidef)
    (hm : ∀ X : Mat D, X.PosSemidef →
      (U X - ((eta * (Matrix.trace X).re : ℝ) : ℂ) • (1 : Mat D)).PosSemidef)
    (hlim : ∀ X, Tendsto (iterate U X) atTop (𝓝 (F X • R)))
    (X : Mat D) (hX : X.PosSemidef) :
    (F X).im = 0 ∧ eta * (Matrix.trace X).re ≤ (F X).re := by
  let c : ℝ := eta * (Matrix.trace X).re
  have hc : 0 ≤ c := mul_nonneg heta.le (Complex.nonneg_iff.mp hX.trace_nonneg).1
  have hcap : ((1 : Mat D) - R).PosSemidef := by
    simpa [htR] using psdTraceCap R hR
  have hcC : 0 ≤ (c : ℂ) := Complex.nonneg_iff.mpr ⟨by simpa using hc, by simp⟩
  have hbase : (c : ℂ) • R ≤ U X := by
    apply Matrix.le_iff.mpr
    have h := (hm X hX).add (hcap.smul hcC)
    change ((U X - (c : ℂ) • (1 : Mat D)) + (c : ℂ) • (1-R)).PosSemidef at h
    rw [smul_sub] at h
    convert h using 1 <;> abel
  have hi (n : ℕ) : (c : ℂ) • R ≤ iterate U X (n+1) := by
    induction n with
    | zero => exact hbase
    | succ n ih =>
      have h := positiveMapMono U hp _ _ ih
      simpa only [iterate, map_smul, hfix] using h
  have hpos (n : ℕ) : (iterate U X n).PosSemidef := by
    induction n with
    | zero => exact hX
    | succ n ih => exact hp _ ih
  have ht : Tendsto (fun n => Matrix.trace (iterate U X n)) atTop (𝓝 (F X)) := by
    have h := (LTI.PerronCompact.traceContinuous.tendsto (F X • R)).comp (hlim X)
    simpa [Function.comp_def, Matrix.trace_smul, htR, smul_eq_mul] using h
  have hr : Tendsto (fun n => (Matrix.trace (iterate U X n)).re)
      atTop (𝓝 (F X).re) := (Complex.continuous_re.tendsto (F X)).comp ht
  have him : Tendsto (fun n => (Matrix.trace (iterate U X n)).im)
      atTop (𝓝 (F X).im) := (Complex.continuous_im.tendsto (F X)).comp ht
  have him0 : (fun n => (Matrix.trace (iterate U X n)).im) = fun _ => (0 : ℝ) := by
    funext n
    exact ((Complex.nonneg_iff.mp (hpos n).trace_nonneg).2).symm
  have hreal : (F X).im = 0 := by
    change Tendsto (fun n => (Matrix.trace (iterate U X n)).im) atTop (𝓝 (F X).im) at him
    rw [him0] at him
    exact tendsto_nhds_unique him tendsto_const_nhds
  have hb : ∀ᶠ n : ℕ in atTop, c ≤ (Matrix.trace (iterate U X n)).re := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have h := traceMono _ _ (hi j)
    simpa [Matrix.trace_smul, htR, smul_eq_mul] using h
  exact ⟨hreal, ge_of_tendsto hr hb⟩

theorem injectiveBlockLimit (A : d → Mat D)
    (hA : Function.Injective (LTI.PerronMinorization.block A).mulVecLin) :
    ∃ (lam r eta : ℝ) (R : Mat D) (F : Mat D →ₗ[ℂ] ℂ),
      0 < lam ∧ 0 < r ∧ 0 < eta ∧ R.PosSemidef ∧ Matrix.trace R = 1 ∧
      (r : ℂ) • (1 : Mat D) ≤ R ∧
      LTI.PerronMinorization.cpLinear A R = (lam : ℂ) • R ∧
      (∀ X, Tendsto (iterate (((lam⁻¹ : ℝ) : ℂ) • LTI.PerronMinorization.cpLinear A) X)
        atTop (𝓝 (F X • R))) ∧
      (∀ X : Mat D, X.PosSemidef →
        (F X).im = 0 ∧ eta * (Matrix.trace X).re ≤ (F X).re) := by
  obtain ⟨l,hl,hg⟩ := LTI.InjectiveGram.injectiveMassLower
    (LTI.PerronMinorization.block A) hA
  let T := LTI.PerronMinorization.cpLinear A
  have hm := LTI.PerronMinorization.cpLinearMinorization A l hl.le hg
  have hp := LTI.PerronMinorization.cpLinearPositive A
  obtain ⟨R,lam,hlam,hR,htR,he,hlo⟩ :=
    LTI.PerronExistence.strictlyPositiveEigenmatrix T l hl hp hm
  let r := l/lam
  let eta := min (r/2) (1/2)
  have hr : 0 < r := div_pos hl hlam
  have heta : 0 < eta := by
    change 0 < min (r/2) (1/2)
    exact lt_min (by linarith) (by norm_num)
  have heta1 : eta < 1 := by
    change min (r/2) (1/2) < 1
    exact (min_le_right _ _).trans_lt (by norm_num)
  have hetar : eta ≤ r := by
    change min (r/2) (1/2) ≤ r
    exact (min_le_left _ _).trans (by linarith)
  let U : Mat D →ₗ[ℂ] Mat D := ((lam⁻¹ : ℝ) : ℂ) • T
  have hu : U R = R := by
    change ((lam⁻¹ : ℝ) : ℂ) • T R = R
    rw [he, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hlam),
      Complex.ofReal_one, one_smul]
  have hnorm := normalizeMinorization T lam l hlam hl hm
  have hminor := weakenMinorization U r eta hetar hnorm
  have hpos : ∀ X : Mat D, X.PosSemidef → (U X).PosSemidef := by
    intro X hX
    exact (hp X hX).smul (Complex.nonneg_iff.mpr
      ⟨by simpa using inv_nonneg.mpr hlam.le, by simp⟩)
  have hplim (X : Mat D) (hX : X.PosSemidef) :=
    LTI.PerronWeighted.normalizedWeightedLimit U R X eta r heta heta1 hr
      hR htR hu hminor hlo hX
  obtain ⟨F,hF⟩ := LTI.PerronExtension.limitFunctional U R htR hplim
  exact ⟨lam,r,eta,R,F,hlam,hr,heta,hR,htR,hlo,he,hF,
    limitCoefficientLower U R F eta heta hR htR hu hpos hminor hF⟩

theorem wordCPPower (A : d → Mat D) (k : ℕ) (X : Mat D) :
    iterate (LTI.PerronMinorization.cpLinear A) X k =
      LTI.PerronMinorization.cpLinear (LTI.Transfer.wordTensor A k) X := by
  have h := LTI.PerronTransferBridge.vecIterateCP A (1 : ℂ) X k
  simp only [one_smul] at h
  have hw := LTI.PerronTransferBridge.vecCP (LTI.Transfer.wordTensor A k) X
  rw [LTI.Transfer.transferWordPower] at hw
  have he := h.trans hw.symm
  ext a b
  exact congrFun he (a,b)

theorem injectiveSiteLimit (A : d → Mat D) (k : ℕ) (hk : 0 < k)
    (hA : Function.Injective (LTI.PerronMinorization.block
      (LTI.Transfer.wordTensor A k)).mulVecLin) :
    ∃ (mu r eta : ℝ) (R : Mat D) (F : Mat D →ₗ[ℂ] ℂ),
      0 < mu ∧ 0 < r ∧ 0 < eta ∧ R.PosSemidef ∧ Matrix.trace R = 1 ∧
      (r : ℂ) • (1 : Mat D) ≤ R ∧
      LTI.PerronMinorization.cpLinear A R = (mu : ℂ) • R ∧
      (∀ X, Tendsto (iterate (((mu⁻¹ : ℝ) : ℂ) • LTI.PerronMinorization.cpLinear A) X)
        atTop (𝓝 (F X • R))) ∧
      (∀ X : Mat D, X.PosSemidef →
        (F X).im = 0 ∧ eta * (Matrix.trace X).re ≤ (F X).re) := by
  let T := LTI.PerronMinorization.cpLinear (LTI.Transfer.wordTensor A k)
  obtain ⟨lam,r,eta,R,F,hlam,hr,heta,hR,htR,hlo,he,hlim,hF⟩ :=
    injectiveBlockLimit (LTI.Transfer.wordTensor A k) hA
  let B : Mat D →ₗ[ℂ] Mat D := ((lam⁻¹ : ℝ) : ℂ) • T
  have hfix : B R = R := by
    change ((lam⁻¹ : ℝ) : ℂ) • T R = R
    rw [he, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hlam),
      Complex.ofReal_one, one_smul]
  have hb (X : Mat D) : iterate (LTI.PerronMinorization.cpLinear A) X k = (lam : ℂ) • B X := by
    rw [wordCPPower]
    change T X = (lam : ℂ) • (((lam⁻¹ : ℝ) : ℂ) • T X)
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hlam),
      Complex.ofReal_one, one_smul]
  obtain ⟨mu,hmu,_,hsite,hsiteLim⟩ := LTI.PerronUnblock.recoverNormalizedSingleSite
    (LTI.PerronMinorization.cpLinear A) B k hk lam hlam R F hR htR hfix
    (LTI.PerronMinorization.cpLinearPositive A) hb hlim
  exact ⟨mu,r,eta,R,F,hmu,hr,heta,hR,htR,hlo,hsite,hsiteLim,hF⟩
end LTI.PerronAssembly

#print axioms LTI.PerronAssembly.normalizeMinorization
#print axioms LTI.PerronAssembly.weakenMinorization
#print axioms LTI.PerronAssembly.limitCoefficientLower
#print axioms LTI.PerronAssembly.injectiveBlockLimit
#print axioms LTI.PerronAssembly.wordCPPower
#print axioms LTI.PerronAssembly.injectiveSiteLimit
