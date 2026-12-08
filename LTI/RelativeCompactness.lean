import LTI.RelativeSelection
import LTI.PerronCompact

/-! Relative comparison from the first-moment sewing and exact compression
identities. The physical sewing premises must be discharged separately. -/
open Filter
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open LTI.Chain LTI.RelativeSelection
namespace LTI.RelativeCompactness
variable {d : Type*} [Fintype d] [DecidableEq d]
set_option maxHeartbeats 1000000

theorem lengthTimesBadEnergy (N : ℕ) (e : ℝ) (he : 0 ≤ e)
    (hb : e < (((2 : ℝ)*(N : ℝ)+1)^2)⁻¹) :
    ((2 : ℝ)*(N : ℝ)+1)*e ≤ 1 := by
  let s : ℝ := 2*(N : ℝ)+1
  have hs : 1 ≤ s := by
    have hn : 0 ≤ (N : ℝ) := by positivity
    dsimp [s]
    linarith
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  change e < (s^2)⁻¹ at hb
  rw [← one_div] at hb
  have h := (lt_div_iff₀ (sq_pos_of_pos hs0)).mp hb
  change s*e ≤ 1
  calc
    s*e ≤ s^2*e := mul_le_mul_of_nonneg_right
      (by nlinarith only [hs, mul_nonneg (sub_nonneg.mpr hs) hs0.le]) he
    _ ≤ 1 := by nlinarith only [h]

theorem badEnergyTendsto (M : ℕ → ℕ) (e : ℕ → ℝ) (hM : ∀ N, N ≤ M N)
    (he : ∀ N, 0 ≤ e N) (hb : ∀ N, e N < (((2 : ℝ)*(M N : ℝ)+1)^2)⁻¹) :
    Tendsto e atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro eps heps
  obtain ⟨N0,hN0⟩ := exists_nat_gt (eps⁻¹)
  refine ⟨N0, ?_⟩
  intro N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (he N)]
  let s : ℝ := 2*(M N : ℝ)+1
  have hn : (N0 : ℝ) ≤ (M N : ℝ) := by exact_mod_cast (hN.trans (hM N))
  have hm : 0 ≤ (M N : ℝ) := by positivity
  have hs : 1 ≤ s := by dsimp [s]; linarith
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hh : eps⁻¹ < s := by dsimp [s]; linarith
  have hh' : 1 < s * eps := by
    have h := mul_lt_mul_of_pos_right hh heps
    rw [inv_mul_cancel₀ (ne_of_gt heps)] at h
    exact h
  have hsq : s ≤ s^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hs) hs0.le]
  have hh'' : 1 < eps * s^2 := by
    calc
      1 < s*eps := hh'
      _ ≤ s^2*eps := mul_le_mul_of_nonneg_right hsq heps.le
      _ = _ := mul_comm _ _
  have h := hb N
  change e N < (s^2)⁻¹ at h
  have hsmall : (s^2)⁻¹ < eps := by
    rw [← one_div]
    exact (div_lt_iff₀ (sq_pos_of_pos hs0)).mpr hh''
  exact h.trans hsmall

theorem relativeComparisonFromSewing
    (h : Matrix (d × d) (d × d) ℂ) (ground : CenteredFamily d)
    (hunique : ∀ F : CenteredFamily d, InfiniteFF h F → F = ground)
    (k m : ℕ) (q : Op d (2*k+1)) (hq0 : expectation (ground k) q = 0)
    (P : (L : ℕ) → Op d (2*L+1))
    (hP : ∀ L, (P L).IsHermitian) (hPid : ∀ L, P L * P L = P L)
    (hbPSD : (bond h 3 0).PosSemidef)
    (hannih : ∀ L i j : ℕ, i ≤ L → j+1 < 2*i+1 →
      P L * centeredLift i (bond h (2*i+1) j) L = 0 ∧
        centeredLift i (bond h (2*i+1) j) L * P L = 0)
    (hparent : ∀ L : ℕ, k ≤ L → P L * centeredLift k q L = 0 ∧
      centeredLift k q L * P L = 0)
    (hparentCap : ∀ L : ℕ, k ≤ L → (1-centeredLift k q L).PosSemidef)
    (a b B : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hB : 0 ≤ B)
    (hsew : ∀ L : ℕ, k ≤ L → 1 ≤ L →
      ∀ rho : Op d (2*(L+m)+1), admissible (L+m) rho →
      localValue (L+m) k rho q = 1 →
      a * expectation (centeredRestriction (L+m) rho L) (1-P L) ≤
        b * ((2 : ℝ)*((L+m : ℕ) : ℝ)+1) * localValue (L+m) 1 rho (bond h 3 0) + B) :
    ∃ N0 : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, N0 ≤ N →
      ∀ rho : Op d (2*N+1), admissible N rho →
        localValue N k rho q ≤ C * localValue N 1 rho (bond h 3 0) := by
  classical
  by_contra hno
  let L : ℕ → ℕ := fun N => N+k+1
  let M : ℕ → ℕ := fun N => L N + m
  have hL (N : ℕ) : N ≤ L N := by dsimp [L]; omega
  have hkL (N : ℕ) : k ≤ L N := by dsimp [L]; omega
  have h1L (N : ℕ) : 1 ≤ L N := by dsimp [L]; omega
  have hLM (N : ℕ) : L N ≤ M N := by dsimp [M]; omega
  have hnn (N : ℕ) (hN : 1 ≤ N) (rho : Op d (2*N+1)) (hr : admissible N rho) :
      0 ≤ localValue N 1 rho (bond h 3 0) := by
    unfold localValue
    exact expectationPSDNonneg _ _ ((positiveIffPSD _).mp
      (centeredRestrictionState N 1 rho hr.1 hN).1) hbPSD
  have hbad (N : ℕ) := selectNormalizedBad k 1 q (bond h 3 0) hno hnn
      (M N) ((hkL N).trans (hLM N)) ((h1L N).trans (hLM N))
  choose rho hr hq he heBad using hbad
  let e : ℕ → ℝ := fun N => localValue (M N) 1 (rho N) (bond h 3 0)
  have he0 (N : ℕ) : 0 ≤ e N := he N
  have he1 (N : ℕ) : e N < (((2 : ℝ)*(M N : ℝ)+1)^2)⁻¹ := heBad N
  have heLim : Tendsto e atTop (𝓝 0) :=
    badEnergyTendsto M e (fun N => (hL N).trans (hLM N)) he0 he1
  let r : (N : ℕ) → Op d (2*L N+1) :=
    fun N => centeredRestriction (M N) (rho N) (L N)
  have hrp (N : ℕ) : Positive (r N) :=
    (centeredRestrictionState (M N) (L N) (rho N) (hr N).1 (hLM N)).1
  let z : (N : ℕ) → Op d (2*L N+1) :=
    fun N => (1-P (L N)) * r N * (1-P (L N))
  have hz (N : ℕ) : Positive (z N) := compressedPositive (r N) (P (L N)) (hrp N) (hP (L N))
  have hqR (N : ℕ) : expectation (r N) (centeredLift k q (L N)) = 1 := by
    rw [← centeredRestrictionExpectation (L N) k (r N) q (hkL N)]
    change expectation (centeredRestriction (L N) (centeredRestriction (M N) (rho N) (L N)) k) q = 1
    rw [centeredRestrictionCompose (M N) (L N) k (rho N) (hkL N) (hLM N)]
    exact hq N
  let t : ℕ → ℝ := fun N => (Matrix.trace (z N)).re
  have htLower (N : ℕ) : 1 ≤ t N :=
    compressedMassLower (r N) (P (L N)) (centeredLift k q (L N)) (hrp N)
      (hP (L N)) (hparent (L N) (hkL N)).1 (hparent (L N) (hkL N)).2
      (hparentCap (L N) (hkL N)) (hqR N)
  have htUpper (N : ℕ) : t N ≤ (b+B)/a := by
    have hh := hsew (L N) (hkL N) (h1L N) (rho N) (hr N) (hq N)
    have hm : t N = expectation (r N) (1-P (L N)) :=
      compressedMass (r N) (P (L N)) (hPid (L N))
    have hs : a*t N ≤ b*((2 : ℝ)*(M N : ℝ)+1)*e N+B := by
      rw [hm]
      exact hh
    have hsmall := lengthTimesBadEnergy (M N) (e N) (he0 N) (he1 N)
    have hprod := mul_le_mul_of_nonneg_left hsmall hb
    apply (le_div_iff₀ ha).mpr
    nlinarith only [hs,hprod]
  let tau : (N : ℕ) → Op d (2*N+1) :=
    fun N => centeredRestriction (L N) (z N) N
  have hstate (N : ℕ) := centeredRestrictionState (L N) N (z N) (hz N) (hL N)
  have htr (N : ℕ) : Matrix.trace (tau N) = (t N : ℂ) := by
    change Matrix.trace (centeredRestriction (L N) (z N) N) = _
    rw [(hstate N).2]
    exact LTI.PerronCompact.psdTraceReal (z N) ((positiveIffPSD _).mp (hz N))
  have henergy (i j : ℕ) (hj : j+1 < 2*i+1) :
      Tendsto (fun N => expectation (centeredRestriction N (tau N) i)
        (bond h (2*i+1) j)) atTop (𝓝 0) := by
    apply heLim.congr'
    filter_upwards [eventually_ge_atTop i] with N hi
    have hiL : i ≤ L N := hi.trans (hL N)
    change e N = expectation (centeredRestriction N (centeredRestriction (L N) (z N) N) i) _
    rw [centeredRestrictionCompose (L N) N i (z N) hi (hL N),
        centeredRestrictionExpectation (L N) i (z N) _ hiL]
    change e N = expectation ((1-P (L N))*r N*(1-P (L N))) _
    rw [compressedExpectation _ _ _ (hannih (L N) i j hiL hj).1 (hannih (L N) i j hiL hj).2,
        ← centeredRestrictionExpectation (L N) i (r N) _ hiL]
    change e N = expectation (centeredRestriction (L N) (centeredRestriction (M N) (rho N) (L N)) i) _
    rw [centeredRestrictionCompose (M N) (L N) i (rho N) hiL (hLM N)]
    exact (localBondShift h (M N) (rho N) (hr N) i j (hiL.trans (hLM N)) hj).symm
  have hqEvent : ∀ᶠ N in atTop, expectation (centeredRestriction N (tau N) k) q = 1 := by
    filter_upwards [eventually_ge_atTop k] with N hk
    change expectation (centeredRestriction N (centeredRestriction (L N) (z N) N) k) q = 1
    rw [centeredRestrictionCompose (L N) N k (z N) hk (hL N),
        centeredRestrictionExpectation (L N) k (z N) q (hkL N)]
    change expectation ((1-P (L N))*r N*(1-P (L N))) _ = 1
    rw [compressedExpectation _ _ _ (hparent (L N) (hkL N)).1 (hparent (L N) (hkL N)).2]
    exact hqR N
  let bound : ℝ := (b+B)/a+1
  have hbound : 0 < bound := by dsimp [bound]; positivity
  exact noFiniteAnomalousSequence h ground hunique k q hq0 tau t bound hbound
    (fun N => (hstate N).1) htr (fun N => ⟨htLower N, (htUpper N).trans (by dsimp [bound]; linarith)⟩)
    henergy hqEvent
end LTI.RelativeCompactness

#print axioms LTI.RelativeCompactness.lengthTimesBadEnergy
#print axioms LTI.RelativeCompactness.badEnergyTendsto
#print axioms LTI.RelativeCompactness.relativeComparisonFromSewing
