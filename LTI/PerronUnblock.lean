import LTI.PerronExtension
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
open Filter
namespace LTI.PerronUnblock
open LTI.PerronCompact (Mat psdTraceReal)
open LTI.PerronSeries (iterate)
open LTI.PerronExtension (iterateAddSteps iterateComm)
variable {D : Type*} [Fintype D] [DecidableEq D]
set_option maxHeartbeats 1000000

theorem iterateEigen (S : Mat D →ₗ[ℂ] Mat D) (R : Mat D) (c : ℂ)
    (h : S R = c • R) (n : ℕ) : iterate S R n = c^n • R := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => simp only [iterate, ih, map_smul, h, smul_smul, pow_succ]

theorem iterateScaled (S : Mat D →ₗ[ℂ] Mat D) (a : ℂ) (X : Mat D) (n : ℕ) :
    iterate (a • S) X n = a^n • iterate S X n := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
      simp only [iterate, ih, LinearMap.smul_apply, map_smul, smul_smul, pow_succ]

theorem iterateCommute (S B : Mat D →ₗ[ℂ] Mat D)
    (h : ∀ X, S (B X) = B (S X)) (X : Mat D) (n : ℕ) :
    iterate B (S X) n = S (iterate B X n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterate, ih, ← h]

theorem commutingRay (S B : Mat D →ₗ[ℂ] Mat D) (R : Mat D) (F : Mat D →ₗ[ℂ] ℂ)
    (hR : B R = R) (htR : Matrix.trace R = 1)
    (hcomm : ∀ X, S (B X) = B (S X))
    (hlim : ∀ X, Tendsto (iterate B X) atTop (𝓝 (F X • R))) :
    F R = 1 ∧ S R = F (S R) • R := by
  have hfix (n : ℕ) : iterate B R n = R := by
    simpa using iterateEigen B R 1 (by simpa using hR) n
  have hfixS : iterate B (S R) = fun _ => S R := by
    funext n
    rw [iterateCommute S B hcomm, hfix]
  have hfixR : iterate B R = fun _ => R := funext hfix
  have hconstR : Tendsto (iterate B R) atTop (𝓝 R) := by
    rw [hfixR]
    exact tendsto_const_nhds
  have hconstS : Tendsto (iterate B (S R)) atTop (𝓝 (S R)) := by
    rw [hfixS]
    exact tendsto_const_nhds
  have hRlim : R = F R • R := tendsto_nhds_unique hconstR (hlim R)
  have htrace := congrArg Matrix.trace hRlim
  refine ⟨?_, ?_⟩
  · simpa [Matrix.trace_smul, htR, smul_eq_mul] using htrace.symm
  · exact tendsto_nhds_unique hconstS (hlim (S R))

theorem blockedCommutes (S B : Mat D →ₗ[ℂ] Mat D) (k : ℕ) (lam : ℂ)
    (hlam : lam ≠ 0) (hblock : ∀ X, iterate S X k = lam • B X) (X : Mat D) :
    S (B X) = B (S X) := by
  have h := iterateComm S X k
  rw [hblock (S X), hblock X, map_smul] at h
  have hh := congrArg (fun Y : Mat D => lam⁻¹ • Y) h
  change lam⁻¹ • (lam • B (S X)) = lam⁻¹ • (lam • S (B X)) at hh
  simpa only [smul_smul, inv_mul_cancel₀ hlam, one_smul] using hh.symm

theorem singleSiteEigen (S B : Mat D →ₗ[ℂ] Mat D) (R : Mat D)
    (F : Mat D →ₗ[ℂ] ℂ) (k : ℕ) (lam : ℝ) (hlam : 0 < lam) (hk : 0 < k)
    (hR : R.PosSemidef) (htR : Matrix.trace R = 1) (hfix : B R = R)
    (hpos : ∀ X, X.PosSemidef → (S X).PosSemidef)
    (hblock : ∀ X, iterate S X k = (lam : ℂ) • B X)
    (hlim : ∀ X, Tendsto (iterate B X) atTop (𝓝 (F X • R))) :
    ∃ μ : ℝ, 0 < μ ∧ μ^k = lam ∧ S R = (μ : ℂ) • R := by
  have hlamC : (lam : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hlam)
  obtain ⟨_, he⟩ := commutingRay S B R F hfix htR (blockedCommutes S B k _ hlamC hblock) hlim
  let μ : ℝ := (Matrix.trace (S R)).re
  have hcoef : Matrix.trace (S R) = F (S R) := by
    have h := congrArg Matrix.trace he
    simpa [Matrix.trace_smul, htR, smul_eq_mul] using h
  have hreal : F (S R) = (μ : ℂ) := hcoef.symm.trans (psdTraceReal _ (hpos R hR))
  have he' : S R = (μ : ℂ) • R := by simpa only [hreal] using he
  have hp := iterateEigen S R (μ : ℂ) he' k
  rw [hblock, hfix] at hp
  have hpowC : (lam : ℂ) = (μ : ℂ)^k := by
    have h := congrArg Matrix.trace hp
    simpa [Matrix.trace_smul, htR, smul_eq_mul] using h
  have hpow : μ^k = lam := by exact_mod_cast hpowC.symm
  have hμ : 0 ≤ μ := (Complex.nonneg_iff.mp (hpos R hR).trace_nonneg).1
  have hne : μ ≠ 0 := by
    intro hz
    have hh : (0 : ℝ)^k = 0 := zero_pow (ne_of_gt hk)
    rw [hz, hh] at hpow
    linarith
  exact ⟨μ, lt_of_le_of_ne hμ (Ne.symm hne), hpow, he'⟩

theorem normalizedSiteBlock (S B : Mat D →ₗ[ℂ] Mat D) (k : ℕ) (μ lam : ℝ)
    (hμ : 0 < μ) (hpow : μ^k = lam)
    (hblock : ∀ X, iterate S X k = (lam : ℂ) • B X) :
    ∀ X, iterate (((μ⁻¹ : ℝ) : ℂ) • S) X k = B X := by
  intro X
  rw [iterateScaled, hblock, smul_smul]
  have h : (μ⁻¹)^k * lam = (1 : ℝ) := by
    rw [← hpow, ← mul_pow, inv_mul_cancel₀ (ne_of_gt hμ), one_pow]
  have hc : (((μ⁻¹ : ℝ) : ℂ))^k * (lam : ℂ) = 1 := by exact_mod_cast h
  rw [hc, one_smul]

theorem iterateBlocked (U B : Mat D →ₗ[ℂ] Mat D) (k : ℕ)
    (h : ∀ X, iterate U X k = B X) (X : Mat D) (n : ℕ) :
    iterate U X (n*k) = iterate B X n := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => rw [Nat.succ_mul, iterateAddSteps, ih, h] <;> rfl

theorem residueLimit (U B : Mat D →ₗ[ℂ] Mat D) (k : ℕ)
    (hblock : ∀ X, iterate U X k = B X) (R X : Mat D) (s : ℂ)
    (hfix : U R = R) (hlim : Tendsto (iterate B X) atTop (𝓝 (s • R)))
    (b : ℕ) : Tendsto (fun n : ℕ => iterate U X (n*k+b)) atTop (𝓝 (s • R)) := by
  have hc (n : ℕ) : Continuous (fun Y : Mat D => iterate U Y n) := by
    induction n with
    | zero => exact continuous_id
    | succ n ih => exact U.continuous_of_finiteDimensional.comp ih
  have hfix' : iterate U (s • R) b = s • R := by
    have he : U (s • R) = (1 : ℂ) • (s • R) := by simp [map_smul, hfix]
    simpa using iterateEigen U (s • R) 1 he b
  have h := ((hc b).tendsto _).comp hlim
  rw [hfix'] at h
  convert h using 1
  funext n
  rw [iterateAddSteps, iterateBlocked U B k hblock]
  rfl

theorem allResiduesLimit {Y : Type*} [TopologicalSpace Y] (f : ℕ → Y) (y : Y)
    (k : ℕ) (hk : 0 < k)
    (h : ∀ b : Fin k, Tendsto (fun n : ℕ => f (n*k+b.val)) atTop (𝓝 y)) :
    Tendsto f atTop (𝓝 y) := by
  classical
  rw [Filter.tendsto_def]
  intro s hs
  have he (b : Fin k) : ∃ N : ℕ, ∀ n ≥ N, f (n*k+b.val) ∈ s :=
    eventually_atTop.mp ((h b).eventually (show ∀ᶠ z in 𝓝 y, z ∈ s from hs))
  choose N hN using he
  let M := ∑ b : Fin k, N b
  apply eventually_atTop.mpr
  refine ⟨M*k, fun n hn => ?_⟩
  let b : Fin k := ⟨n%k, Nat.mod_lt n hk⟩
  have hm : M ≤ n/k := (Nat.le_div_iff_mul_le hk).mpr hn
  have hb : N b ≤ M := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  have hh := hN b (n/k) (hb.trans hm)
  have hid : n/k*k+b.val = n := by
    change n/k*k+n%k = n
    rw [Nat.mul_comm (n/k) k]
    exact Nat.div_add_mod n k
  rwa [hid] at hh

theorem normalizedSingleSiteLimit (U B : Mat D →ₗ[ℂ] Mat D) (k : ℕ) (hk : 0 < k)
    (hblock : ∀ X, iterate U X k = B X) (R : Mat D) (F : Mat D →ₗ[ℂ] ℂ)
    (hfix : U R = R)
    (hlim : ∀ X, Tendsto (iterate B X) atTop (𝓝 (F X • R))) (X : Mat D) :
    Tendsto (iterate U X) atTop (𝓝 (F X • R)) := by
  apply allResiduesLimit _ _ k hk
  intro b
  exact residueLimit U B k hblock R X (F X) hfix (hlim X) b.val

theorem recoverNormalizedSingleSite (S B : Mat D →ₗ[ℂ] Mat D) (k : ℕ) (hk : 0 < k)
    (lam : ℝ) (hlam : 0 < lam) (R : Mat D) (F : Mat D →ₗ[ℂ] ℂ)
    (hR : R.PosSemidef) (htR : Matrix.trace R = 1) (hfix : B R = R)
    (hpos : ∀ X, X.PosSemidef → (S X).PosSemidef)
    (hblock : ∀ X, iterate S X k = (lam : ℂ) • B X)
    (hlim : ∀ X, Tendsto (iterate B X) atTop (𝓝 (F X • R))) :
    ∃ μ : ℝ, 0 < μ ∧ μ^k = lam ∧ S R = (μ : ℂ) • R ∧
      ∀ X, Tendsto (iterate (((μ⁻¹ : ℝ) : ℂ) • S) X) atTop (𝓝 (F X • R)) := by
  obtain ⟨μ,hμ,hpow,he⟩ := singleSiteEigen S B R F k lam hlam hk hR htR hfix hpos hblock hlim
  let U : Mat D →ₗ[ℂ] Mat D := ((μ⁻¹ : ℝ) : ℂ) • S
  have hc : ((μ⁻¹ : ℝ) : ℂ) * (μ : ℂ) = 1 := by
    have h : μ⁻¹ * μ = (1 : ℝ) := inv_mul_cancel₀ (ne_of_gt hμ)
    exact_mod_cast h
  have hu : U R = R := by
    change ((μ⁻¹ : ℝ) : ℂ) • S R = R
    rw [he, smul_smul, hc, one_smul]
  refine ⟨μ,hμ,hpow,he, ?_⟩
  intro X
  exact normalizedSingleSiteLimit U B k hk
    (normalizedSiteBlock S B k μ lam hμ hpow hblock) R F hu hlim X

end LTI.PerronUnblock

#print axioms LTI.PerronUnblock.iterateEigen
#print axioms LTI.PerronUnblock.iterateScaled
#print axioms LTI.PerronUnblock.iterateCommute
#print axioms LTI.PerronUnblock.commutingRay
#print axioms LTI.PerronUnblock.blockedCommutes
#print axioms LTI.PerronUnblock.singleSiteEigen
#print axioms LTI.PerronUnblock.normalizedSiteBlock
#print axioms LTI.PerronUnblock.iterateBlocked
#print axioms LTI.PerronUnblock.residueLimit
#print axioms LTI.PerronUnblock.allResiduesLimit
#print axioms LTI.PerronUnblock.normalizedSingleSiteLimit
#print axioms LTI.PerronUnblock.recoverNormalizedSingleSite
