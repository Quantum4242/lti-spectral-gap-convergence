import LTI.PhysicalRayleighBridge

/-! Uniform periodic Rayleigh upper bound for centered local tests. -/
open Filter
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.PhysicalRayleighUpper
open LTI.Chain (Op CenteredFamily InfiniteFF expectation)
open LTI.PhysicalPeriodicBond (Mat Config localEmbed periodicBond)
open LTI.PeriodicRingIndex (window)
open LTI.MPS (squaredMass)
open LTI.PeriodicRayleigh (sesq massPair massScale sesqScaleLeft sesqScaleRight)
open LTI.PhysicalRayleighBridge (collarA collarH)
variable {d : Type*} [Fintype d] [DecidableEq d]
set_option maxHeartbeats 4000000

theorem localScale {S T : Type*} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    (e : S ↪ T) (c : ℂ) (A : Mat (Config S d)) :
    localEmbed e (c • A)=c • localEmbed e A := by
  classical
  ext x y
  rw [LTI.PhysicalPeriodicBond.localEntry,Matrix.smul_apply,LTI.PhysicalPeriodicBond.localEntry]
  by_cases h : ∀ i : T, i ∉ Set.range e → x i=y i
  · simp only [if_pos h,Matrix.smul_apply]
  · simp only [if_neg h,smul_zero]

theorem complexCenteredUniform (h : Mat (d × d)) (hp : h.PosSemidef)
    (ω : CenteredFamily d) (hu : ∀ F : CenteredFamily d, InfiniteFF h F → F=ω)
    (m : ℕ) (A : Op d (2*m+1)) (hA : Matrix.trace (ω m*A)=0)
    (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℕ, m≤K ∧ ∀ (N : ℕ) [NeZero N], 2*K+1≤N → (hl : 2*m+1≤N) →
      ∀ (ht : (1 : ZMod N)≠0) (i : ZMod N) (v : Config (ZMod N) d → ℂ),
        squaredMass v=1 →
        (LTI.PeriodicCertificate.total (periodicBond h 1 ht)).mulVec v=0 →
        ‖sesq (localEmbed (window N (2*m+1) hl i) A) v v‖ < ε := by
  obtain ⟨K1,hm1,h1⟩ := LTI.PeriodicGroundRestriction.uniformRingGroundReal h hp ω hu m A (ε/2) (by positivity)
  obtain ⟨K2,hm2,h2⟩ := LTI.PeriodicGroundRestriction.uniformRingGroundReal h hp ω hu m
    ((-Complex.I) • A) (ε/2) (by positivity)
  let K := max K1 K2
  refine ⟨K,hm1.trans (le_max_left _ _),?_⟩
  intro N _ hN hl ht i v hv hz
  have hr := h1 N (by dsimp [K] at hN; omega) hl ht i v hv hz
  have hi := h2 N (by dsimp [K] at hN; omega) hl ht i v hv hz
  have hr0 : expectation (ω m) A=0 := by rw [LTI.Chain.expectationTrace,hA,Complex.zero_re]
  have hi0 : expectation (ω m) ((-Complex.I) • A)=0 := by
    rw [LTI.Chain.expectationTrace,Matrix.mul_smul,Matrix.trace_smul,hA,smul_zero,Complex.zero_re]
  rw [hr0,sub_zero] at hr
  rw [hi0,sub_zero,localScale,LTI.PhysicalRayleighBridge.scaleObservable] at hi
  have him (z : ℂ) : ((-Complex.I)*z).re=z.im := by simp [Complex.mul_re]
  rw [him] at hi
  exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by linarith)

theorem centeredDiagonalAll (h : Mat (d × d)) (hp : h.PosSemidef)
    (ω : CenteredFamily d) (hu : ∀ F : CenteredFamily d, InfiniteFF h F → F=ω)
    (m : ℕ) (A : Op d (2*m+1)) (hA : Matrix.trace (ω m*A)=0)
    (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℕ, m≤K ∧ ∀ (N : ℕ) [NeZero N], 2*K+1≤N → (hl : 2*m+1≤N) →
      ∀ (ht : (1 : ZMod N)≠0) (i : ZMod N) (v : Config (ZMod N) d → ℂ),
        (LTI.PeriodicCertificate.total (periodicBond h 1 ht)).mulVec v=0 →
        ‖sesq (localEmbed (window N (2*m+1) hl i) A) v v‖ ≤ ε*squaredMass v := by
  obtain ⟨K,hm,hK⟩ := complexCenteredUniform h hp ω hu m A hA ε he
  refine ⟨K,hm,?_⟩
  intro N _ hN hl ht i v hz
  by_cases hv : v=0
  · subst v
    simp [sesq,squaredMass]
  obtain ⟨u,s,hs,hv',hu1,huz⟩ := LTI.PhysicalRayleighBridge.normalizeGround _ v hv hz
  have hc := (hK N hN hl ht i u hu1 huz).le
  rw [hv',sesqScaleLeft,sesqScaleRight,massScale,hu1,mul_one]
  simp only [norm_mul,norm_star,← mul_assoc]
  have hh : 0 ≤ ‖(s:ℂ)‖*‖(s:ℂ)‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc
    _ ≤ (‖(s:ℂ)‖*‖(s:ℂ)‖)*ε := mul_le_mul_of_nonneg_left hc hh
    _ = _ := by ring

theorem uniformExcitationMoments (h : Mat (d × d)) (hp : h.PosSemidef)
    (ω : CenteredFamily d) (hu : ∀ F : CenteredFamily d, InfiniteFF h F → F=ω)
    (m : ℕ) (A : Op d (2*m+1)) (δ : ℝ) (hd : 0<δ) :
    ∃ K : ℕ, m+1≤K ∧ ∀ (N : ℕ) [NeZero N], 2*K+1≤N → (hl : 2*m+3≤N) →
      ∀ (ht : (1 : ZMod N)≠0) (v : Config (ZMod N) d → ℂ),
        squaredMass v=1 →
        (LTI.PeriodicCertificate.total (periodicBond h 1 ht)).mulVec v=0 →
        let B := localEmbed (window N (2*m+1) (by omega) 1) A
        let w := B.mulVec v
        |squaredMass w-expectation (ω m) (A.conjTranspose*A)| < δ ∧
        |(sesq (LTI.PeriodicCertificate.total (periodicBond h 1 ht)) w w).re-
          expectation (ω (m+1)) ((collarA (2*m+1) A).conjTranspose*collarH h (2*m+1)*collarA (2*m+1) A)| < δ := by
  obtain ⟨K1,hm1,h1⟩ := LTI.PeriodicGroundRestriction.uniformRingGroundReal h hp ω hu m
    (A.conjTranspose*A) δ hd
  obtain ⟨K2,hm2,h2⟩ := LTI.PeriodicGroundRestriction.uniformRingGroundReal h hp ω hu (m+1)
    ((collarA (2*m+1) A).conjTranspose*collarH h (2*m+1)*collarA (2*m+1) A) δ hd
  let K := max K1 K2
  refine ⟨K,hm2.trans (le_max_right _ _),?_⟩
  intro N _ hN hl ht v hv hz
  dsimp only
  constructor
  · rw [LTI.PhysicalRayleighBridge.actualExcitationMass]
    exact h1 N (by dsimp [K] at hN; omega) (by omega) ht 1 v hv hz
  · rw [LTI.PhysicalRayleighBridge.actualExcitationEnergy N h hp ht (2*m+1) (by omega) A v hz]
    exact h2 N (by dsimp [K] at hN; omega) (by omega) ht 0 v hv hz

theorem finiteRayleighUpper (h : Mat (d × d)) (hp : h.PosSemidef)
    (ω : CenteredFamily d) (hu : ∀ F : CenteredFamily d, InfiniteFF h F → F=ω)
    (m : ℕ) (A : Op d (2*m+1)) (hA : Matrix.trace (ω m*A)=0)
    (V E : ℝ) (hV : V=expectation (ω m) (A.conjTranspose*A))
    (hE : E=expectation (ω (m+1)) ((collarA (2*m+1) A).conjTranspose*collarH h (2*m+1)*collarA (2*m+1) A))
    (hv : 0<V) (he : 0≤E) (ε : ℝ) (hε : 0<ε) :
    ∃ K : ℕ, m+1≤K ∧ ∀ (N : ℕ) [NeZero N], 2*K+1≤N → (hl : 2*m+3≤N) →
      ∀ (ht : (1 : ZMod N)≠0) (P : Mat (Config (ZMod N) d)) (ψ : Config (ZMod N) d → ℂ) (Δ : ℝ),
        P.IsHermitian → P*P=P → P.mulVec ψ=ψ → squaredMass ψ=1 →
        (∀ w, P.mulVec w=w → (LTI.PeriodicCertificate.total (periodicBond h 1 ht)).mulVec w=0) →
        0≤Δ → (Δ:ℂ) • (1-P) ≤ LTI.PeriodicCertificate.total (periodicBond h 1 ht) →
        Δ≤E/V+ε := by
  let b := E/V+ε
  have hb : 0<b := add_pos_of_nonneg_of_pos (div_nonneg he hv.le) hε
  let δ := min (1/4 : ℝ) (min (V/6) (ε*V/(2*(1+3*b))))
  have hd : 0<δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hd1 : δ≤1/4 := min_le_left _ _
  have hd2 : δ≤V/6 := (min_le_right _ _).trans (min_le_left _ _)
  have hd3 : δ≤ε*V/(2*(1+3*b)) := (min_le_right _ _).trans (min_le_right _ _)
  have hsmall : δ*(2*(1+3*b))≤ε*V := (le_div_iff₀ (by positivity)).mp hd3
  obtain ⟨K1,hm1,h1⟩ := centeredDiagonalAll h hp ω hu m A hA δ hd
  obtain ⟨K2,hm2,h2⟩ := uniformExcitationMoments h hp ω hu m A δ hd
  let K := max K1 K2
  refine ⟨K,hm2.trans (le_max_right _ _),?_⟩
  intro N _ hN hl ht P ψ Δ hP hPP hψ hn hker hΔ hgap
  let B := localEmbed (window N (2*m+1) (by omega) 1) A
  let H := LTI.PeriodicCertificate.total (periodicBond h 1 ht)
  have hdiag (w : Config (ZMod N) d → ℂ) (hw : P.mulVec w=w) : ‖sesq B w w‖≤δ*squaredMass w :=
    h1 N (by dsimp [K] at hN; omega) (by omega) ht 1 w (hker w hw)
  have hloss := LTI.PeriodicRayleigh.groundProjectionLoss P B ψ hP hPP hψ δ hd.le (by linarith) hdiag
  rw [hn,mul_one] at hloss
  obtain ⟨hmass,henergy⟩ := h2 N (by dsimp [K] at hN; omega) hl ht ψ hn (hker ψ hψ)
  change |squaredMass (B.mulVec ψ)-expectation (ω m) (A.conjTranspose*A)|<δ at hmass
  change |(sesq H (B.mulVec ψ) (B.mulVec ψ)).re-
      expectation (ω (m+1)) ((collarA (2*m+1) A).conjTranspose*collarH h (2*m+1)*collarA (2*m+1) A)|<δ at henergy
  rw [← hV] at hmass
  rw [← hE] at henergy
  have hr := LTI.PeriodicRayleigh.groundRayleigh H P B ψ Δ hP hPP hgap
  have hden : V-3*δ ≤ squaredMass (B.mulVec ψ)-squaredMass (P.mulVec (B.mulVec ψ)) := by
    linarith [(abs_lt.mp hmass).1]
  have hv' : 0<V-3*δ := by linarith
  have hnum : (sesq H (B.mulVec ψ) (B.mulVec ψ)).re≤E+δ := by linarith [(abs_lt.mp henergy).2]
  have hh := (mul_le_mul_of_nonneg_left hden hΔ).trans (hr.trans hnum)
  have hbV : b*V=E+ε*V := by dsimp [b]; field_simp [ne_of_gt hv] <;> ring
  have htarget : E+δ≤b*(V-3*δ) := by nlinarith only [hsmall,hbV,hd,hb]
  exact le_of_mul_le_mul_right (hh.trans htarget) hv'

abbrev LocalTest (ω : CenteredFamily d) :=
  Σ m : ℕ, { A : Op d (2*m+1) // Matrix.trace (ω m*A)=0 }

noncomputable def testMass (ω : CenteredFamily d) (t : LocalTest ω) : ℝ :=
  expectation (ω t.1) (t.2.val.conjTranspose*t.2.val)

noncomputable def testEnergy (h : Mat (d × d)) (ω : CenteredFamily d) (t : LocalTest ω) : ℝ :=
  expectation (ω (t.1+1)) ((collarA (2*t.1+1) t.2.val).conjTranspose*
    collarH h (2*t.1+1)*collarA (2*t.1+1) t.2.val)

noncomputable def localGap (h : Mat (d × d)) (ω : CenteredFamily d) : ℝ :=
  sInf {x : ℝ | ∃ t : LocalTest ω, 0 < testMass ω t ∧ x=testEnergy h ω t/testMass ω t}

theorem testEnergyNonneg (h : Mat (d × d)) (hp : h.PosSemidef)
    (ω : CenteredFamily d) (hω : InfiniteFF h ω) (t : LocalTest ω) :
    0≤testEnergy h ω t := by
  have hH : (collarH h (2*t.1+1)).PosSemidef := by
    unfold collarH
    apply Matrix.posSemidef_sum
    intro j hj
    exact LTI.PhysicalLTIMoments.physicalBondPSD h hp _ j (by have := Finset.mem_range.mp hj; omega)
  exact LTI.Kraus.energyNonneg _ _
    ((LTI.Chain.positiveIffPSD _).mp (hω.1.1 (t.1+1)).1)
    (hH.conjTranspose_mul_mul_same (collarA (2*t.1+1) t.2.val))

theorem localGapNonneg (h : Mat (d × d)) (hp : h.PosSemidef)
    (ω : CenteredFamily d) (hω : InfiniteFF h ω)
    (hne : ∃ t : LocalTest ω, 0<testMass ω t) : 0≤localGap h ω := by
  unfold localGap
  apply le_csInf
  · obtain ⟨t,ht⟩ := hne
    exact ⟨_,t,ht,rfl⟩
  · rintro x ⟨t,ht,rfl⟩
    exact div_nonneg (testEnergyNonneg h hp ω hω t) ht.le

theorem actualPeriodicInfUpper (h : Mat (d × d)) (hp : h.PosSemidef)
    (ω : CenteredFamily d) (hω : InfiniteFF h ω)
    (hu : ∀ F : CenteredFamily d, InfiniteFF h F → F=ω)
    (hne : ∃ t : LocalTest ω, 0<testMass ω t)
    (ht : ∀ n : ℕ, (1 : ZMod (n+2))≠0)
    (P : (n : ℕ) → Mat (Config (ZMod (n+2)) d))
    (ψ : (n : ℕ) → Config (ZMod (n+2)) d → ℂ) (Δ : ℕ → ℝ)
    (hfinite : ∀ᶠ n in atTop,
      (P n).IsHermitian ∧ P n*P n=P n ∧ (P n).mulVec (ψ n)=ψ n ∧ squaredMass (ψ n)=1 ∧
      (∀ w, (P n).mulVec w=w →
        (LTI.PeriodicCertificate.total (periodicBond h 1 (ht n))).mulVec w=0) ∧
      0≤Δ n ∧ (Δ n:ℂ) • (1-P n)≤LTI.PeriodicCertificate.total (periodicBond h 1 (ht n))) :
    ∀ ε>0, ∀ᶠ n in atTop, Δ n≤localGap h ω+ε := by
  unfold localGap
  apply LTI.PeriodicGroundLimit.variationalInfUpper Δ (testEnergy h ω) (testMass ω) hne
  · refine ⟨0,?_⟩
    rintro x ⟨t,ht',rfl⟩
    exact div_nonneg (testEnergyNonneg h hp ω hω t) ht'.le
  · intro t hv ε hε
    obtain ⟨K,hm,hK⟩ := finiteRayleighUpper h hp ω hu t.1 t.2.val t.2.property
      (testMass ω t) (testEnergy h ω t) rfl rfl hv (testEnergyNonneg h hp ω hω t) ε hε
    filter_upwards [hfinite,eventually_ge_atTop (2*K+1)] with n hn hbig
    obtain ⟨hp',hpp,hpψ,hnψ,hker,hΔ,hgap⟩ := hn
    exact hK (n+2) (by omega) (by omega) (ht n) (P n) (ψ n) (Δ n)
      hp' hpp hpψ hnψ hker hΔ hgap
end LTI.PhysicalRayleighUpper

#print axioms LTI.PhysicalRayleighUpper.localScale
#print axioms LTI.PhysicalRayleighUpper.complexCenteredUniform
#print axioms LTI.PhysicalRayleighUpper.centeredDiagonalAll
#print axioms LTI.PhysicalRayleighUpper.uniformExcitationMoments
#print axioms LTI.PhysicalRayleighUpper.finiteRayleighUpper
#print axioms LTI.PhysicalRayleighUpper.testEnergyNonneg
#print axioms LTI.PhysicalRayleighUpper.localGapNonneg
#print axioms LTI.PhysicalRayleighUpper.actualPeriodicInfUpper
