import LTI.ActualSDP
import LTI.PeriodicTraceGround
import LTI.PhysicalRayleighBridge
import Mathlib.Analysis.Matrix.PosDef

/-! Actual positive spectral data, with a projection onto the FULL kernel.
No finite-volume simplicity or thermodynamic spectral-gap assumption. -/
open Filter
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.PhysicalSpectralData
open LTI.PhysicalPeriodicBond (Config periodicBond)
open LTI.MPS (squaredMass)
abbrev Mat (X : Type*) := Matrix X X ℂ
set_option maxHeartbeats 5000000
section Finite
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem conjugateMul (U V A B : Mat X) (hVU : V*U=1) :
    (U*A*V)*(U*B*V)=U*(A*B)*V := by
  calc
    _ = U*A*(V*U)*B*V := by noncomm_ring
    _ = _ := by rw [hVU,Matrix.mul_one]; noncomm_ring

theorem conjugateDifference (U V A Z : Mat X) (hUV : U*V=1) (g : ℂ) :
    U*A*V-g • (1-U*Z*V)=U*(A-g • (1-Z))*V := by
  have h : U*(1-Z)*V=1-U*Z*V := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,hUV]
  calc
    _ = U*A*V-g • (U*(1-Z)*V) := by rw [h]
    _ = _ := by
      symm
      calc
        U*(A-g • (1-Z))*V = (U*A-g • (U*(1-Z)))*V := by
          rw [Matrix.mul_sub, Matrix.mul_smul]
        _ = U*A*V-g • (U*(1-Z)*V) := by
          rw [Matrix.sub_mul, Matrix.smul_mul]

theorem minimumPositive (f : X → ℝ) (hne : ∃ i, 0 < f i) :
    ∃ j, 0 < f j ∧ ∀ i, 0 < f i → f j ≤ f i := by
  classical
  let S := Finset.univ.filter (fun i : X => 0 < f i)
  let T := S.image f
  obtain ⟨i,hi⟩ := hne
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
  have hT : T.Nonempty := ⟨f i,Finset.mem_image.mpr ⟨i,hiS,rfl⟩⟩
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp (Finset.min'_mem T hT)
  refine ⟨j,(Finset.mem_filter.mp hj).2,?_⟩
  intro k hk
  rw [he]
  exact Finset.min'_le T (f k) (Finset.mem_image.mpr
    ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩,rfl⟩)

noncomputable def zeroMask (f : X → ℝ) : Mat X := by
  classical
  exact Matrix.diagonal (fun i => if f i=0 then 1 else 0)

theorem zeroMaskHermitian (f : X → ℝ) : (zeroMask f).IsHermitian := by
  classical
  change (zeroMask f).conjTranspose=zeroMask f
  unfold zeroMask
  ext i j
  by_cases hij : i=j
  · subst j
    by_cases h : f i=0 <;> simp [Matrix.diagonal_apply,h]
  · simp [Matrix.diagonal_apply,hij,Ne.symm hij]

theorem zeroMaskIdempotent (f : X → ℝ) : zeroMask f*zeroMask f=zeroMask f := by
  classical
  unfold zeroMask
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i=j
  · subst j
    by_cases h : f i=0 <;> simp [Matrix.diagonal_apply,h]
  · simp [Matrix.diagonal_apply,hij]

theorem diagonalKillsMask (f : X → ℝ) :
    Matrix.diagonal (fun i => (f i:ℂ))*zeroMask f=0 ∧
    zeroMask f*Matrix.diagonal (fun i => (f i:ℂ))=0 := by
  classical
  unfold zeroMask
  constructor
  · rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i=j
    · subst j
      by_cases h : f i=0 <;> simp [Matrix.diagonal_apply,h]
    · simp [Matrix.diagonal_apply,hij]
  · rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i=j
    · subst j
      by_cases h : f i=0 <;> simp [Matrix.diagonal_apply,h]
    · simp [Matrix.diagonal_apply,hij]

theorem diagonalGap (f : X → ℝ) (g : ℝ) (hf : ∀ i, 0≤f i)
    (hg : ∀ i, 0<f i → g≤f i) :
    (g:ℂ) • (1-zeroMask f) ≤ Matrix.diagonal (fun i => (f i:ℂ)) := by
  classical
  apply Matrix.le_iff.mpr
  let k : X → ℂ := fun i => ((f i-(if f i=0 then 0 else g) : ℝ):ℂ)
  have hk : 0 ≤ k := by
    intro i
    change (0:ℂ) ≤ ((f i-(if f i=0 then 0 else g) : ℝ):ℂ)
    apply Complex.nonneg_iff.mpr
    constructor
    · change 0 ≤ f i-(if f i=0 then 0 else g)
      by_cases hi : f i=0
      · simp [hi]
      · rw [if_neg hi]
        exact sub_nonneg.mpr (hg i (lt_of_le_of_ne (hf i) (Ne.symm hi)))
    · simp
  have he : Matrix.diagonal (fun i => (f i:ℂ))-(g:ℂ) • (1-zeroMask f)=Matrix.diagonal k := by
    unfold zeroMask
    ext i j
    by_cases hij : i=j
    · subst j
      by_cases hi : f i=0 <;> simp [k,Matrix.diagonal_apply,Matrix.one_apply,hi,smul_eq_mul,Complex.ofReal_sub]
    · simp [k,Matrix.diagonal_apply,Matrix.one_apply,hij]
  rw [he]
  exact Matrix.PosSemidef.diagonal hk

theorem finiteSpectralData (H : Mat X) (hH : H.PosSemidef) (hNZ : H≠0) :
    ∃ (P : Mat X) (g : ℝ) (v : X → ℂ),
      P.IsHermitian ∧ P*P=P ∧ H*P=0 ∧ P*H=0 ∧
      (∀ w : X → ℂ, H.mulVec w=0 → P.mulVec w=w) ∧
      0<g ∧ (g:ℂ) • (1-P)≤H ∧ v≠0 ∧ H.mulVec v=(g:ℂ) • v := by
  classical
  let f := hH.isHermitian.eigenvalues
  let U : Mat X := hH.isHermitian.eigenvectorUnitary
  let V := U.conjTranspose
  let D := Matrix.diagonal (fun i => (f i:ℂ))
  let Z := zeroMask f
  have hf (i : X) : 0≤f i := hH.eigenvalues_nonneg i
  have hne : ∃ i, 0<f i := by
    by_contra! hn
    apply hNZ
    apply hH.isHermitian.eigenvalues_eq_zero_iff.mp
    funext i
    exact le_antisymm (hn i) (hf i)
  obtain ⟨j,hj,hmin⟩ := minimumPositive f hne
  have hVU : V*U=1 := by
    simpa only [U,V,Unitary.coe_star,Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hH.isHermitian.eigenvectorUnitary
  have hUV : U*V=1 := by
    simpa only [U,V,Unitary.coe_star,Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hH.isHermitian.eigenvectorUnitary
  have hHdiag : H=U*D*V := by
    simpa only [U,V,D,f,Unitary.conjStarAlgAut_apply,Unitary.coe_star,
      Matrix.star_eq_conjTranspose,Function.comp_def,RCLike.ofReal_eq_complex_ofReal] using hH.isHermitian.spectral_theorem
  let P := U*Z*V
  have hP : P.IsHermitian := by
    change (U*Z*U.conjTranspose).conjTranspose=U*Z*U.conjTranspose
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      (zeroMaskHermitian f).eq]
    exact (Matrix.mul_assoc U Z U.conjTranspose).symm
  have hPP : P*P=P := by
    change (U*Z*V)*(U*Z*V)=U*Z*V
    rw [conjugateMul U V Z Z hVU,zeroMaskIdempotent]
  have hDZ : D*Z=0 := (diagonalKillsMask f).1
  have hZD : Z*D=0 := (diagonalKillsMask f).2
  have hHP : H*P=0 := by
    rw [hHdiag]
    change (U*D*V)*(U*Z*V)=0
    rw [conjugateMul U V D Z hVU,hDZ,Matrix.mul_zero,Matrix.zero_mul]
  have hPH : P*H=0 := by
    rw [hHdiag]
    change (U*Z*V)*(U*D*V)=0
    rw [conjugateMul U V Z D hVU,hZD,Matrix.mul_zero,Matrix.zero_mul]
  have hker (w : X → ℂ) (hw : H.mulVec w=0) : P.mulVec w=w := by
    let y := V.mulVec w
    have hDy : D.mulVec y=0 := by
      have he : V*H=D*V := by
        rw [hHdiag]
        calc
          _ = (V*U)*D*V := by noncomm_ring
          _ = _ := by rw [hVU,Matrix.one_mul]
      change D.mulVec (V.mulVec w)=0
      rw [Matrix.mulVec_mulVec,← he,← Matrix.mulVec_mulVec,hw,Matrix.mulVec_zero]
    have hZy : Z.mulVec y=y := by
      funext i
      have hi := congrFun hDy i
      change (Matrix.diagonal (fun i => (f i:ℂ))).mulVec y i=0 at hi
      rw [Matrix.mulVec_diagonal] at hi
      change (f i:ℂ)*y i=0 at hi
      change (zeroMask f).mulVec y i=y i
      unfold zeroMask
      rw [Matrix.mulVec_diagonal]
      by_cases h : f i=0
      · simp [h]
      · have hy : y i=0 := (mul_eq_zero.mp hi).resolve_left (by exact_mod_cast h)
        simp [h,hy]
    change (U*Z*V).mulVec w=w
    calc
      (U*Z*V).mulVec w = U.mulVec (Z.mulVec (V.mulVec w)) := by
        simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc]
      _ = U.mulVec y := by rw [show Z.mulVec (V.mulVec w)=y from hZy]
      _ = w := by
        change U.mulVec (V.mulVec w)=w
        rw [Matrix.mulVec_mulVec,hUV,Matrix.one_mulVec]
  have hgap : (f j:ℂ) • (1-P)≤H := by
    apply Matrix.le_iff.mpr
    have hdiag := Matrix.le_iff.mp (diagonalGap f (f j) hf hmin)
    have he := hdiag.mul_mul_conjTranspose_same U
    change (U*(D-(f j:ℂ) • (1-Z))*V).PosSemidef at he
    rw [← conjugateDifference U V D Z hUV (f j:ℂ),← hHdiag] at he
    exact he
  let v : X → ℂ := U.mulVec (Pi.single j 1)
  have hv : v≠0 := by
    intro hz
    have he : V.mulVec v=Pi.single j 1 := by
      change V.mulVec (U.mulVec (Pi.single j 1))=_
      rw [Matrix.mulVec_mulVec,hVU,Matrix.one_mulVec]
    rw [hz,Matrix.mulVec_zero] at he
    have hi := congrFun he j
    simp at hi
  have hvE : H.mulVec v=(f j:ℂ) • v := by
    have he := hH.isHermitian.mulVec_eigenvectorBasis j
    have hvec : v=⇑(hH.isHermitian.eigenvectorBasis j) :=
      hH.isHermitian.eigenvectorUnitary_mulVec j
    rw [hvec]
    simpa only [f,RCLike.real_smul_eq_coe_smul (K := ℂ),
      RCLike.algebraMap_eq_ofReal,RCLike.ofReal_eq_complex_ofReal] using he
  exact ⟨P,f j,v,hP,hPP,hHP,hPH,hker,hj,hgap,hv,hvE⟩

theorem attainedGapMinimal (H P : Mat X) (g lam : ℝ) (hP : P.IsHermitian)
    (hPP : P*P=P) (hPH : P*H=0) (hgap : (g:ℂ) • (1-P)≤H)
    (v : X → ℂ) (hv : v≠0) (hlam : 0<lam)
    (he : H.mulVec v=(lam:ℂ) • v) : g≤lam := by
  have hz : P.mulVec (H.mulVec v)=0 := by
    rw [Matrix.mulVec_mulVec,hPH,Matrix.zero_mulVec]
  rw [he,Matrix.mulVec_smul] at hz
  have hpv : P.mulVec v=0 := by
    funext i
    have hi := congrFun hz i
    change (lam:ℂ)*(P.mulVec v) i=0 at hi
    exact (mul_eq_zero.mp hi).resolve_left (by exact_mod_cast (ne_of_gt hlam))
  have h := LTI.PeriodicRayleigh.groundRayleigh H P (1 : Mat X) v g hP hPP hgap
  rw [Matrix.one_mulVec,hpv] at h
  have hzero : squaredMass (0 : X → ℂ)=0 := by simp [squaredMass]
  rw [hzero,sub_zero] at h
  unfold LTI.PeriodicRayleigh.sesq at h
  rw [he,dotProduct_smul,LTI.PeriodicRayleigh.massPair] at h
  have hreal : g*squaredMass v≤lam*squaredMass v := by
    simpa only [smul_eq_mul,← Complex.ofReal_mul,Complex.ofReal_re] using h
  exact le_of_mul_le_mul_right hreal (LTI.BlockProjection.positiveMass v hv)
end Finite

section Ring
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

theorem periodicBondNonzero (h : Mat (d × d)) (hh : h≠0)
    (N : ℕ) [NeZero N] (ht : (1:ZMod N)≠0) (i : ZMod N) :
    periodicBond h 1 ht i ≠ 0 := by
  intro hz
  unfold periodicBond at hz
  have he := LTI.ActualSDP.localEmbedFaithful _ _ hz
  apply hh
  ext x y
  obtain ⟨u,rfl⟩ := (LTI.PhysicalPeriodicBond.boolConfig (d := d)).surjective x
  obtain ⟨v,rfl⟩ := (LTI.PhysicalPeriodicBond.boolConfig (d := d)).surjective y
  exact congrArg (fun M : Mat (Config Bool d) => M u v) he

theorem periodicHamiltonianNonzero (h : Mat (d × d)) (hp : h.PosSemidef) (hh : h≠0)
    (N : ℕ) [NeZero N] (ht : (1:ZMod N)≠0) :
    LTI.PeriodicCertificate.total (periodicBond h 1 ht) ≠ 0 := by
  classical
  intro hz
  apply periodicBondNonzero h hh N ht 0
  ext x y
  have he : (∑ i : ZMod N, periodicBond h 1 ht i).mulVec (Pi.single y 1)=0 := by
    change (LTI.PeriodicCertificate.total (periodicBond h 1 ht)).mulVec _=0
    rw [hz,Matrix.zero_mulVec]
  have hv := (LTI.ParentSupport.positiveSumKernel (periodicBond h 1 ht)
    (fun i => LTI.PhysicalPeriodicBond.periodicBondPositive h hp 1 ht i) (Pi.single y 1)).mp he 0
  have hx := congrFun hv x
  simpa [Matrix.mulVec_single_one,Matrix.col] using hx

theorem periodicSpectralData (h : Mat (d × d)) (hp : h.PosSemidef) (hh : h≠0)
    (N : ℕ) [NeZero N] (ht : (1:ZMod N)≠0) :
    let H := LTI.PeriodicCertificate.total (periodicBond h 1 ht)
    ∃ (P : Mat (Config (ZMod N) d)) (g : ℝ) (v : Config (ZMod N) d → ℂ),
      P.IsHermitian ∧ P*P=P ∧ H*P=0 ∧ P*H=0 ∧
      (∀ w, H.mulVec w=0 → P.mulVec w=w) ∧
      0<g ∧ (g:ℂ) • (1-P)≤H ∧ v≠0 ∧ H.mulVec v=(g:ℂ) • v := by
  dsimp only
  apply finiteSpectralData
  · unfold LTI.PeriodicCertificate.total
    exact Matrix.posSemidef_sum _ (fun i _ =>
      LTI.PhysicalPeriodicBond.periodicBondPositive h hp 1 ht i)
  · exact periodicHamiltonianNonzero h hp hh N ht

theorem nontrivialRingStep (n : ℕ) : (1 : ZMod (n+2))≠0 := by
  intro hz
  have he := congrArg ZMod.val hz
  rw [ZMod.val_one'' (by omega : n+2≠1), ZMod.val_zero] at he
  omega

theorem periodicDataFamily {D : Type*} [Fintype D] [DecidableEq D]
    (A : LTI.Transfer.Tensor d D) (h : Mat (d × d)) (hp : h.PosSemidef) (hh : h≠0)
    (hA : LTI.MPS.Annihilates h (fun x : d × d => A x.1*A x.2))
    (G : Mat (D × D))
    (hG : Tendsto (fun n : ℕ => (LTI.Transfer.transfer A)^n) atTop (𝓝 G))
    (htr : Matrix.trace G=1) :
    let H := fun n : ℕ => LTI.PeriodicCertificate.total
      (periodicBond h 1 (nontrivialRingStep n))
    ∃ (P : (n : ℕ) → Mat (Config (ZMod (n+2)) d))
      (ψ v : (n : ℕ) → Config (ZMod (n+2)) d → ℂ) (Δ : ℕ → ℝ),
      (∀ᶠ n in atTop, (P n).IsHermitian ∧ P n*P n=P n ∧
        (P n).mulVec (ψ n)=ψ n ∧ squaredMass (ψ n)=1 ∧
        (∀ w, (P n).mulVec w=w → (H n).mulVec w=0) ∧
        0≤Δ n ∧ (Δ n:ℂ) • (1-P n)≤H n) ∧
      (∀ n, 0<Δ n ∧ v n≠0 ∧ (H n).mulVec (v n)=(Δ n:ℂ) • v n) ∧
      (∀ (n : ℕ) (lam : ℝ) (w : Config (ZMod (n+2)) d → ℂ), 0<lam → w≠0 →
        (H n).mulVec w=(lam:ℂ) • w → Δ n≤lam) := by
  classical
  dsimp only
  let H := fun n : ℕ => LTI.PeriodicCertificate.total (periodicBond h 1 (nontrivialRingStep n))
  have hall (n : ℕ) : ∃ (P : Mat (Config (ZMod (n+2)) d)) (g : ℝ)
      (v : Config (ZMod (n+2)) d → ℂ),
      P.IsHermitian ∧ P*P=P ∧ H n*P=0 ∧ P*H n=0 ∧
      (∀ w, (H n).mulVec w=0 → P.mulVec w=w) ∧
      0<g ∧ (g:ℂ) • (1-P)≤H n ∧ v≠0 ∧ (H n).mulVec v=(g:ℂ) • v :=
    periodicSpectralData h hp hh (n+2) (nontrivialRingStep n)
  choose P Δ v hP hPP hHP hPH hker hpos hgap hv he using hall
  obtain ⟨N0,hN0⟩ := LTI.PeriodicTraceGround.periodicTraceNonzeroEventually A G hG htr
  have hground : ∀ᶠ n : ℕ in atTop, ∃ w : Config (ZMod (n+2)) d → ℂ,
      squaredMass w=1 ∧ (H n).mulVec w=0 := by
    filter_upwards [eventually_ge_atTop N0] with n hn
    let w := LTI.PeriodicTraceGround.traceVector (n+1) A
    have hw : w≠0 := hN0 (n+1) (by omega) inferInstance
    have hz : (H n).mulVec w=0 :=
      LTI.PeriodicTraceGround.periodicTraceGround A h hA (n+1) (by omega) (nontrivialRingStep n)
    obtain ⟨u,s,hs,he,hu,huz⟩ := LTI.PhysicalRayleighBridge.normalizeGround (H n) w hw hz
    exact ⟨u,hu,huz⟩
  let ψ : (n : ℕ) → Config (ZMod (n+2)) d → ℂ := fun n =>
    if hn : ∃ w : Config (ZMod (n+2)) d → ℂ, squaredMass w=1 ∧ (H n).mulVec w=0
    then Classical.choose hn else 0
  refine ⟨P,ψ,v,Δ,?_,?_,?_⟩
  · filter_upwards [hground] with n hn
    have hψ : squaredMass (ψ n)=1 ∧ (H n).mulVec (ψ n)=0 := by
      dsimp [ψ]
      rw [dif_pos hn]
      exact Classical.choose_spec hn
    refine ⟨hP n,hPP n,hker n _ hψ.2,hψ.1,?_,(hpos n).le,hgap n⟩
    intro w hw
    calc
      (H n).mulVec w = (H n).mulVec ((P n).mulVec w) := congrArg (fun z => (H n).mulVec z) hw.symm
      _ = 0 := by rw [Matrix.mulVec_mulVec,hHP n,Matrix.zero_mulVec]
  · exact fun n => ⟨hpos n,hv n,he n⟩
  · intro n lam w hlam hw hE
    exact attainedGapMinimal (H n) (P n) (Δ n) lam (hP n) (hPP n) (hPH n)
      (hgap n) w hw hlam hE
end Ring
end LTI.PhysicalSpectralData

#print axioms LTI.PhysicalSpectralData.conjugateMul
#print axioms LTI.PhysicalSpectralData.conjugateDifference
#print axioms LTI.PhysicalSpectralData.minimumPositive
#print axioms LTI.PhysicalSpectralData.zeroMaskHermitian
#print axioms LTI.PhysicalSpectralData.zeroMaskIdempotent
#print axioms LTI.PhysicalSpectralData.diagonalKillsMask
#print axioms LTI.PhysicalSpectralData.diagonalGap
#print axioms LTI.PhysicalSpectralData.finiteSpectralData
#print axioms LTI.PhysicalSpectralData.attainedGapMinimal
#print axioms LTI.PhysicalSpectralData.periodicBondNonzero
#print axioms LTI.PhysicalSpectralData.periodicHamiltonianNonzero
#print axioms LTI.PhysicalSpectralData.periodicSpectralData
#print axioms LTI.PhysicalSpectralData.nontrivialRingStep
#print axioms LTI.PhysicalSpectralData.periodicDataFamily
