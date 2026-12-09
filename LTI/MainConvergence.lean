import LTI.PhysicalGroundIdentification
import LTI.PhysicalSpectralData
import LTI.SpectralConvergenceBridge
import LTI.NormalizedLowerAssembly
import LTI.NormalizedGroundBridge

/-! Main convergence theorem for the original physical interaction and
injective MPS. No periodic gap limit is assumed. -/
open Filter
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.MainConvergence
open LTI.Chain (Op CenteredFamily InfiniteFF)
open LTI.Transfer (Tensor Pair wordTensor block endpointProduct transfer)
open LTI.MPS (Annihilates)
open LTI.PhysicalPeriodicBond (Config periodicBond)
open LTI.PhysicalRayleighUpper (localGap)
open LTI.ExactSDP (primalValue)
variable {d D X : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X]
abbrev Mat (X : Type*) := Matrix X X ℂ
set_option maxHeartbeats 12000000

/-- Derive the square inequality from the positive-contraction hypothesis. -/
theorem interactionSquareLe (h : Mat X) (hp : h.PosSemidef) (hc : h≤1) : h*h≤h := by
  let f := hp.isHermitian.eigenvalues
  let U : Mat X := hp.isHermitian.eigenvectorUnitary
  let V := U.conjTranspose
  let Dg := Matrix.diagonal (fun i => (f i:ℂ))
  have hVU : V*U=1 := by
    simpa only [U,V,Unitary.coe_star,Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hp.isHermitian.eigenvectorUnitary
  have hUV : U*V=1 := by
    simpa only [U,V,Unitary.coe_star,Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hp.isHermitian.eigenvectorUnitary
  have hdiag : h=U*Dg*V := by
    simpa only [U,V,Dg,f,Unitary.conjStarAlgAut_apply,Unitary.coe_star,
      Matrix.star_eq_conjTranspose,Function.comp_def,RCLike.ofReal_eq_complex_ofReal] using hp.isHermitian.spectral_theorem
  have hD : V*h*U=Dg := by
    calc
      V*h*U = V*(U*Dg*V)*U := by rw [← hdiag]
      _ = (V*U)*Dg*(V*U) := by noncomm_ring
      _ = Dg := by simp only [hVU,Matrix.one_mul,Matrix.mul_one]
  have hDc : Dg≤1 := by
    have he := LTI.Kraus.sandwichMono h 1 hc U
    change V*h*U≤V*1*U at he
    rw [hD,Matrix.mul_one,hVU] at he
    exact he
  have hf (i : X) : 0≤f i := hp.eigenvalues_nonneg i
  have hfc (i : X) : f i≤1 := by
    have hi : 0≤((1 : Mat X)-Dg) i i := (Matrix.le_iff.mp hDc).diag_nonneg
    have hentry : ((1 : Mat X)-Dg) i i = (1:ℂ)-(f i:ℂ) := by
      simp only [Dg,Matrix.sub_apply,Matrix.one_apply_eq,Matrix.diagonal_apply_eq]
    rw [hentry] at hi
    have he : 0≤1-f i := by
      simpa only [Complex.sub_re,Complex.one_re,Complex.ofReal_re] using (Complex.nonneg_iff.mp hi).1
    exact sub_nonneg.mp he
  have hdiff : (Dg-Dg*Dg).PosSemidef := by
    have he : Dg-Dg*Dg=Matrix.diagonal (fun i => ((f i-f i*f i : ℝ):ℂ)) := by
      unfold Dg
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases he : i=j
      · subst j
        simp only [Matrix.sub_apply,Matrix.diagonal_apply_eq,Complex.ofReal_sub,Complex.ofReal_mul]
      · simp [Matrix.diagonal_apply,he]
    rw [he]
    apply Matrix.PosSemidef.diagonal
    intro i
    apply Complex.nonneg_iff.mpr
    constructor
    · change 0≤f i-f i*f i
      nlinarith only [mul_nonneg (hf i) (sub_nonneg.mpr (hfc i))]
    · simp
  apply Matrix.le_iff.mpr
  have he := hdiff.mul_mul_conjTranspose_same U
  change (U*(Dg-Dg*Dg)*V).PosSemidef at he
  have heq : U*(Dg-Dg*Dg)*V=h-h*h := by
    calc
      U*(Dg-Dg*Dg)*V = U*Dg*V-U*(Dg*Dg)*V := by
        rw [Matrix.mul_sub,Matrix.sub_mul]
      _ = U*Dg*V-(U*Dg*V)*(U*Dg*V) := by
        rw [LTI.PhysicalSpectralData.conjugateMul U V Dg Dg hVU]
      _ = h-h*h := by rw [← hdiag]
  rw [heq] at he
  exact he

/-- The ring-size parameter n denotes n+2 sites; the selected gap is
the attained least strictly positive eigenvalue on that ring. -/
theorem ltiSpectralGapConvergence (A : Tensor d D) (k : ℕ) (hk : 0<k)
    (hinj : Function.Injective (block (wordTensor A k)).mulVecLin)
    (h : Mat (d × d)) (hp : h.PosSemidef) (hc : h≤1) (hNZ : h≠0)
    (hh : Annihilates h (fun z : d × d => A z.1*A z.2))
    (ω : CenteredFamily d) (hω : InfiniteFF h ω)
    (hu : ∀ F : CenteredFamily d, InfiniteFF h F → F=ω) :
    let H := fun n : ℕ => LTI.PeriodicCertificate.total
      (periodicBond h 1 (LTI.PhysicalSpectralData.nontrivialRingStep n))
    ∃ Δ : ℕ → ℝ,
      (∀ n, 0<Δ n ∧ ∃ v : Config (ZMod (n+2)) d → ℂ,
        v≠0 ∧ (H n).mulVec v=(Δ n:ℂ) • v) ∧
      (∀ (n : ℕ) (lam : ℝ) (w : Config (ZMod (n+2)) d → ℂ), 0<lam → w≠0 →
        (H n).mulVec w=(lam:ℂ) • w → Δ n≤lam) ∧
      Tendsto (primalValue h) atTop (𝓝 (localGap h ω)) ∧
      Tendsto Δ atTop (𝓝 (localGap h ω)) := by
  obtain ⟨mu,R,Q,TL,TR,SL,SR,hmu,hL,hSL,hR,hSR,hT,htr,hG,hW⟩ :=
    LTI.NormalizedGroundBridge.normalizedJointLimits A k hk hinj
  let A' := LTI.NormalizedGroundBridge.scaledTensor A ((Real.sqrt mu⁻¹ : ℝ):ℂ)
  let C : Mat (Pair D) := Matrix.of fun ac bd => R ac.1 ac.2*Q bd.1 bd.2
  have hff : Annihilates h (fun z : d × d => A' z.1*A' z.2) :=
    LTI.NormalizedGroundBridge.scaledAnnihilation A ((Real.sqrt mu⁻¹ : ℝ):ℂ) h hh
  have hT' : Tendsto (fun n : ℕ => (transfer A')^n) atTop (𝓝 C) := hT
  have htr' : Matrix.trace C=1 := htr
  have hG' : Tendsto (fun n : ℕ => (block (wordTensor A' n)).conjTranspose*block (wordTensor A' n))
      atTop (𝓝 (endpointProduct R Q)) := hG
  have hW' : Tendsto (fun n : ℕ =>
      (LTI.MPS.blockMatrix (wordTensor A' n)*endpointProduct TL TR).conjTranspose *
        (LTI.MPS.blockMatrix (wordTensor A' n)*endpointProduct TL TR))
      atTop (𝓝 (1 : Mat (Pair D))) := hW
  have htn := (LTI.PerronCompact.traceContinuous.tendsto C).comp hT'
  rw [htr'] at htn
  have hlim (m : ℕ) : Tendsto (fun r : ℕ => LTI.PeriodicMarginal.marginal
      (wordTensor A' (2*m+1)) (wordTensor A' r)) atTop (𝓝 (Matrix.of (ω m))) :=
    LTI.PhysicalGroundIdentification.identifyGroundMarginal A'
      (endpointProduct R Q) hG' htn h hff
      (fun l j hj => LTI.PhysicalLTIMoments.physicalBondPSD h hp l j hj) ω hu m
  have hcap := interactionSquareLe h hp hc
  apply LTI.SpectralConvergenceBridge.convergenceWithActualSpectrum A' h hp hNZ hcap hff C hT' htr' ω hω hu
  intro hg
  exact LTI.NormalizedLowerAssembly.normalizedPositiveLower A' h hp hc hcap hNZ hff ω hω hu
    TL TR SL SR hL hSL hR hSR hW' hlim hg
end LTI.MainConvergence

#print axioms LTI.MainConvergence.interactionSquareLe
#print axioms LTI.MainConvergence.ltiSpectralGapConvergence
