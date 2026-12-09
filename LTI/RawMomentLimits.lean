import LTI.SewnChannelCoordinates
import LTI.ExcitationLimit

/-! Transfer both actual sewn moments to the fixed physical collar. -/
open Filter
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.RawMomentLimits
open LTI.Chain (Op Word CenteredFamily InfiniteFF liftAlong)
open LTI.Transfer (Tensor wordTensor)
open LTI.SewingCollar (Collar)
open LTI.SewnChannelCoordinates (Old Raw collarRaw bufferWord)
open LTI.PhysicalSewnMomentLimit (collarWord actualPhysicalMomentLimit)
open LTI.PhysicalSewing (Pair End outputBlock kraus)
open LTI.Kraus (energy channel pullback channelEnergy)
open LTI.Intertwine (exterior)
open LTI.LocalExcitationAssembly (excitationMatrix)
variable {d D E I X Y J : Type*}
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype J]
abbrev Mat (X Y : Type*) := Matrix X Y ℂ
set_option maxHeartbeats 4000000

theorem equalBranchMoments (K : J → Mat Y X) (rho : Mat X X) (H C : Mat Y Y)
    (hH : H.IsHermitian) (hC : C.IsHermitian)
    (he : ∀ j, H*K j=C*K j) :
    energy (channel K rho) H=energy (channel K rho) C ∧
    energy (channel K rho) (H*H)=energy (channel K rho) (C*C) := by
  have hstar (j : J) : (K j).conjTranspose*H=(K j).conjTranspose*C := by
    have h := congrArg (fun M : Mat Y X => M.conjTranspose) (he j)
    simpa only [Matrix.conjTranspose_mul,hH.eq,hC.eq] using h
  have hfirst : pullback K H=pullback K C := by
    unfold pullback
    apply Finset.sum_congr rfl
    intro j _
    calc
      (K j).conjTranspose*H*K j = (K j).conjTranspose*(H*K j) := Matrix.mul_assoc _ _ _
      _ = (K j).conjTranspose*(C*K j) := by rw [he j]
      _ = (K j).conjTranspose*C*K j := (Matrix.mul_assoc _ _ _).symm
  have hsecond : pullback K (H*H)=pullback K (C*C) := by
    unfold pullback
    apply Finset.sum_congr rfl
    intro j _
    calc
      ((K j).conjTranspose*(H*H))*K j =
          ((K j).conjTranspose*H)*(H*K j) := by simp only [Matrix.mul_assoc]
      _ = ((K j).conjTranspose*C)*(C*K j) := by rw [hstar j,he j]
      _ = _ := by simp only [Matrix.mul_assoc]
  constructor
  · rw [channelEnergy,channelEnergy,hfirst]
  · rw [channelEnergy,channelEnergy,hsecond]

section Actual
structure BranchData (D E I : Type*) where
  W : Mat E (Pair D)
  G : Mat (End D) (E × E)
  p : Mat (E × E) (E × E)
  eta : End D → ℂ
  beta : Pair D → ℂ
  T : Mat (Pair D) (Pair D)
  rho : Mat (Old E I) (Old E I)
  R : Mat (Old E I) (Old E I)
  L : Mat (Pair D) (Old E I)

noncomputable def rawK (A : Tensor d D) (b : BranchData D E I) (r : ℕ)
    (j : Pair D ⊕ Unit) : Mat (Raw E (Word d (r+2)) I) (Old E I) :=
  let V := LTI.MPS.blockMatrix (wordTensor A (r+2))*b.T
  exterior (kraus (outputBlock b.W V) b.G b.p b.eta (V.mulVec b.beta) j)

noncomputable def rawLift (m r : ℕ) (e : Old E I ≃ Word d (2*m+1))
    (H : Op d (2*(m+1)+1)) : Mat (Raw E (Word d (r+2)) I) (Raw E (Word d (r+2)) I) :=
  let eR := collarRaw (E := E) (I := I) (bufferWord (d := d) r)
  (liftAlong (Equiv.prodComm (Word d r) (Collar d (Old E I)))
    (H.submatrix (collarWord m e) (collarWord m e))).submatrix eR.symm eR.symm

noncomputable def limitingMoment (m : ℕ) (e : Old E I ≃ Word d (2*m+1))
    (ω : CenteredFamily d) (b : BranchData D E I) (H : Op d (2*(m+1)+1)) : ℝ :=
  ∑ j : Pair D ⊕ Unit, ∑ i : Old E I,
    let F := LTI.PhysicalRayleighBridge.collarA (2*m+1)
      ((excitationMatrix b.W b.G b.p b.eta b.beta b.T b.R b.L j i).submatrix e.symm e.symm)
    energy (ω (m+1)) (F.conjTranspose*H*F)

theorem rawLiftMul (m r : ℕ) (e : Old E I ≃ Word d (2*m+1))
    (H C : Op d (2*(m+1)+1)) : rawLift m r e (H*C)=rawLift m r e H*rawLift m r e C := by
  let eC := collarWord m e
  let eR := collarRaw (E := E) (I := I) (bufferWord (d := d) r)
  let E0 := Equiv.prodComm (Word d r) (Collar d (Old E I))
  have hprod : (H*C).submatrix eC eC=(H.submatrix eC eC)*(C.submatrix eC eC) := by
    rw [Matrix.submatrix_mul_equiv]
  change (liftAlong E0 ((H*C).submatrix eC eC)).submatrix eR.symm eR.symm =
    (liftAlong E0 (H.submatrix eC eC)).submatrix eR.symm eR.symm *
      (liftAlong E0 (C.submatrix eC eC)).submatrix eR.symm eR.symm
  rw [hprod,LTI.ParentWindowGap.liftMul,Matrix.submatrix_mul_equiv]

theorem rawLiftHermitian (m r : ℕ) (e : Old E I ≃ Word d (2*m+1))
    (H : Op d (2*(m+1)+1)) (hH : H.IsHermitian) : (rawLift m r e H).IsHermitian := by
  unfold rawLift
  apply Matrix.IsHermitian.submatrix
  change (liftAlong _ (H.submatrix (collarWord m e) (collarWord m e))).conjTranspose = _
  rw [LTI.ParentWindowGap.liftAdjoint,(hH.submatrix (collarWord m e)).eq]

theorem rawMomentLimit (A : Tensor d D) (m : ℕ) (e : Old E I ≃ Word d (2*m+1))
    (ω : CenteredFamily d) (b : BranchData D E I)
    (hR : b.rho=b.R*b.R.conjTranspose)
    (hL : b.L*LTI.MPS.blockMatrix (fun z => wordTensor A (2*m+1) (e z))=1)
    (hlim : Tendsto (fun r : ℕ => LTI.PeriodicMarginal.marginal
      (wordTensor A (2*(m+1)+1)) (wordTensor A r)) atTop (𝓝 (Matrix.of (ω (m+1)))))
    (H : Op d (2*(m+1)+1)) :
    Tendsto (fun r => energy (channel (rawK A b r) b.rho) (rawLift m r e H)) atTop
      (𝓝 (limitingMoment m e ω b H)) := by
  have h := actualPhysicalMomentLimit A m e ω hlim b.W b.G b.p b.eta b.beta b.T b.rho b.R hR b.L hL H
  dsimp only at h
  apply h.congr'
  exact Eventually.of_forall (fun r => by
    let eR := collarRaw (E := E) (I := I) (bufferWord (d := d) r)
    let Hr := liftAlong (Equiv.prodComm (Word d r) (Collar d (Old E I)))
      (H.submatrix (collarWord m e) (collarWord m e))
    have he := LTI.SewingCollar.reindexEnergy eR (channel (rawK A b r) b.rho) (rawLift m r e H)
    have hh : (rawLift m r e H).submatrix eR eR=Hr := by
      ext x y
      simp only [rawLift,eR,Hr,Matrix.submatrix_apply,Equiv.symm_apply_apply]
    rw [hh] at he
    have hc := LTI.SewnChannelCoordinates.physicalChannelReindex A r b.W b.G b.p b.eta b.beta b.T b.rho
    dsimp only at hc
    change (channel (rawK A b r) b.rho).submatrix eR eR=_ at hc
    rw [hc] at he
    exact he)

theorem actualRawMomentLimits (A : Tensor d D) (m : ℕ) (e : Old E I ≃ Word d (2*m+1))
    (ω : CenteredFamily d) (b : BranchData D E I)
    (hR : b.rho=b.R*b.R.conjTranspose)
    (hL : b.L*LTI.MPS.blockMatrix (fun z => wordTensor A (2*m+1) (e z))=1)
    (hlim : Tendsto (fun r : ℕ => LTI.PeriodicMarginal.marginal
      (wordTensor A (2*(m+1)+1)) (wordTensor A r)) atTop (𝓝 (Matrix.of (ω (m+1)))))
    (H : Op d (2*(m+1)+1)) (hH : H.IsHermitian)
    (S : (r : ℕ) → Mat (Raw E (Word d (r+2)) I) (Raw E (Word d (r+2)) I))
    (hS : ∀ᶠ r in atTop, (S r).IsHermitian ∧ ∀ j, S r*rawK A b r j=rawLift m r e H*rawK A b r j) :
    Tendsto (fun r => energy (channel (rawK A b r) b.rho) (S r)) atTop
      (𝓝 (limitingMoment m e ω b H)) ∧
    Tendsto (fun r => energy (channel (rawK A b r) b.rho) (S r*S r)) atTop
      (𝓝 (limitingMoment m e ω b (H*H))) := by
  have h1 := rawMomentLimit A m e ω b hR hL hlim H
  have h2 := rawMomentLimit A m e ω b hR hL hlim (H*H)
  have he : ∀ᶠ r in atTop,
      energy (channel (rawK A b r) b.rho) (S r)=energy (channel (rawK A b r) b.rho) (rawLift m r e H) ∧
      energy (channel (rawK A b r) b.rho) (S r*S r)=energy (channel (rawK A b r) b.rho) (rawLift m r e (H*H)) := by
    filter_upwards [hS] with r hr
    have h := equalBranchMoments (rawK A b r) b.rho (S r) (rawLift m r e H)
      hr.1 (rawLiftHermitian m r e H hH) hr.2
    rw [rawLiftMul]
    exact h
  exact ⟨h1.congr' (he.mono fun r hr => hr.1.symm),h2.congr' (he.mono fun r hr => hr.2.symm)⟩

theorem limitingSecondRayleigh (h : Matrix (d × d) (d × d) ℂ) (hp : h.PosSemidef)
    (ω : CenteredFamily d) (hω : InfiniteFF h ω) (m : ℕ) (e : Old E I ≃ Word d (2*m+1))
    (b : BranchData D E I) (hg : 0≤LTI.PhysicalRayleighUpper.localGap h ω) :
    let H := LTI.PhysicalRayleighBridge.collarH h (2*m+1)
    LTI.PhysicalRayleighUpper.localGap h ω*limitingMoment m e ω b H ≤ limitingMoment m e ω b (H*H) := by
  dsimp only
  have hc : (0 : Op d (2*(m+1)+1))≤1 := Matrix.PosSemidef.one.nonneg
  have h := LTI.PhysicalSewnMomentLimit.actualBranchMomentRayleigh h hp ω hω m e
    b.W b.G b.p b.eta b.beta b.T b.R b.L 0 hg hc (by simp) (by simp)
  exact h.2

theorem actualSecondComparison (A : Tensor d D) (h : Matrix (d × d) (d × d) ℂ)
    (hp : h.PosSemidef) (ω : CenteredFamily d) (hω : InfiniteFF h ω) (m : ℕ)
    (e : Old E I ≃ Word d (2*m+1)) (b : BranchData D E I)
    (hR : b.rho=b.R*b.R.conjTranspose)
    (hL : b.L*LTI.MPS.blockMatrix (fun z => wordTensor A (2*m+1) (e z))=1)
    (hlim : Tendsto (fun r : ℕ => LTI.PeriodicMarginal.marginal
      (wordTensor A (2*(m+1)+1)) (wordTensor A r)) atTop (𝓝 (Matrix.of (ω (m+1)))))
    (S : (r : ℕ) → Mat (Raw E (Word d (r+2)) I) (Raw E (Word d (r+2)) I))
    (hS : ∀ᶠ r in atTop, (S r).IsHermitian ∧ ∀ j, S r*rawK A b r j=
      rawLift m r e (LTI.PhysicalRayleighBridge.collarH h (2*m+1))*rawK A b r j)
    (hg : 0≤LTI.PhysicalRayleighUpper.localGap h ω)
    (a bnd C L F : ℝ) (ar br cr : ℕ → ℝ)
    (ha : Tendsto ar atTop (𝓝 a)) (hb : Tendsto br atTop (𝓝 bnd)) (hc : Tendsto cr atTop (𝓝 C))
    (hlo : ∀ᶠ r in atTop, ar r*L≤energy (channel (rawK A b r) b.rho) (S r))
    (hhi : ∀ᶠ r in atTop, energy (channel (rawK A b r) b.rho) (S r*S r)≤
      (Real.sqrt (br r*(L*F+2))+Real.sqrt (cr r))^2) :
    LTI.PhysicalRayleighUpper.localGap h ω*a*L≤(Real.sqrt (bnd*(L*F+2))+Real.sqrt C)^2 := by
  let H := LTI.PhysicalRayleighBridge.collarH h (2*m+1)
  obtain ⟨he,he2⟩ := actualRawMomentLimits A m e ω b hR hL hlim H
    (LTI.LocalGapLower.collarPositive h hp _).isHermitian S hS
  exact LTI.SewingLimit.secondMomentLimit _ a bnd C L F _ _ hg ar br cr _ _
    ha hb hc he he2 hlo hhi (limitingSecondRayleigh h hp ω hω m e b hg)
end Actual
end LTI.RawMomentLimits

#print axioms LTI.RawMomentLimits.equalBranchMoments
#print axioms LTI.RawMomentLimits.rawLiftMul
#print axioms LTI.RawMomentLimits.rawLiftHermitian
#print axioms LTI.RawMomentLimits.rawMomentLimit
#print axioms LTI.RawMomentLimits.actualRawMomentLimits
#print axioms LTI.RawMomentLimits.limitingSecondRayleigh
#print axioms LTI.RawMomentLimits.actualSecondComparison
