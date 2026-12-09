import LTI.CollarChannel
import LTI.LocalGapLower
import LTI.PhysicalGroundIdentification
import LTI.PhysicalSeamBounds
import LTI.CenteredMPSSupport

/-! Actual Kraus columns as fixed local excitations on odd physical volumes. -/
open Filter
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.PhysicalSewnMomentLimit
open LTI.Chain (Op Word CenteredFamily InfiniteFF centerEquiv centerLift centerTrace liftAlong expectation)
open LTI.Transfer (Tensor wordTensor)
open LTI.SewingCollar (Collar Buffer collarOrder collarOperator collarTensor bufferTensor)
open LTI.LocalExcitationAssembly (column excitationMatrix orderedBranch variance)
open LTI.PhysicalSewing (Pair End)
open LTI.Kraus (energy channel)
open LTI.PhysicalRayleighBridge (collarA collarH)
variable {d D P Q X J : Type*} [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] [Fintype X] [DecidableEq X] [Fintype J]
abbrev Mat (I K : Type*) := Matrix I K ℂ
set_option maxHeartbeats 3000000

theorem centerLiftAsCollar (m : ℕ) (A : Op d (2*m+1)) :
    centerLift m A=collarA (2*m+1) A := by
  let l := 2*m+1
  have h1 : LTI.ParentHamiltonian.liftLast A =
      LTI.IntervalGeometry.intervalLift (l+1) l 0 (by omega) A := by
    have h := LTI.IntervalGeometry.intervalLastLift l l 0 (by omega) A
    rw [LTI.IntervalGeometry.intervalWhole] at h
    exact h
  have h2 : LTI.ParentHamiltonian.liftFirst (LTI.ParentHamiltonian.liftLast A)=collarA l A := by
    rw [h1]
    unfold collarA
    exact LTI.IntervalGeometry.intervalFirstLift (l+1) l 0 (by omega) A
  change centerLift m A=collarA l A
  rw [← h2]
  classical
  ext x y
  obtain ⟨⟨⟨a,b⟩,u⟩,rfl⟩ := (centerEquiv (d := d) m).surjective x
  obtain ⟨⟨⟨a',b'⟩,v⟩,rfl⟩ := (centerEquiv (d := d) m).surjective y
  let e₁ : d × Word d (l+1) ≃ Word d (l+2) := Fin.consEquiv (fun _ => d)
  let e₂ : d × Word d l ≃ Word d (l+1) := Fin.snocEquiv (fun _ => d)
  calc
    _ = if (a,b)=(a',b') then A u v else 0 := by
      simp only [centerLift,liftAlong,Matrix.of_apply,Equiv.symm_apply_apply]
    _ = _ := by
      change _ = liftAlong e₁ (liftAlong e₂ A) (e₁ (a,e₂ (b,u))) (e₁ (a',e₂ (b',v)))
      simp only [liftAlong,Matrix.of_apply,Equiv.symm_apply_apply,Prod.mk.injEq]
      by_cases ha : a=a' <;> by_cases hb : b=b' <;> simp [ha,hb]

def collarWord (m : ℕ) (e : P ≃ Word d (2*m+1)) :
    Collar d P ≃ Word d (2*(m+1)+1) :=
  (collarOrder (C := d) (P := P)).symm.trans
    ((Equiv.prodCongr (Equiv.refl (d × d)) e).trans (centerEquiv m))

theorem collarWordApply (m : ℕ) (e : P ≃ Word d (2*m+1)) (a b : d) (p : P) :
    collarWord m e ((a,p),b)=centerEquiv m ((a,b),e p) := rfl

theorem collarTensorWord (A : Tensor d D) (m : ℕ) (e : P ≃ Word d (2*m+1)) :
    collarTensor A (fun p => wordTensor A (2*m+1) (e p))=
      fun z => wordTensor A (2*(m+1)+1) (collarWord m e z) := by
  funext z
  obtain ⟨⟨a,p⟩,b⟩ := z
  simpa only [collarWordApply,collarTensor] using
    (LTI.CenteredMPSSupport.centerWordTensor A m a b (e p)).symm

theorem collarReindexOperator (m : ℕ) (e : P ≃ Word d (2*m+1)) (A : Op d (2*m+1)) :
    collarOperator (C := d) (A.submatrix e e)=
      (collarA (2*m+1) A).submatrix (collarWord m e) (collarWord m e) := by
  rw [← centerLiftAsCollar]
  ext x y
  obtain ⟨⟨a,p⟩,b⟩ := x
  obtain ⟨⟨a',p'⟩,b'⟩ := y
  rw [Matrix.submatrix_apply,collarWordApply,collarWordApply]
  change liftAlong collarOrder (A.submatrix e e)
      (collarOrder ((a,b),p)) (collarOrder ((a',b'),p')) = _
  simp only [liftAlong,centerLift,Matrix.of_apply,Equiv.symm_apply_apply,Matrix.submatrix_apply]

theorem marginalReindex (U : Tensor P D) (B : Tensor Q D) (e : X ≃ P) :
    LTI.PeriodicMarginal.marginal (fun x => U (e x)) B =
      (LTI.PeriodicMarginal.marginal U B).submatrix e e := by
  ext x y
  simp only [LTI.PeriodicMarginal.marginal,LTI.PeriodicMarginal.periodicAmplitude,
    Matrix.submatrix_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply]

theorem reindexContinuous (e : X ≃ P) :
    Continuous (fun R : Mat P P => R.submatrix e e) := by
  apply continuous_pi
  intro x
  apply continuous_pi
  intro y
  exact continuous_apply_apply (e x) (e y)

theorem physicalCollarMarginalLimit (A : Tensor d D) (m : ℕ) (e : P ≃ Word d (2*m+1))
    (omega : CenteredFamily d)
    (hlim : Tendsto (fun r : ℕ => LTI.PeriodicMarginal.marginal
      (wordTensor A (2*(m+1)+1)) (wordTensor A r)) atTop (𝓝 (Matrix.of (omega (m+1))))) :
    Tendsto (fun r : ℕ => LTI.PeriodicMarginal.marginal
      (collarTensor A (fun p => wordTensor A (2*m+1) (e p))) (wordTensor A r)) atTop
      (𝓝 ((Matrix.of (omega (m+1))).submatrix (collarWord m e) (collarWord m e))) := by
  have hc := ((reindexContinuous (collarWord m e)).tendsto
    (Matrix.of (omega (m+1)))).comp hlim
  apply hc.congr'
  exact Eventually.of_forall (fun r => by
    change (LTI.PeriodicMarginal.marginal (wordTensor A (2*(m+1)+1))
      (wordTensor A r)).submatrix (collarWord m e) (collarWord m e) = _
    rw [collarTensorWord]
    exact (marginalReindex (wordTensor A (2*(m+1)+1)) (wordTensor A r)
      (collarWord m e)).symm)

section ActualChannel
variable {E I : Type*} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
abbrev Old := (E × E) × I

theorem actualFixedCollarLimit (A : Tensor d D) (m : ℕ)
    (e : Old (E := E) (I := I) ≃ Word d (2*m+1))
    (omega : CenteredFamily d)
    (hlim : Tendsto (fun r : ℕ => LTI.PeriodicMarginal.marginal
      (wordTensor A (2*(m+1)+1)) (wordTensor A r)) atTop (𝓝 (Matrix.of (omega (m+1)))))
    (W : Mat E (Pair D)) (G : Mat (End D) (E × E)) (p : Mat (E × E) (E × E))
    (eta : End D → ℂ) (beta : Pair D → ℂ) (T : Mat (Pair D) (Pair D))
    (rho R : Mat (Old (E := E) (I := I)) (Old (E := E) (I := I)))
    (hR : rho=R*R.conjTranspose)
    (L : Mat (Pair D) (Old (E := E) (I := I)))
    (hL : L*LTI.MPS.blockMatrix (fun z => wordTensor A (2*m+1) (e z))=1)
    (H : Mat (Collar d (Old (E := E) (I := I))) (Collar d (Old (E := E) (I := I)))) :
    let K := fun (r : ℕ) => orderedBranch W (bufferTensor A (wordTensor A r)) G p eta beta T
    let F := excitationMatrix W G p eta beta T R L
    let rhoC := (Matrix.of (omega (m+1))).submatrix (collarWord m e) (collarWord m e)
    Tendsto (fun r => energy (channel (fun j => LTI.CollarChannel.reorderedBranch (K r j)) rho)
      (liftAlong (Equiv.prodComm (Word d r) (Collar d (Old (E := E) (I := I)))) H)) atTop
      (𝓝 (∑ j : Pair D ⊕ Unit, ∑ i : Old (E := E) (I := I),
        energy rhoC ((collarOperator (C := d) (F j i)).conjTranspose*H*collarOperator (C := d) (F j i)))) := by
  dsimp only
  let U : Tensor (Old (E := E) (I := I)) D := fun z => wordTensor A (2*m+1) (e z)
  exact LTI.CollarChannel.collarChannelMomentLimit A U (wordTensor A)
    (fun r => orderedBranch W (bufferTensor A (wordTensor A r)) G p eta beta T)
    rho R hR (excitationMatrix W G p eta beta T R L)
    (fun r j i x q => LTI.LocalExcitationAssembly.actualBranchColumn U
      (bufferTensor A (wordTensor A r)) W G p eta beta T R L hL j i x q)
    _ (physicalCollarMarginalLimit A m e omega hlim) H
end ActualChannel

theorem collarPhysicalVariance (h : Matrix (d × d) (d × d) ℂ)
    (omega : CenteredFamily d) (hω : InfiniteFF h omega) (m : ℕ) (A : Op d (2*m+1)) :
    variance (omega (m+1)) (collarA (2*m+1) A)=variance (omega m) A := by
  rw [← centerLiftAsCollar]
  unfold variance centerLift
  rw [LTI.ParentWindowGap.liftAdjoint,← LTI.ParentWindowGap.liftMul]
  have hpair (H : Op d (2*m+1)) :
      Matrix.trace ((Matrix.of (omega (m+1)))*liftAlong (centerEquiv m) H)=
      Matrix.trace ((Matrix.of (omega m))*H) := by
    have hc : LTI.Chain.centerTrace m (Matrix.of (omega (m+1)))=Matrix.of (omega m) := hω.1.2 m
    rw [LTI.Chain.liftAlongTrace,← LTI.Chain.centerTraceReduce,hc]
  unfold energy
  change (Matrix.trace (Matrix.of (omega (m+1)) *
      liftAlong (centerEquiv m) (A.conjTranspose*A))).re -
      ‖Matrix.trace (Matrix.of (omega (m+1)) * liftAlong (centerEquiv m) A)‖^2 =
    (Matrix.trace (Matrix.of (omega m)*(A.conjTranspose*A))).re -
      ‖Matrix.trace (Matrix.of (omega m)*A)‖^2
  rw [hpair (A.conjTranspose*A),hpair A]

theorem physicalCollarGap (h : Matrix (d × d) (d × d) ℂ) (hp : h.PosSemidef)
    (omega : CenteredFamily d) (hω : InfiniteFF h omega) (m : ℕ) (A : Op d (2*m+1)) :
    LTI.PhysicalRayleighUpper.localGap h omega*variance (omega (m+1)) (collarA (2*m+1) A) ≤
      energy (omega (m+1)) ((collarA (2*m+1) A).conjTranspose*collarH h (2*m+1)*collarA (2*m+1) A) := by
  rw [collarPhysicalVariance h omega hω]
  exact LTI.LocalGapLower.localGapVariance h hp omega hω m A

theorem physicalCollarRayleigh (h : Matrix (d × d) (d × d) ℂ) (hp : h.PosSemidef)
    (omega : CenteredFamily d) (hω : InfiniteFF h omega) (m : ℕ)
    (A : J → X → Op d (2*m+1)) (C : Op d (2*(m+1)+1))
    (hg : 0≤LTI.PhysicalRayleighUpper.localGap h omega) (hC : C≤1)
    (hzC : C*(Matrix.of (omega (m+1)))=0)
    (hzC' : (Matrix.of (omega (m+1)))*C=0) :
    let g := LTI.PhysicalRayleighUpper.localGap h omega
    let R : Op d (2*(m+1)+1) := omega (m+1)
    let H := collarH h (2*m+1)
    let F := fun j i => collarA (2*m+1) (A j i)
    g*(∑ j : J, ∑ i : X, energy R ((F j i).conjTranspose*C*F j i)) ≤
      ∑ j : J, ∑ i : X, energy R ((F j i).conjTranspose*H*F j i) ∧
    g*(∑ j : J, ∑ i : X, energy R ((F j i).conjTranspose*H*F j i)) ≤
      ∑ j : J, ∑ i : X, energy R ((F j i).conjTranspose*(H*H)*F j i) := by
  dsimp only
  exact LTI.LocalExcitationAssembly.excitationSumRayleigh (omega (m+1)) (collarH h (2*m+1)) C
    (fun j i => collarA (2*m+1) (A j i)) (LTI.PhysicalRayleighUpper.localGap h omega) hg
    ((LTI.Chain.positiveIffPSD _).mp (hω.1.1 (m+1)).1) (hω.1.1 (m+1)).2
    (LTI.LocalGapLower.collarPositive h hp _) hC (LTI.LocalGapLower.collarGround h hp omega hω m).2
    hzC hzC' (fun j i => physicalCollarGap h hp omega hω m (A j i))

theorem reindexExcitationEnergy (e : X ≃ P) (rho A H : Mat P P) :
    energy (rho.submatrix e e) ((A.submatrix e e).conjTranspose *
      H.submatrix e e * A.submatrix e e)=energy rho (A.conjTranspose*H*A) := by
  have hadj : (A.submatrix e e).conjTranspose = A.conjTranspose.submatrix e e := by
    ext x y
    rfl
  rw [hadj,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  exact LTI.SewingCollar.reindexEnergy e rho (A.conjTranspose*H*A)

theorem reindexBack (m : ℕ) (e : P ≃ Word d (2*m+1)) (F : Mat P P) :
    (F.submatrix e.symm e.symm).submatrix e e=F := by
  ext x y
  simp only [Matrix.submatrix_apply,Equiv.symm_apply_apply]

theorem physicalExcitationPair (m : ℕ) (e : P ≃ Word d (2*m+1))
    (rho H : Op d (2*(m+1)+1)) (F : Mat P P) :
    let eC := collarWord m e
    let A := F.submatrix e.symm e.symm
    energy (rho.submatrix eC eC) ((collarOperator (C := d) F).conjTranspose *
      H.submatrix eC eC * collarOperator (C := d) F) =
      energy rho ((collarA (2*m+1) A).conjTranspose*H*collarA (2*m+1) A) := by
  dsimp only
  have hF := collarReindexOperator m e (F.submatrix e.symm e.symm)
  rw [reindexBack] at hF
  rw [hF]
  exact reindexExcitationEnergy (collarWord m e) rho
    (collarA (2*m+1) (F.submatrix e.symm e.symm)) H

section ActualPhysicalLimits
variable {E I : Type*} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]

theorem actualPhysicalMomentLimit (A : Tensor d D) (m : ℕ)
    (e : Old (E := E) (I := I) ≃ Word d (2*m+1))
    (omega : CenteredFamily d)
    (hlim : Tendsto (fun r : ℕ => LTI.PeriodicMarginal.marginal
      (wordTensor A (2*(m+1)+1)) (wordTensor A r)) atTop
        (𝓝 (Matrix.of (omega (m+1)))))
    (W : Mat E (Pair D)) (G : Mat (End D) (E × E)) (p : Mat (E × E) (E × E))
    (eta : End D → ℂ) (beta : Pair D → ℂ) (T : Mat (Pair D) (Pair D))
    (rho R : Mat (Old (E := E) (I := I)) (Old (E := E) (I := I)))
    (hR : rho=R*R.conjTranspose)
    (L : Mat (Pair D) (Old (E := E) (I := I)))
    (hL : L*LTI.MPS.blockMatrix (fun z => wordTensor A (2*m+1) (e z))=1)
    (H : Op d (2*(m+1)+1)) :
    let K := fun r => orderedBranch W (bufferTensor A (wordTensor A r)) G p eta beta T
    let F := fun j i => (excitationMatrix W G p eta beta T R L j i).submatrix e.symm e.symm
    let eC := collarWord m e
    Tendsto (fun r => energy (channel (fun j => LTI.CollarChannel.reorderedBranch (K r j)) rho)
      (liftAlong (Equiv.prodComm (Word d r) (Collar d (Old (E := E) (I := I))))
        (H.submatrix eC eC))) atTop
      (𝓝 (∑ j : Pair D ⊕ Unit, ∑ i : Old (E := E) (I := I),
        energy (omega (m+1)) ((collarA (2*m+1) (F j i)).conjTranspose*H*collarA (2*m+1) (F j i)))) := by
  dsimp only
  have h := actualFixedCollarLimit A m e omega hlim W G p eta beta T rho R hR L hL
    (H.submatrix (collarWord m e) (collarWord m e))
  dsimp only at h
  let B := excitationMatrix W G p eta beta T R L
  have he : (∑ j : Pair D ⊕ Unit, ∑ i : Old (E := E) (I := I),
      energy ((Matrix.of (omega (m+1))).submatrix (collarWord m e) (collarWord m e))
        ((collarOperator (C := d) (B j i)).conjTranspose *
          H.submatrix (collarWord m e) (collarWord m e) * collarOperator (C := d) (B j i))) =
      ∑ j : Pair D ⊕ Unit, ∑ i : Old (E := E) (I := I),
        energy (omega (m+1)) ((collarA (2*m+1) ((B j i).submatrix e.symm e.symm)).conjTranspose *
          H * collarA (2*m+1) ((B j i).submatrix e.symm e.symm)) := by
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    exact physicalExcitationPair m e (omega (m+1)) H (B j i)
  rw [he] at h
  exact h

theorem actualBranchMomentRayleigh (h : Matrix (d × d) (d × d) ℂ) (hp : h.PosSemidef)
    (omega : CenteredFamily d) (hω : InfiniteFF h omega) (m : ℕ)
    (e : Old (E := E) (I := I) ≃ Word d (2*m+1))
    (W : Mat E (Pair D)) (G : Mat (End D) (E × E)) (p : Mat (E × E) (E × E))
    (eta : End D → ℂ) (beta : Pair D → ℂ) (T : Mat (Pair D) (Pair D))
    (R : Mat (Old (E := E) (I := I)) (Old (E := E) (I := I)))
    (L : Mat (Pair D) (Old (E := E) (I := I)))
    (C : Op d (2*(m+1)+1)) (hg : 0≤LTI.PhysicalRayleighUpper.localGap h omega)
    (hC : C≤1) (hzC : C*(Matrix.of (omega (m+1)))=0)
    (hzC' : (Matrix.of (omega (m+1)))*C=0) :
    let g := LTI.PhysicalRayleighUpper.localGap h omega
    let H := collarH h (2*m+1)
    let F := fun j i => collarA (2*m+1)
      ((excitationMatrix W G p eta beta T R L j i).submatrix e.symm e.symm)
    let E := fun H' : Op d (2*(m+1)+1) => ∑ j : Pair D ⊕ Unit,
      ∑ i : Old (E := E) (I := I), energy (omega (m+1)) ((F j i).conjTranspose*H'*F j i)
    g*E C≤E H ∧ g*E H≤E (H*H) := by
  dsimp only
  exact physicalCollarRayleigh h hp omega hω m
    (fun j i => (excitationMatrix W G p eta beta T R L j i).submatrix e.symm e.symm)
    C hg hC hzC hzC'
end ActualPhysicalLimits
end LTI.PhysicalSewnMomentLimit

#print axioms LTI.PhysicalSewnMomentLimit.centerLiftAsCollar
#print axioms LTI.PhysicalSewnMomentLimit.collarWordApply
#print axioms LTI.PhysicalSewnMomentLimit.collarTensorWord
#print axioms LTI.PhysicalSewnMomentLimit.collarReindexOperator
#print axioms LTI.PhysicalSewnMomentLimit.marginalReindex
#print axioms LTI.PhysicalSewnMomentLimit.reindexContinuous
#print axioms LTI.PhysicalSewnMomentLimit.physicalCollarMarginalLimit
#print axioms LTI.PhysicalSewnMomentLimit.actualFixedCollarLimit
#print axioms LTI.PhysicalSewnMomentLimit.collarPhysicalVariance
#print axioms LTI.PhysicalSewnMomentLimit.physicalCollarGap
#print axioms LTI.PhysicalSewnMomentLimit.physicalCollarRayleigh
#print axioms LTI.PhysicalSewnMomentLimit.reindexExcitationEnergy
#print axioms LTI.PhysicalSewnMomentLimit.reindexBack
#print axioms LTI.PhysicalSewnMomentLimit.physicalExcitationPair
#print axioms LTI.PhysicalSewnMomentLimit.actualPhysicalMomentLimit
#print axioms LTI.PhysicalSewnMomentLimit.actualBranchMomentRayleigh
