import LTI.PhysicalSeamIdentity
import LTI.RawMomentLimits
import LTI.AllLengthRelative

/-! Complete geometric branch action for the actual buffered Hamiltonian.
The proof keeps the physical interaction h, the original interval,
the two true seam arcs, and the buffer-internal bonds explicit. -/
open Filter
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.PhysicalSewnAction
open LTI.Chain (Op Word bond liftAlong)
open LTI.IntervalGeometry (intervalLift)
open LTI.FixedWindowCoordinates (oldOdd oldTriple innerWord oldInteriorRegroup)
open LTI.PhysicalSeamIdentity (Old Raw collarSeams seamRawReindex)
open LTI.SeamDecomposition (wordCast intervalLengthCast endHamiltonian)
open LTI.SewnChannelCoordinates (collarRaw bufferWord)
open LTI.SewingCollar (Collar collarOperator)
open LTI.PhysicalSewnMomentLimit (collarWord collarReindexOperator)
open LTI.PhysicalRayleighBridge (collarH collarA)
open LTI.RawMomentLimits (BranchData rawK rawLift)
open LTI.Intertwine (interior exterior)
open LTI.SewnBoundary (cycleLift)
open LTI.PhysicalSeamBounds (seamOperator)
open LTI.ActualSewingBounds (bufferLift)
open LTI.MPS (tensorBlock blockMatrix Annihilates)
open LTI.Transfer (Tensor wordTensor)
open LTI.PhysicalSewing (Pair End)
variable {d D : Type*} [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
abbrev Mat (X : Type*) := Matrix X X ℂ
set_option maxHeartbeats 5000000

noncomputable def innerHamiltonian (h : Mat (d × d)) (s : ℕ) : Op d (2*s+3) :=
  ∑ j ∈ Finset.range (2*s+2), bond h (2*s+3) j

noncomputable def innerOperator (h : Mat (d × d)) (s : ℕ) :
    Mat (Word d 1 × (Word d (2*s+1) × Word d 1)) :=
  (innerHamiltonian h s).submatrix (innerWord s) (innerWord s)

noncomputable def oldInterior (h : Mat (d × d)) (m s : ℕ) : Op d (2*(m+s+1)+1) :=
  intervalLift (2*(m+s+1)+1) (2*s+3) m (by omega) (innerHamiltonian h s)

/-- An arbitrary observable on the retained physical interior, including
the support defect, uses the same input coordinates. -/
theorem oldObservableReindex (m s : ℕ) (F : Op d (2*s+3)) :
    (intervalLift (2*(m+s+1)+1) (2*s+3) m (by omega) F).submatrix (oldOdd m s) (oldOdd m s)=
      interior (Word d m × Word d m) (F.submatrix (innerWord s) (innerWord s)) := by
  classical
  have ht : (intervalLift (2*(m+s+1)+1) (2*s+3) m (by omega) F).submatrix (oldTriple m s) (oldTriple m s)=
      tensorBlock (tensorBlock (1 : Op d m) F) (1 : Op d m) := by
    unfold oldTriple
    have hn : m+(2*s+3)+m=2*(m+s+1)+1 := by omega
    let e := LTI.SewnEndpointGeometry.tripleWord (d := d) m (2*s+3) m
    change ((intervalLift _ _ _ _ F).submatrix (wordCast hn) (wordCast hn)).submatrix e e=_
    rw [intervalLengthCast hn (2*s+3) m (by omega) F]
    exact LTI.SewnEndpointGeometry.tripleMiddle m (2*s+3) m F
  ext z z'
  obtain ⟨⟨l,rr⟩,⟨u,⟨x,w⟩⟩⟩ := z
  obtain ⟨⟨l',rr'⟩,⟨u',⟨x',w'⟩⟩⟩ := z'
  simp only [Matrix.submatrix_apply,oldInteriorRegroup]
  have he := congrArg (fun H : Mat ((Word d m × Word d (2*s+3)) × Word d m) =>
    H ((l,innerWord s (u,(x,w))),rr) ((l',innerWord s (u',(x',w'))),rr')) ht
  simp only [Matrix.submatrix_apply,tensorBlock,Matrix.of_apply,Matrix.one_apply] at he
  rw [he]
  change ((if l=l' then 1 else 0)*F (innerWord s (u,(x,w)))
    (innerWord s (u',(x',w'))))*(if rr=rr' then 1 else 0) =
    if (l,rr)=(l',rr') then F (innerWord s (u,(x,w)))
      (innerWord s (u',(x',w'))) else 0
  by_cases hl : l=l' <;> by_cases hr : rr=rr' <;> simp [hl,hr]

/-- The original interior Hamiltonian is the general observable case. -/
theorem oldInteriorReindex (h : Mat (d × d)) (m s : ℕ) :
    (oldInterior h m s).submatrix (oldOdd m s) (oldOdd m s)=
      interior (Word d m × Word d m) (innerOperator h s) :=
  oldObservableReindex m s (innerHamiltonian h s)

/-- The actual old interior equals the old interval sum over exactly
2*s+2 bonds starting at m. -/
theorem oldInteriorBondSum (h : Mat (d × d)) (m s : ℕ) :
    oldInterior h m s=∑ j ∈ Finset.range (2*s+2), bond h (2*(m+s+1)+1) (m+j) := by
  unfold oldInterior innerHamiltonian
  exact LTI.RingHamiltonianGeometry.intervalBondSum h _ (2*s+2) m (by omega)

theorem collarInteriorLift (h : Mat (d × d)) (m s : ℕ) :
    collarA (2*(m+s+1)+1) (oldInterior h m s)=
      intervalLift (2*(m+s+2)+1) (2*s+3) (m+1) (by omega) (innerHamiltonian h s) := by
  unfold oldInterior collarA
  rw [LTI.AllLengthRelative.nestedInterval] <;> congr 1 <;> omega

/-- Full physical collar Hamiltonian: both seam terms plus the original
interior. This statement uses exact counts, including m=0 or s=0. -/
theorem collarFullSplit (h : Mat (d × d)) (m s : ℕ) :
    collarH h (2*(m+s+1)+1)=collarA (2*(m+s+1)+1) (oldInterior h m s)+collarSeams h m s := by
  rw [collarInteriorLift]
  unfold collarH collarSeams innerHamiltonian endHamiltonian
  let n := 2*(m+s+2)+1
  change (∑ j ∈ Finset.range (2*(m+s+1)+2), bond h n j)=_
  rw [LTI.RingHamiltonianGeometry.intervalBondSum h n (2*s+2) (m+1) (by dsimp [n]; omega),
    LTI.RingHamiltonianGeometry.intervalBondSum h n (m+1) 0 (by dsimp [n]; omega),
    LTI.RingHamiltonianGeometry.intervalBondSum h n (m+1) (m+2+(2*s+1)) (by dsimp [n]; omega)]
  have hn : 2*(m+s+1)+2=(m+1)+(2*s+2)+(m+1) := by omega
  rw [hn,Finset.sum_range_add,Finset.sum_range_add]
  simp only [zero_add]
  have he : m+1+(2*s+2)=m+2+(2*s+1) := by omega
  rw [he]
  abel

theorem liftAdd {U V X : Type*} [DecidableEq U] (e : U × V ≃ X)
    (A B : Mat V) : liftAlong e (A+B)=liftAlong e A+liftAlong e B := by
  classical
  ext x y
  simp only [liftAlong,Matrix.of_apply,Matrix.add_apply]
  by_cases h : (e.symm x).1=(e.symm y).1 <;> simp [h]

/-- Interior in the actual raw channel, after rotating the collar into
physical order. Uses the already established generic channel coordinate
transport, not a new independent representation of the excitation. -/
theorem interiorRawReindex (h : Mat (d × d)) (m s r : ℕ) :
    let eR := collarRaw (E := Word d m) (I := Word d 1 × (Word d (2*s+1) × Word d 1)) (bufferWord (d := d) r)
    (interior ((Word d m × Word d m) × Word d (r+2)) (innerOperator h s)).submatrix eR eR=
      liftAlong (Equiv.prodComm (Word d r) (Collar d (Old d m s)))
        ((collarA (2*(m+s+1)+1) (oldInterior h m s)).submatrix
          (collarWord (m+s+1) (oldOdd m s)) (collarWord (m+s+1) (oldOdd m s))) := by
  dsimp only
  rw [LTI.SewnChannelCoordinates.interiorCollarReindex,← oldInteriorReindex]
  rw [collarReindexOperator]

/-- No extra geometric assumption: the actual interior-plus-seam is
exactly the raw lift of the fixed physical collar. -/
theorem rawInteriorSeam (h : Mat (d × d)) (m s r : ℕ) :
    interior ((Word d m × Word d m) × Word d (r+2)) (innerOperator h s)+
      cycleLift (I := Word d (2*s+1)) (seamOperator h m (r+2)) =
    rawLift (m+s+1) r (oldOdd m s) (collarH h (2*(m+s+1)+1)) := by
  let eR := collarRaw (E := Word d m) (I := Word d 1 × (Word d (2*s+1) × Word d 1)) (bufferWord (d := d) r)
  let eC := collarWord (m+s+1) (oldOdd (d := d) m s)
  let eS := Equiv.prodComm (Word d r) (Collar d (Old d m s))
  let F : Mat (Raw d m s r) := interior ((Word d m × Word d m) × Word d (r+2)) (innerOperator h s)
  let S : Mat (Raw d m s r) := cycleLift (I := Word d (2*s+1)) (seamOperator h m (r+2))
  let C := collarA (2*(m+s+1)+1) (oldInterior h m s)
  let B := collarSeams h m s
  let H := collarH h (2*(m+s+1)+1)
  have hi : F.submatrix eR eR=liftAlong eS (C.submatrix eC eC) :=
    interiorRawReindex h m s r
  have hs : S.submatrix eR eR=liftAlong eS (B.submatrix eC eC) :=
    seamRawReindex h m s r
  have hsplit : H=C+B := collarFullSplit h m s
  have hsub : (C+B).submatrix eC eC=C.submatrix eC eC+B.submatrix eC eC := by
    ext x y
    simp only [Matrix.submatrix_apply,Matrix.add_apply]
  have he : (F+S).submatrix eR eR =
      (rawLift (m+s+1) r (oldOdd m s) H).submatrix eR eR := by
    calc
      _ = F.submatrix eR eR+S.submatrix eR eR := by
        ext x y
        simp only [Matrix.submatrix_apply,Matrix.add_apply]
      _ = liftAlong eS (C.submatrix eC eC)+liftAlong eS (B.submatrix eC eC) :=
        congrArg₂ (·+·) hi hs
      _ = liftAlong eS ((C+B).submatrix eC eC) := by
        rw [hsub,liftAdd]
      _ = liftAlong eS (H.submatrix eC eC) := by rw [hsplit]
      _ = _ := by
        ext x y
        simp only [rawLift,eR,eS,eC,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  ext x y
  obtain ⟨u,rfl⟩ := eR.surjective x
  obtain ⟨v,rfl⟩ := eR.surjective y
  exact congrArg (fun M : Mat (Collar d (Old d m s) × Word d r) => M u v) he

noncomputable def bufferHamiltonian (h : Mat (d × d)) (r : ℕ) : Op d (r+2) :=
  ∑ j ∈ Finset.range (r+1), bond h (r+2) j

theorem bufferHamiltonianKills (A : Tensor d D) (h : Mat (d × d))
    (hh : Annihilates h (fun x : d × d => A x.1*A x.2)) (r : ℕ) :
    bufferHamiltonian h r*blockMatrix (wordTensor A (r+2))=0 := by
  apply LTI.BondContext.annihilatesBlock
  unfold bufferHamiltonian
  apply LTI.PhysicalSeamBounds.sumAnnihilation
  intro j hj
  exact LTI.BondContext.wordBondAnnihilation A h hh (r+2) j (by have := Finset.mem_range.mp hj; omega)

noncomputable def sewnHamiltonian (h : Mat (d × d)) (m s r : ℕ) : Mat (Raw d m s r) :=
  interior ((Word d m × Word d m) × Word d (r+2)) (innerOperator h s)+
    cycleLift (I := Word d (2*s+1)) (seamOperator h m (r+2))+
    bufferLift (X := Word d m × Word d m) (V := Word d 1 × (Word d (2*s+1) × Word d 1))
      (bufferHamiltonian h r)

/-- Full actual branch action: the last term annihilates *each* Kraus
branch. This is stronger than equality of its two energy moments and
does not require commutation between collar and buffer Hamiltonians. -/
theorem actualSewnBranchAction (A : Tensor d D) (h : Mat (d × d))
    (hh : Annihilates h (fun x : d × d => A x.1*A x.2)) (m s r : ℕ)
    (b : BranchData D (Word d m) (Word d 1 × (Word d (2*s+1) × Word d 1)))
    (j : Pair D ⊕ Unit) :
    sewnHamiltonian h m s r*rawK A b r j =
      rawLift (m+s+1) r (oldOdd m s) (collarH h (2*(m+s+1)+1))*rawK A b r j := by
  let V := blockMatrix (wordTensor A (r+2))*b.T
  have hzV : bufferHamiltonian h r*V=0 := by
    dsimp [V]
    rw [← Matrix.mul_assoc,bufferHamiltonianKills A h hh r,Matrix.zero_mul]
  have hz := LTI.ActualSewingBounds.bufferAnnihilatesBranch
    (V := Word d 1 × (Word d (2*s+1) × Word d 1)) b.W V b.G b.p b.eta b.beta
      (bufferHamiltonian h r) hzV j
  change (bufferLift (X := Word d m × Word d m) (V := Word d 1 × (Word d (2*s+1) × Word d 1))
    (bufferHamiltonian h r))*rawK A b r j=0 at hz
  unfold sewnHamiltonian
  rw [Matrix.add_mul,hz,add_zero,rawInteriorSeam]

/-- Hermitianity is automatic from the physical interaction. The
buffer term need not be PSD for the action identity, but here it is. -/
theorem sewnHamiltonianHermitian (h : Mat (d × d)) (hp : h.PosSemidef) (m s r : ℕ) :
    (sewnHamiltonian h m s r).IsHermitian := by
  have hi : (innerHamiltonian h s).PosSemidef := by
    unfold innerHamiltonian
    exact Matrix.posSemidef_sum _ (fun j hj =>
      LTI.PhysicalLTIMoments.physicalBondPSD h hp _ j (by have := Finset.mem_range.mp hj; omega))
  have hI := LTI.ActualSewingBounds.interiorPositive
    (X := (Word d m × Word d m) × Word d (r+2)) (innerOperator h s) (hi.submatrix (innerWord s))
  have hS := LTI.ActualSewingBounds.cycleLiftPositive (I := Word d (2*s+1)) _
    (LTI.PhysicalSeamBounds.seamOperatorPositive h hp m (r+2) (by omega))
  have hb : (bufferHamiltonian h r).PosSemidef := by
    unfold bufferHamiltonian
    exact Matrix.posSemidef_sum _ (fun j hj =>
      LTI.PhysicalLTIMoments.physicalBondPSD h hp _ j (by have := Finset.mem_range.mp hj; omega))
  exact (hI.isHermitian.add hS.isHermitian).add
    (LTI.ActualSewingBounds.bufferLiftHermitian
      (X := Word d m × Word d m) (V := Word d 1 × (Word d (2*s+1) × Word d 1))
      (bufferHamiltonian h r) hb.isHermitian)

/-- The actual sewn first and second moments now have the physical
limiting values, with no assumed operator correspondence. -/
theorem actualSewnMomentLimits (A : Tensor d D) (h : Mat (d × d)) (hp : h.PosSemidef)
    (hh : Annihilates h (fun x : d × d => A x.1*A x.2)) (m s : ℕ)
    (ω : LTI.Chain.CenteredFamily d)
    (b : BranchData D (Word d m) (Word d 1 × (Word d (2*s+1) × Word d 1)))
    (hR : b.rho=b.R*b.R.conjTranspose)
    (hL : b.L*blockMatrix (fun z => wordTensor A (2*(m+s+1)+1) (oldOdd m s z))=1)
    (hlim : Tendsto (fun r : ℕ => LTI.PeriodicMarginal.marginal
      (wordTensor A (2*(m+s+2)+1)) (wordTensor A r)) atTop (𝓝 (Matrix.of (ω (m+s+2))))) :
    let H := collarH h (2*(m+s+1)+1)
    let S := sewnHamiltonian h m s
    Tendsto (fun r => LTI.Kraus.energy (LTI.Kraus.channel (rawK A b r) b.rho) (S r)) atTop
      (𝓝 (LTI.RawMomentLimits.limitingMoment (m+s+1) (oldOdd m s) ω b H)) ∧
    Tendsto (fun r => LTI.Kraus.energy (LTI.Kraus.channel (rawK A b r) b.rho) (S r*S r)) atTop
      (𝓝 (LTI.RawMomentLimits.limitingMoment (m+s+1) (oldOdd m s) ω b (H*H))) := by
  dsimp only
  exact LTI.RawMomentLimits.actualRawMomentLimits A (m+s+1) (oldOdd m s) ω b hR hL hlim
    (collarH h (2*(m+s+1)+1)) (LTI.LocalGapLower.collarPositive h hp _).isHermitian
    (sewnHamiltonian h m s) (Eventually.of_forall (fun r =>
      ⟨sewnHamiltonianHermitian h hp m s r,fun j => actualSewnBranchAction A h hh m s r b j⟩))

/-- Remaining inputs are precisely the numerical channel bounds from
actualBufferedBounds and the normalized Gram limit. No geometry or
branch-moment hypothesis remains here. -/
theorem actualSewnSecondComparison (A : Tensor d D) (h : Mat (d × d)) (hp : h.PosSemidef)
    (hh : Annihilates h (fun x : d × d => A x.1*A x.2)) (m s : ℕ)
    (ω : LTI.Chain.CenteredFamily d) (hω : LTI.Chain.InfiniteFF h ω)
    (b : BranchData D (Word d m) (Word d 1 × (Word d (2*s+1) × Word d 1)))
    (hR : b.rho=b.R*b.R.conjTranspose)
    (hL : b.L*blockMatrix (fun z => wordTensor A (2*(m+s+1)+1) (oldOdd m s z))=1)
    (hlim : Tendsto (fun r : ℕ => LTI.PeriodicMarginal.marginal
      (wordTensor A (2*(m+s+2)+1)) (wordTensor A r)) atTop (𝓝 (Matrix.of (ω (m+s+2))))) :
    ∀ (g a bnd C L F : ℝ), g=LTI.PhysicalRayleighUpper.localGap h ω → 0≤g →
    ∀ (ar br cr : ℕ → ℝ),
    Tendsto ar atTop (𝓝 a) → Tendsto br atTop (𝓝 bnd) → Tendsto cr atTop (𝓝 C) →
    (∀ᶠ r in atTop, ar r*L≤LTI.Kraus.energy (LTI.Kraus.channel (rawK A b r) b.rho)
      (sewnHamiltonian h m s r)) →
    (∀ᶠ r in atTop, LTI.Kraus.energy (LTI.Kraus.channel (rawK A b r) b.rho)
      (sewnHamiltonian h m s r*sewnHamiltonian h m s r)≤
      (Real.sqrt (br r*(L*F+2))+Real.sqrt (cr r))^2) →
    g*a*L≤(Real.sqrt (bnd*(L*F+2))+Real.sqrt C)^2 := by
  intro g a bnd C L F hg hg0 ar br cr ha hb hc hlo hhi
  subst g
  exact LTI.RawMomentLimits.actualSecondComparison A h hp ω hω (m+s+1) (oldOdd m s) b hR hL hlim
    (sewnHamiltonian h m s) (Eventually.of_forall (fun r =>
      ⟨sewnHamiltonianHermitian h hp m s r,fun j => actualSewnBranchAction A h hh m s r b j⟩))
    hg0 a bnd C L F ar br cr ha hb hc hlo hhi

end LTI.PhysicalSewnAction

#print axioms LTI.PhysicalSewnAction.oldObservableReindex
#print axioms LTI.PhysicalSewnAction.oldInteriorReindex
#print axioms LTI.PhysicalSewnAction.oldInteriorBondSum
#print axioms LTI.PhysicalSewnAction.collarInteriorLift
#print axioms LTI.PhysicalSewnAction.collarFullSplit
#print axioms LTI.PhysicalSewnAction.liftAdd
#print axioms LTI.PhysicalSewnAction.interiorRawReindex
#print axioms LTI.PhysicalSewnAction.rawInteriorSeam
#print axioms LTI.PhysicalSewnAction.bufferHamiltonianKills
#print axioms LTI.PhysicalSewnAction.actualSewnBranchAction
#print axioms LTI.PhysicalSewnAction.sewnHamiltonianHermitian
#print axioms LTI.PhysicalSewnAction.actualSewnMomentLimits
#print axioms LTI.PhysicalSewnAction.actualSewnSecondComparison
