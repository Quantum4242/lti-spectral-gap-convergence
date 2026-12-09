import LTI.FixedWindowCoordinates

/-! Exact actual seam identity, in the collar and middle-buffer coordinates. -/
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.PhysicalSeamIdentity
open LTI.Chain (Op Word liftAlong)
open LTI.SewnBoundary (Input Output Window cycleLift)
open LTI.SewingCollar (Collar)
open LTI.SewnWordGeometry (seamWord)
open LTI.SewnChannelCoordinates (collarRaw bufferWord)
open LTI.PhysicalSewnMomentLimit (collarWord)
open LTI.FixedWindowCoordinates (leftEnd rightEnd oldOdd collarTriple seamRegroup collarRegroup)
open LTI.SeamDecomposition (endHamiltonian wordCast intervalLengthCast seamTriple seamTripleHamiltonian)
open LTI.IntervalGeometry (intervalLift)
open LTI.PhysicalSeamBounds (seamOpen seamOperator)
open LTI.MPS (tensorBlock)
variable {d : Type*} [Fintype d] [DecidableEq d]
abbrev Mat (X : Type*) := Matrix X X ℂ
abbrev Old (d : Type*) (m s : ℕ) := Input (Word d m) (Word d 1) (Word d (2*s+1))
abbrev Raw (d : Type*) (m s r : ℕ) := Output (Word d m) (Word d (r+2)) (Word d 1) (Word d (2*s+1))
set_option maxHeartbeats 5000000

noncomputable def collarSeams (h : Mat (d × d)) (m s : ℕ) : Op d (2*(m+s+2)+1) :=
  intervalLift (2*(m+s+2)+1) (m+2) 0 (by omega) (endHamiltonian h m)+
  intervalLift (2*(m+s+2)+1) (m+2) (m+2+(2*s+1)) (by omega) (endHamiltonian h m)

theorem collarTripleHamiltonian (h : Mat (d × d)) (m s : ℕ) :
    (collarSeams h m s).submatrix (collarTriple m s) (collarTriple m s) =
      tensorBlock (tensorBlock (endHamiltonian h m) (1 : Op d (2*s+1))) (1 : Op d (m+2))+
      tensorBlock (tensorBlock (1 : Op d (m+2)) (1 : Op d (2*s+1))) (endHamiltonian h m) := by
  unfold collarSeams collarTriple
  rw [Matrix.submatrix_add]
  let e := LTI.SewnEndpointGeometry.tripleWord (d := d) (m+2) (2*s+1) (m+2)
  have hn : (m+2)+(2*s+1)+(m+2)=2*(m+s+2)+1 := by omega
  have hL := intervalLengthCast (d := d) hn (m+2) 0 (by omega) (endHamiltonian h m)
  have hR := intervalLengthCast (d := d) hn (m+2) (m+2+(2*s+1)) (by omega) (endHamiltonian h m)
  change ((intervalLift _ _ _ _ (endHamiltonian h m)).submatrix (wordCast hn) (wordCast hn)).submatrix e e+
    ((intervalLift _ _ _ _ (endHamiltonian h m)).submatrix (wordCast hn) (wordCast hn)).submatrix e e=_
  rw [hL,hR]
  exact congrArg₂ (·+·)
    (LTI.SewnEndpointGeometry.tripleLeft (m+2) (2*s+1) (m+2) (endHamiltonian h m))
    (LTI.SewnEndpointGeometry.tripleRight (m+2) (2*s+1) (m+2) (endHamiltonian h m))

theorem seamRawReindex (h : Mat (d × d)) (m s r : ℕ) :
    let eR := collarRaw (E := Word d m) (I := Word d 1 × (Word d (2*s+1) × Word d 1)) (bufferWord (d := d) r)
    (cycleLift (I := Word d (2*s+1)) (seamOperator h m (r+2))).submatrix eR eR =
      liftAlong (Equiv.prodComm (Word d r) (Collar d (Old d m s)))
        ((collarSeams h m s).submatrix (collarWord (m+s+1) (oldOdd m s))
          (collarWord (m+s+1) (oldOdd m s))) := by
  classical
  dsimp only
  ext z z'
  obtain ⟨⟨⟨a,⟨⟨l,rr⟩,⟨u,⟨x,w⟩⟩⟩⟩,b⟩,q⟩ := z
  obtain ⟨⟨⟨a',⟨⟨l',rr'⟩,⟨u',⟨x',w'⟩⟩⟩⟩,b'⟩,q'⟩ := z'
  -- Compute the coordinates before unfolding the classically defined
  -- conditional. This avoids identifying two different Decidable instances
  -- by definitional equality.
  let eR := collarRaw (E := Word d m) (I := Word d 1 × (Word d (2*s+1) × Word d 1))
    (bufferWord (d := d) r)
  let z : Collar d (Old d m s) × Word d r := (((a,((l,rr),(u,(x,w)))),b),q)
  let z' : Collar d (Old d m s) × Word d r := (((a',((l',rr'),(u',(x',w')))),b'),q')
  let eS := Equiv.prodComm (Word d r) (Collar d (Old d m s))
  have he : LTI.SewnBoundary.cycleOrder (eR z) =
      ((((w,rr),bufferWord r ((b,q),a)),(l,u)),x) := rfl
  have he' : LTI.SewnBoundary.cycleOrder (eR z') =
      ((((w',rr'),bufferWord r ((b',q'),a')),(l',u')),x') := rfl
  have hs : eS.symm z = (q,((a,((l,rr),(u,(x,w)))),b)) := rfl
  have hs' : eS.symm z' = (q',((a',((l',rr'),(u',(x',w')))),b')) := rfl
  change (cycleLift (I := Word d (2*s+1)) (seamOperator h m (r+2))) (eR z) (eR z') =
    liftAlong eS ((collarSeams h m s).submatrix (collarWord (m+s+1) (oldOdd m s))
      (collarWord (m+s+1) (oldOdd m s))) z z'
  simp only [cycleLift,liftAlong,Matrix.of_apply,he,he',hs,hs',seamOperator,Matrix.submatrix_apply]
  simp only [seamRegroup,collarRegroup]
  let L := leftEnd m a l u
  let L' := leftEnd m a' l' u'
  let R := rightEnd m w rr b
  let R' := rightEnd m w' rr' b'
  have h1 := congrArg (fun H : Mat ((Word d (m+2) × Word d r) × Word d (m+2)) =>
    H ((R,q),L) ((R',q'),L')) (seamTripleHamiltonian h m r)
  have h2 := congrArg (fun H : Mat ((Word d (m+2) × Word d (2*s+1)) × Word d (m+2)) =>
    H ((L,x),R) ((L',x'),R')) (collarTripleHamiltonian h m s)
  simp only [Matrix.submatrix_apply,Matrix.add_apply,tensorBlock,Matrix.of_apply,Matrix.one_apply] at h1 h2
  -- The two entry formulas are equal after fixing the two spectator
  -- indices, irrespective of which Decidable was used to define cycleLift.
  rw [h1,h2]
  by_cases hx : x=x' <;> by_cases hq : q=q' <;> simp [hx,hq] <;> ring
end LTI.PhysicalSeamIdentity

#print axioms LTI.PhysicalSeamIdentity.collarTripleHamiltonian
#print axioms LTI.PhysicalSeamIdentity.seamRawReindex
