import LTI.PhysicalSewnMomentLimit
import LTI.ActualSewingBounds
import LTI.ParentWordSupport

/-! Coordinate transport of the actual Kraus matrices. -/
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.SewnChannelCoordinates
open LTI.Transfer (Tensor Word wordTensor)
open LTI.PhysicalSewing (Pair End Out outputBlock kraus)
open LTI.SewingCollar (Collar Buffer bufferOrder collarOperator bufferTensor)
open LTI.LocalExcitationAssembly (orderedBranch)
open LTI.Kraus (energy channel)
open LTI.Intertwine (exterior interior)
variable {d D E I Q Q' C : Type*}
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q']
  [Fintype C] [DecidableEq C]
abbrev Mat (X Y : Type*) := Matrix X Y ℂ
abbrev Old (E I : Type*) := (E × E) × I
abbrev Raw (E Q I : Type*) := ((E × E) × Q) × I
set_option maxHeartbeats 4000000

def bufferWord (r : ℕ) : Buffer d (Word d r) ≃ Word d (r+2) :=
  (Equiv.prodAssoc d (Word d r) d).trans (LTI.ParentWordSupport.tripleWordEquiv r)

theorem bufferTensorPhysical (A : Tensor d D) (r : ℕ) :
    bufferTensor A (wordTensor A r)=fun z => wordTensor A (r+2) (bufferWord r z) := by
  funext z
  obtain ⟨⟨a,q⟩,b⟩ := z
  exact (LTI.ParentWordSupport.tripleWordTensor A r a q b).symm

def orderedRaw (e : Q' ≃ Q) : Old E I × Q' ≃ Raw E Q I where
  toFun z := ((z.1.1,e z.2),z.1.2)
  invFun z := ((z.1.1,z.2),e.symm z.1.2)
  left_inv := by rintro ⟨⟨a,i⟩,q⟩; simp
  right_inv := by rintro ⟨⟨a,q⟩,i⟩; simp

theorem krausBufferEntry (B : Tensor Q D) (e : Q' ≃ Q)
    (W : Mat E (Pair D)) (G : Mat (End D) (E × E)) (p : Mat (E × E) (E × E))
    (eta : End D → ℂ) (beta : Pair D → ℂ) (T : Mat (Pair D) (Pair D))
    (j : Pair D ⊕ Unit) (x z : E × E) (q : Q') :
    kraus (outputBlock W (LTI.MPS.blockMatrix (fun q' => B (e q'))*T))
      G p eta ((LTI.MPS.blockMatrix (fun q' => B (e q'))*T).mulVec beta) j (x,q) z =
    kraus (outputBlock W (LTI.MPS.blockMatrix B*T)) G p eta
      ((LTI.MPS.blockMatrix B*T).mulVec beta) j (x,e q) z := by
  classical
  cases j with
  | inl j =>
    simp only [kraus,Matrix.mul_apply,outputBlock,LTI.PhysicalSewing.reorderColumns,
      LTI.MPS.tensorBlock,LTI.MPS.blockMatrix,Matrix.of_apply]
  | inr j =>
    simp only [kraus,Matrix.mul_apply,LTI.PhysicalSewing.appendMatrix,
      Matrix.of_apply,Matrix.mulVec, dotProduct,LTI.MPS.blockMatrix]

theorem orderedBranchPhysical (B : Tensor Q D) (e : Q' ≃ Q)
    (W : Mat E (Pair D)) (G : Mat (End D) (E × E)) (p : Mat (E × E) (E × E))
    (eta : End D → ℂ) (beta : Pair D → ℂ) (T : Mat (Pair D) (Pair D))
    (j : Pair D ⊕ Unit) :
    (orderedBranch W (fun q => B (e q)) G p eta beta T j : Mat (Old E I × Q') (Old E I)) =
      (exterior (kraus (outputBlock W (LTI.MPS.blockMatrix B*T)) G p eta
        ((LTI.MPS.blockMatrix B*T).mulVec beta) j)).submatrix (orderedRaw e) id := by
  classical
  ext x y
  obtain ⟨⟨a,i⟩,q⟩ := x
  obtain ⟨b,k⟩ := y
  simp only [orderedBranch,Matrix.of_apply,exterior,Matrix.submatrix_apply,id_eq,orderedRaw,Equiv.coe_fn_mk]
  rw [krausBufferEntry B e W G p eta beta T j a b q]

def collarRaw (e : Buffer C Q' ≃ Q) : Collar C (Old E I) × Q' ≃ Raw E Q I :=
  (bufferOrder (C := C) (P := Old E I) (Q := Q')).symm.trans (orderedRaw e)

theorem reorderedBranchPhysical (B : Tensor Q D) (e : Buffer C Q' ≃ Q)
    (W : Mat E (Pair D)) (G : Mat (End D) (E × E)) (p : Mat (E × E) (E × E))
    (eta : End D → ℂ) (beta : Pair D → ℂ) (T : Mat (Pair D) (Pair D))
    (j : Pair D ⊕ Unit) :
    (LTI.CollarChannel.reorderedBranch (orderedBranch W (fun q => B (e q)) G p eta beta T j) :
      Mat (Collar C (Old E I) × Q') (Old E I)) =
    (exterior (kraus (outputBlock W (LTI.MPS.blockMatrix B*T)) G p eta
        ((LTI.MPS.blockMatrix B*T).mulVec beta) j)).submatrix (collarRaw e) id := by
  unfold LTI.CollarChannel.reorderedBranch
  rw [orderedBranchPhysical B e W G p eta beta T j]
  rfl

theorem physicalChannelReindex (A : Tensor d D) (r : ℕ)
    (W : Mat E (Pair D)) (G : Mat (End D) (E × E)) (p : Mat (E × E) (E × E))
    (eta : End D → ℂ) (beta : Pair D → ℂ) (T : Mat (Pair D) (Pair D))
    (rho : Mat (Old E I) (Old E I)) :
    let B := wordTensor A (r+2)
    let K := fun j => exterior (kraus (outputBlock W (LTI.MPS.blockMatrix B*T)) G p eta
        ((LTI.MPS.blockMatrix B*T).mulVec beta) j)
    let e := collarRaw (E := E) (I := I) (bufferWord (d := d) r)
    (channel K rho).submatrix e e =
      channel (fun j => LTI.CollarChannel.reorderedBranch
        (orderedBranch W (bufferTensor A (wordTensor A r)) G p eta beta T j)) rho := by
  dsimp only
  rw [LTI.SewingCollar.reindexChannel]
  congr 1
  funext j
  rw [bufferTensorPhysical]
  exact (reorderedBranchPhysical (wordTensor A (r+2)) (bufferWord r) W G p eta beta T j).symm

theorem interiorCollarReindex (e : Buffer C Q' ≃ Q) (F : Mat I I) :
    (interior ((E × E) × Q) F).submatrix (collarRaw e) (collarRaw e) =
    LTI.Chain.liftAlong (Equiv.prodComm Q' (Collar C (Old E I)))
      (collarOperator (C := C) (interior (E × E) F)) := by
  classical
  ext x y
  obtain ⟨⟨⟨a,⟨l,i⟩⟩,b⟩,q⟩ := x
  obtain ⟨⟨⟨a',⟨l',i'⟩⟩,b'⟩,q'⟩ := y
  change (if (l,e ((b,q),a))=(l',e ((b',q'),a')) then F i i' else 0) =
    (if q=q' then (if (a,b)=(a',b') then (if l=l' then F i i' else 0) else 0) else 0)
  by_cases hl : l=l' <;> by_cases ha : a=a' <;> by_cases hb : b=b' <;> by_cases hq : q=q' <;>
    simp [hl,ha,hb,hq,e.injective.eq_iff]

theorem interiorMomentPhysical (A : Tensor d D) (r : ℕ)
    (W : Mat E (Pair D)) (G : Mat (End D) (E × E)) (p : Mat (E × E) (E × E))
    (eta : End D → ℂ) (beta : Pair D → ℂ) (T : Mat (Pair D) (Pair D))
    (rho : Mat (Old E I) (Old E I)) (F : Mat I I) :
    let B := wordTensor A (r+2)
    let K := fun j => exterior (kraus (outputBlock W (LTI.MPS.blockMatrix B*T)) G p eta
        ((LTI.MPS.blockMatrix B*T).mulVec beta) j)
    energy (channel K rho) (interior ((E × E) × Word d (r+2)) F) =
      energy (channel (fun j => LTI.CollarChannel.reorderedBranch
        (orderedBranch W (bufferTensor A (wordTensor A r)) G p eta beta T j)) rho)
        (LTI.Chain.liftAlong (Equiv.prodComm (Word d r) (Collar d (Old E I)))
          (collarOperator (C := d) (interior (E × E) F))) := by
  dsimp only
  let B := wordTensor A (r+2)
  let K : Pair D ⊕ Unit → Mat (Raw E (Word d (r+2)) I) (Old E I) :=
    fun j => exterior (kraus (outputBlock W (LTI.MPS.blockMatrix B*T)) G p eta
        ((LTI.MPS.blockMatrix B*T).mulVec beta) j)
  let e := collarRaw (E := E) (I := I) (bufferWord (d := d) r)
  have h := LTI.SewingCollar.reindexEnergy e (channel K rho)
    (interior ((E × E) × Word d (r+2)) F)
  dsimp only [K,B,e] at h
  rw [physicalChannelReindex A r W G p eta beta T rho,interiorCollarReindex] at h
  exact h.symm
end LTI.SewnChannelCoordinates

#print axioms LTI.SewnChannelCoordinates.bufferTensorPhysical
#print axioms LTI.SewnChannelCoordinates.krausBufferEntry
#print axioms LTI.SewnChannelCoordinates.orderedBranchPhysical
#print axioms LTI.SewnChannelCoordinates.reorderedBranchPhysical
#print axioms LTI.SewnChannelCoordinates.physicalChannelReindex
#print axioms LTI.SewnChannelCoordinates.interiorCollarReindex
#print axioms LTI.SewnChannelCoordinates.interiorMomentPhysical
