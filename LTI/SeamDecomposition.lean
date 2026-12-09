import LTI.PhysicalSeamBounds
import LTI.SewnEndpointGeometry
import LTI.RingHamiltonianGeometry

/-! Exact decomposition of the seam and collar windows. -/
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.SeamDecomposition
open LTI.Chain (Op Word bond)
open LTI.SewnWordGeometry (seamSize)
open LTI.PhysicalSeamBounds (seamOpen)
open LTI.IntervalGeometry (intervalLift)
variable {d : Type*} [Fintype d] [DecidableEq d]
set_option maxHeartbeats 3000000

noncomputable def endHamiltonian (h : Matrix (d × d) (d × d) ℂ) (m : ℕ) : Op d (m+2) :=
  ∑ j ∈ Finset.range (m+1), bond h (m+2) j

theorem seamOpenSplit (h : Matrix (d × d) (d × d) ℂ) (m r : ℕ) :
    seamOpen h m (r+2)=
      intervalLift (seamSize m 1 (r+2)) (m+2) 0 (by unfold seamSize; omega) (endHamiltonian h m)+
      intervalLift (seamSize m 1 (r+2)) (m+2) (m+2+r) (by unfold seamSize; omega) (endHamiltonian h m) := by
  unfold seamOpen endHamiltonian
  rw [LTI.RingHamiltonianGeometry.intervalBondSum h _ (m+1) 0 (by unfold seamSize; omega),
    LTI.RingHamiltonianGeometry.intervalBondSum h _ (m+1) (m+2+r) (by unfold seamSize; omega)]
  simp only [zero_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  omega

def wordCast {n n' : ℕ} (h : n=n') : Word d n ≃ Word d n' := by
  subst n'
  exact Equiv.refl _

theorem intervalLengthCast {n n' : ℕ} (hn : n=n') (l j : ℕ) (hj : j+l≤n) (A : Op d l) :
    (intervalLift n' l j (by omega) A).submatrix (wordCast hn) (wordCast hn)=intervalLift n l j hj A := by
  subst n'
  rfl

def seamTriple (m r : ℕ) : (Word d (m+2) × Word d r) × Word d (m+2) ≃
    Word d (seamSize m 1 (r+2)) :=
  (LTI.SewnEndpointGeometry.tripleWord (m+2) r (m+2)).trans
    (wordCast (by unfold seamSize; omega))

theorem seamTripleHamiltonian (h : Matrix (d × d) (d × d) ℂ) (m r : ℕ) :
    (seamOpen h m (r+2)).submatrix (seamTriple m r) (seamTriple m r)=
      LTI.MPS.tensorBlock (LTI.MPS.tensorBlock (endHamiltonian h m) (1 : Op d r)) (1 : Op d (m+2))+
      LTI.MPS.tensorBlock (LTI.MPS.tensorBlock (1 : Op d (m+2)) (1 : Op d r)) (endHamiltonian h m) := by
  rw [seamOpenSplit,Matrix.submatrix_add]
  unfold seamTriple
  have hn : ((m+2)+r)+(m+2)=seamSize m 1 (r+2) := by unfold seamSize; omega
  let e := LTI.SewnEndpointGeometry.tripleWord (d := d) (m+2) r (m+2)
  have hleft := intervalLengthCast (d := d) hn (m+2) 0 (by omega) (endHamiltonian h m)
  have hright := intervalLengthCast (d := d) hn (m+2) (m+2+r) (by omega) (endHamiltonian h m)
  change ((intervalLift _ _ _ _ (endHamiltonian h m)).submatrix (wordCast hn) (wordCast hn)).submatrix e e+
    ((intervalLift _ _ _ _ (endHamiltonian h m)).submatrix (wordCast hn) (wordCast hn)).submatrix e e=_
  rw [hleft,hright]
  exact congrArg₂ (·+·) (LTI.SewnEndpointGeometry.tripleLeft (m+2) r (m+2) (endHamiltonian h m))
    (LTI.SewnEndpointGeometry.tripleRight (m+2) r (m+2) (endHamiltonian h m))

theorem collarOpenSplit (h : Matrix (d × d) (d × d) ℂ) (m v : ℕ) :
    let n := (m+2)+v+(m+2)
    (∑ j ∈ Finset.range (n-1), bond h n j) =
      intervalLift n (m+2) 0 (by omega) (endHamiltonian h m)+
      intervalLift n (v+2) (m+1) (by omega)
        (∑ j ∈ Finset.range (v+1), bond h (v+2) j)+
      intervalLift n (m+2) (m+2+v) (by omega) (endHamiltonian h m) := by
  dsimp only
  let n := (m+2)+v+(m+2)
  change (∑ j ∈ Finset.range (n-1), bond h n j)=_
  unfold endHamiltonian
  rw [LTI.RingHamiltonianGeometry.intervalBondSum h n (m+1) 0 (by dsimp [n]; omega),
    LTI.RingHamiltonianGeometry.intervalBondSum h n (v+1) (m+1) (by dsimp [n]; omega),
    LTI.RingHamiltonianGeometry.intervalBondSum h n (m+1) (m+2+v) (by dsimp [n]; omega)]
  have hn : n-1=(m+1)+(v+1)+(m+1) := by dsimp [n]; omega
  rw [hn,Finset.sum_range_add,Finset.sum_range_add]
  simp only [zero_add]
  have he : m+1+(v+1)=m+2+v := by omega
  rw [he]
end LTI.SeamDecomposition

#print axioms LTI.SeamDecomposition.seamOpenSplit
#print axioms LTI.SeamDecomposition.intervalLengthCast
#print axioms LTI.SeamDecomposition.seamTripleHamiltonian
#print axioms LTI.SeamDecomposition.collarOpenSplit

/-! The input word equivalence depends only on endpoint geometry, not on
any collar or seam regrouping theorem. Keep it available to the independent
parent-window defect module. -/
namespace LTI.FixedWindowCoordinates
open LTI.Chain (Word)
open LTI.SewnBoundary (Input)
open LTI.SewnEndpointGeometry (endWord)
open LTI.SeamDecomposition (wordCast)
variable {d : Type*} [Fintype d] [DecidableEq d]
def oldOdd (m s : ℕ) : Input (Word d m) (Word d 1) (Word d (2*s+1)) ≃
    Word d (2*(m+s+1)+1) :=
  (endWord m 1 (2*s+1)).trans (wordCast (by omega))

end LTI.FixedWindowCoordinates
