import LTI.BondContext
import LTI.SewnBoundary
import LTI.WindowSupport
import LTI.LocalEmbedding

/-! Explicit configuration-space coordinates for old, sewn and
end-support words. The physical word lengths are fixed here. -/
open scoped BigOperators
namespace LTI.SewnWordGeometry
open LTI.Transfer (Tensor Word wordTensor)
open LTI.SewnBoundary (Input Output Window cyclicTensor)
open LTI.WindowSupport (leftWindow rightWindow)
variable {d D : Type*} [Fintype d] [Fintype D] [DecidableEq D]
set_option maxHeartbeats 2000000

def joinWord (a b : ℕ) : Word d a × Word d b ≃ Word d (a+b) where
  toFun x := Fin.append x.1 x.2
  invFun w := (fun i => w (Fin.castAdd b i),fun j => w (Fin.natAdd a j))
  left_inv := by
    rintro ⟨x,y⟩
    apply Prod.ext
    · funext i
      exact Fin.append_left x y i
    · funext i
      exact Fin.append_right x y i
  right_inv := by
    intro w
    exact Fin.append_castAdd_natAdd

theorem joinTensor (A : Tensor d D) (a b : ℕ) (x : Word d a) (y : Word d b) :
    wordTensor A (a+b) (joinWord a b (x,y)) = wordTensor A a x*wordTensor A b y :=
  LTI.BondContext.wordTensorAppend A a b x y

def oldSize (m u v : ℕ) : ℕ := (((m+u)+v)+u)+m
def seamSize (m u r : ℕ) : ℕ := ((u+m)+r)+(m+u)

def oldOrder (m u v : ℕ) : Input (Word d m) (Word d u) (Word d v) ≃
    ((((Word d m × Word d u) × Word d v) × Word d u) × Word d m) where
  toFun z := ((((z.1.1,z.2.1),z.2.2.1),z.2.2.2),z.1.2)
  invFun z := ((z.1.1.1.1,z.2),(z.1.1.1.2,(z.1.1.2,z.1.2)))
  left_inv := by rintro ⟨⟨a,b⟩,⟨c,⟨x,e⟩⟩⟩; rfl
  right_inv := by rintro ⟨⟨⟨⟨a,c⟩,x⟩,e⟩,b⟩; rfl

def oldWord (m u v : ℕ) :
    Input (Word d m) (Word d u) (Word d v) ≃ Word d (oldSize m u v) :=
  (oldOrder m u v).trans
    ((Equiv.prodCongr (Equiv.prodCongr (Equiv.prodCongr
      (joinWord m u) (Equiv.refl (Word d v))) (Equiv.refl (Word d u))) (Equiv.refl (Word d m))).trans
      ((Equiv.prodCongr (Equiv.prodCongr (joinWord (m+u) v) (Equiv.refl (Word d u)))
        (Equiv.refl (Word d m))).trans
        ((Equiv.prodCongr (joinWord ((m+u)+v) u) (Equiv.refl (Word d m))).trans
          (joinWord (((m+u)+v)+u) m))))

theorem oldWordTensor (A : Tensor d D) (m u v : ℕ)
    (z : Input (Word d m) (Word d u) (Word d v)) :
    wordTensor A (oldSize m u v) (oldWord m u v z) =
      (((wordTensor A m z.1.1 * wordTensor A u z.2.1) * wordTensor A v z.2.2.1) *
        wordTensor A u z.2.2.2) * wordTensor A m z.1.2 := by
  change wordTensor A ((((m+u)+v)+u)+m)
    (Fin.append (Fin.append (Fin.append (Fin.append z.1.1 z.2.1) z.2.2.1) z.2.2.2) z.1.2) = _
  simp only [LTI.BondContext.wordTensorAppend]

def seamWord (m u r : ℕ) :
    Window (Word d m) (Word d r) (Word d u) ≃ Word d (seamSize m u r) :=
  (Equiv.prodCongr (Equiv.prodCongr (joinWord u m) (Equiv.refl (Word d r))) (joinWord m u)).trans
    ((Equiv.prodCongr (joinWord (u+m) r) (Equiv.refl (Word d (m+u)))).trans
      (joinWord ((u+m)+r) (m+u)))

theorem seamWordTensor (A : Tensor d D) (m u r : ℕ)
    (z : Window (Word d m) (Word d r) (Word d u)) :
    wordTensor A (seamSize m u r) (seamWord m u r z) =
      cyclicTensor (wordTensor A m) (wordTensor A r) (wordTensor A u) z := by
  change wordTensor A (((u+m)+r)+(m+u))
    (Fin.append (Fin.append (Fin.append z.1.1.1 z.1.1.2) z.1.2) (Fin.append z.2.1 z.2.2)) = _
  simp only [LTI.BondContext.wordTensorAppend,cyclicTensor]

theorem leftWindowTensor (A : Tensor d D) (m u : ℕ) (z : Word d m × Word d u) :
    wordTensor A (m+u) (joinWord m u z) = leftWindow (wordTensor A m) (wordTensor A u) z :=
  LTI.BondContext.wordTensorAppend A m u z.1 z.2

theorem rightWindowTensor (A : Tensor d D) (m u : ℕ) (z : Word d u × Word d m) :
    wordTensor A (u+m) (joinWord u m z) = rightWindow (wordTensor A m) (wordTensor A u) z :=
  LTI.BondContext.wordTensorAppend A u m z.1 z.2

def sewnOrder (m u v r : ℕ) :
    Output (Word d m) (Word d r) (Word d u) (Word d v) ≃
      Input (Word d m) (Word d u) (Word d v) × Word d r where
  toFun z := ((z.1.1,z.2),z.1.2)
  invFun z := ((z.1.1,z.2),z.1.2)
  left_inv := by rintro ⟨⟨⟨a,b⟩,s⟩,⟨c,⟨x,e⟩⟩⟩; rfl
  right_inv := by rintro ⟨⟨⟨a,b⟩,⟨c,⟨x,e⟩⟩⟩,s⟩; rfl

def sewnWord (m u v r : ℕ) :
    Output (Word d m) (Word d r) (Word d u) (Word d v) ≃ Word d (oldSize m u v+r) :=
  (sewnOrder m u v r).trans
    ((Equiv.prodCongr (oldWord m u v) (Equiv.refl (Word d r))).trans (joinWord (oldSize m u v) r))

theorem sewnWordTensor (A : Tensor d D) (m u v r : ℕ)
    (z : Output (Word d m) (Word d r) (Word d u) (Word d v)) :
    wordTensor A (oldSize m u v+r) (sewnWord m u v r z) =
      wordTensor A (oldSize m u v) (oldWord m u v (z.1.1,z.2))*wordTensor A r z.1.2 := by
  change wordTensor A (oldSize m u v+r) (Fin.append (oldWord m u v (z.1.1,z.2)) z.1.2)=_
  rw [LTI.BondContext.wordTensorAppend]

theorem seamAnnihilation (A : Tensor d D) (h : Matrix (d × d) (d × d) ℂ)
    (hh : LTI.MPS.Annihilates h (fun x : d × d => A x.1*A x.2))
    (m u r j : ℕ) (hj : j+1<seamSize m u r) :
    LTI.MPS.Annihilates
      ((LTI.Chain.bond h (seamSize m u r) j).submatrix (seamWord m u r) (seamWord m u r))
      (cyclicTensor (wordTensor A m) (wordTensor A r) (wordTensor A u)) := by
  classical
  intro p a b
  have hbase := LTI.BondContext.wordBondAnnihilation A h hh (seamSize m u r) j hj
  have hz := hbase (seamWord m u r p) a b
  have he := (seamWord (d := d) m u r).sum_comp
    (fun q => LTI.Chain.bond h (seamSize m u r) j (seamWord m u r p) q *
      wordTensor A (seamSize m u r) q a b)
  rw [← he] at hz
  simpa only [Function.comp_apply,Matrix.submatrix_apply,seamWordTensor] using hz
end LTI.SewnWordGeometry

#print axioms LTI.SewnWordGeometry.joinTensor
#print axioms LTI.SewnWordGeometry.oldWordTensor
#print axioms LTI.SewnWordGeometry.seamWordTensor
#print axioms LTI.SewnWordGeometry.leftWindowTensor
#print axioms LTI.SewnWordGeometry.rightWindowTensor
#print axioms LTI.SewnWordGeometry.sewnWordTensor
#print axioms LTI.SewnWordGeometry.seamAnnihilation
