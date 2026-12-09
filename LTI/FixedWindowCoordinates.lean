import LTI.SeamDecomposition
import LTI.SewnChannelCoordinates
import Mathlib.Data.List.OfFn

/-! Explicit word regrouping for the physical seam and the collar.
The same two end windows appear in the opposite order. The middle
buffer word is never substituted for the original interior word. -/
open scoped BigOperators
namespace LTI.FixedWindowCoordinates
open LTI.Chain (Word Op)
open LTI.SewnWordGeometry (joinWord seamWord seamSize)
open LTI.SewnEndpointGeometry (endWord tripleWord)
open LTI.SewnBoundary (Input Output Window cycleOrder)
open LTI.SewingCollar (Collar)
open LTI.SeamDecomposition (wordCast seamTriple)
open LTI.SewnChannelCoordinates (bufferWord collarRaw)
open LTI.PhysicalSewnMomentLimit (collarWord)
variable {d : Type*} [Fintype d] [DecidableEq d]
set_option maxHeartbeats 6000000

theorem appendAt {l r : ℕ} (x : Word d l) (y : Word d r) (i : Fin (l+r)) :
    Fin.append x y i = if h : i.val<l then x ⟨i.val,h⟩ else y ⟨i.val-l,by omega⟩ := by
  by_cases h : i.val<l
  · rw [dif_pos h]
    have he : i=Fin.castAdd r ⟨i.val,h⟩ := by apply Fin.ext; rfl
    conv_lhs => rw [he,Fin.append_left]
  · rw [dif_neg h]
    have he : i=Fin.natAdd l ⟨i.val-l,by omega⟩ := by apply Fin.ext; simp; omega
    conv_lhs => rw [he,Fin.append_right]

theorem consAt {l : ℕ} (a : d) (x : Word d l) (i : Fin (l+1)) :
    Fin.cons (α := fun _ : Fin (l+1) => d) a x i = if h : i.val=0 then a else x ⟨i.val-1,by omega⟩ := by
  by_cases h : i.val=0
  · rw [dif_pos h]
    have he : i=0 := Fin.ext h
    rw [he,Fin.cons_zero]
  · rw [dif_neg h]
    have he : i=(⟨i.val-1,by omega⟩ : Fin l).succ := by apply Fin.ext; simp; omega
    conv_lhs => rw [he,Fin.cons_succ]

theorem snocAt {l : ℕ} (x : Word d l) (a : d) (i : Fin (l+1)) :
    Fin.snoc (α := fun _ : Fin (l+1) => d) x a i = if h : i.val<l then x ⟨i.val,h⟩ else a := by
  by_cases h : i.val<l
  · rw [dif_pos h]
    have he : i=(⟨i.val,h⟩ : Fin l).castSucc := by apply Fin.ext; rfl
    conv_lhs => rw [he,Fin.snoc_castSucc]
  · rw [dif_neg h]
    have he : i=Fin.last l := by apply Fin.ext; simp; omega
    rw [he,Fin.snoc_last]

theorem wordCastAt {n n' : ℕ} (h : n=n') (x : Word d n) (i : Fin n') :
    wordCast h x i=x ⟨i.val,by omega⟩ := by
  subst n'
  rfl

-- Forget the dependent length only in the proof: ofFn is injective at
-- every fixed length, and wordCast preserves the underlying list.
private theorem listWordCast {n n' : ℕ} (h : n=n') (x : Word d n) :
    List.ofFn (wordCast h x) = List.ofFn x := by
  subst n'
  rfl

private theorem listSnoc {n : ℕ} (x : Word d n) (a : d) :
    List.ofFn (Fin.snoc x a : Word d (n+1)) = List.ofFn x ++ [a] := by
  rw [List.ofFn_succ']
  simp only [Fin.snoc_castSucc,Fin.snoc_last,List.concat_eq_append]

private theorem listOne (x : Word d 1) : List.ofFn x = [x 0] := by
  rw [List.ofFn_succ]
  simp

def leftEnd (m : ℕ) (a : d) (l : Word d m) (u : Word d 1) : Word d (m+2) :=
  Fin.cons a (Fin.append l u)

def rightEnd (m : ℕ) (w : Word d 1) (r : Word d m) (b : d) : Word d (m+2) :=
  Fin.cons (w 0) (Fin.snoc r b)

def collarTriple (m s : ℕ) : (Word d (m+2) × Word d (2*s+1)) × Word d (m+2) ≃
    Word d (2*(m+s+2)+1) :=
  (tripleWord (m+2) (2*s+1) (m+2)).trans (wordCast (by omega))

theorem seamRegroup (m r : ℕ) (a b : d) (l rr : Word d m) (u w : Word d 1) (q : Word d r) :
    seamWord m 1 (r+2) ((((w,rr),bufferWord r ((b,q),a)),(l,u))) =
      seamTriple m r ((rightEnd m w rr b,q),leftEnd m a l u) := by
  have hn : ((m+2)+r)+(m+2)=seamSize m 1 (r+2) := by
    unfold seamSize
    omega
  let v : Word d (((m+2)+r)+(m+2)) :=
    Fin.append (Fin.append (rightEnd m w rr b) q) (leftEnd m a l u)
  change Fin.append (Fin.append (Fin.append w rr) (Fin.cons b (Fin.snoc q a)))
      (Fin.append l u) = wordCast hn v
  apply List.ofFn_injective
  calc
    _ = List.ofFn v := by
      dsimp only [v]
      simp only [List.ofFn_fin_append,List.ofFn_cons,listSnoc,listOne,
        leftEnd,rightEnd,List.append_assoc,List.cons_append,List.nil_append]
    _ = _ := (listWordCast hn v).symm

theorem collarRegroup (m s : ℕ) (a b : d) (l rr : Word d m) (u w : Word d 1)
    (x : Word d (2*s+1)) :
    collarWord (m+s+1) (oldOdd m s) ((a,((l,rr),(u,(x,w)))),b) =
      collarTriple m s ((leftEnd m a l u,x),rightEnd m w rr b) := by
  change Fin.cons a (Fin.snoc (wordCast _ (Fin.append (Fin.append (Fin.append l u) x)
    (Fin.append w rr))) b) = wordCast _ (Fin.append
      (Fin.append (leftEnd m a l u) x) (rightEnd m w rr b))
  apply List.ofFn_injective
  simp only [listWordCast,List.ofFn_fin_append,List.ofFn_cons,listSnoc,listOne,
    leftEnd,rightEnd,List.append_assoc,List.cons_append,List.nil_append]

def oneWord : Word d 1 ≃ d where
  toFun u := u 0
  invFun a := fun _ => a
  left_inv := by
    intro u
    funext i
    exact congrArg u (Subsingleton.elim 0 i)
  right_inv := by intro a; rfl

def innerWord (s : ℕ) : Word d 1 × (Word d (2*s+1) × Word d 1) ≃ Word d (2*s+3) :=
  (Equiv.prodCongr oneWord (Equiv.prodCongr (Equiv.refl (Word d (2*s+1))) oneWord)).trans
    (LTI.ParentWordSupport.tripleWordEquiv (2*s+1))

def oldTriple (m s : ℕ) : (Word d m × Word d (2*s+3)) × Word d m ≃
    Word d (2*(m+s+1)+1) :=
  (tripleWord m (2*s+3) m).trans (wordCast (by omega))

theorem oldInteriorRegroup (m s : ℕ) (l rr : Word d m) (u w : Word d 1)
    (x : Word d (2*s+1)) :
    oldOdd m s ((l,rr),(u,(x,w))) = oldTriple m s ((l,innerWord s (u,(x,w))),rr) := by
  change wordCast _ (Fin.append (Fin.append (Fin.append l u) x) (Fin.append w rr)) =
    wordCast _ (Fin.append (Fin.append l (Fin.cons (u 0) (Fin.snoc x (w 0)))) rr)
  apply List.ofFn_injective
  simp only [listWordCast,List.ofFn_fin_append,List.ofFn_cons,listSnoc,listOne,
    leftEnd,rightEnd,List.append_assoc,List.cons_append,List.nil_append]

end LTI.FixedWindowCoordinates

#print axioms LTI.FixedWindowCoordinates.appendAt
#print axioms LTI.FixedWindowCoordinates.consAt
#print axioms LTI.FixedWindowCoordinates.snocAt
#print axioms LTI.FixedWindowCoordinates.wordCastAt
#print axioms LTI.FixedWindowCoordinates.seamRegroup
#print axioms LTI.FixedWindowCoordinates.collarRegroup
#print axioms LTI.FixedWindowCoordinates.oldInteriorRegroup
