import LTI.Transfer
import LTI.InjectiveGram
import LTI.BlockProjection

/-! Overlap injectivity converts the physical intersection of two MPS
supports to a rectangular matrix factorization. -/
open scoped BigOperators
namespace LTI.ParentIntersection
open LTI.Transfer (Tensor Pair block wordTensor)
variable {D d P Q B : Type*} [Fintype D] [DecidableEq D] [Fintype d]
  [Fintype P] [Fintype Q] [Fintype B]
set_option maxHeartbeats 1000000

def leftFlatten (A : Tensor P D) : Matrix (P × D) D ℂ :=
  Matrix.of fun pu a => A pu.1 a pu.2

def rightFlatten (C : Tensor Q D) : Matrix D (Q × D) ℂ :=
  Matrix.of fun b qv => C qv.1 qv.2 b

def expandMiddle (T : Tensor B D) (X : Matrix (P × D) (Q × D) ℂ) : P × B × Q → ℂ :=
  fun p => ∑ uv : Pair D, T p.2.1 uv.1 uv.2 * X (p.1,uv.1) (p.2.2,uv.2)

theorem expandMiddleInjective (T : Tensor B D)
    (hT : Function.Injective (block T).mulVecLin) :
    Function.Injective (expandMiddle (P := P) (Q := Q) T) := by
  intro X Y h
  ext pu qv
  let x : Pair D → ℂ := fun uv => X (pu.1,uv.1) (qv.1,uv.2)
  let y : Pair D → ℂ := fun uv => Y (pu.1,uv.1) (qv.1,uv.2)
  have he : (block T).mulVecLin x = (block T).mulVecLin y := by
    funext s
    exact congrFun h (pu.1,s,qv.1)
  exact congrFun (hT he) (pu.2,qv.2)

theorem leftFlattenInjective [Nonempty D] (A : Tensor d D) (k : ℕ) (hk : 0 < k)
    (hA : Function.Injective (block (wordTensor A k)).mulVecLin) :
    Function.Injective (leftFlatten A).mulVecLin := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro x hx
  change x=0
  have hz (p : d) (u : D) : ∑ a : D, A p a u * x a = 0 := by
    have h := congrFun (show (leftFlatten A).mulVecLin x = 0 from hx) (p,u)
    exact h
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hk)
  have hw (w : LTI.Transfer.Word d (n+1)) (b : D) :
      ∑ a : D, wordTensor A (n+1) w a b * x a = 0 := by
    simp only [wordTensor, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ u : D, (∑ a : D, A (w 0) a u * x a) *
        wordTensor A n (fun i => w i.succ) u b := by
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = 0 := by simp only [hz, zero_mul, Finset.sum_const_zero]
  let b : D := Classical.choice inferInstance
  let v : Pair D → ℂ := fun ab => if ab.2 = b then x ab.1 else 0
  have hv : (block (wordTensor A (n+1))).mulVecLin v = 0 := by
    funext w
    change (∑ ab : Pair D, wordTensor A (n+1) w ab.1 ab.2 * v ab) = 0
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ a : D, wordTensor A (n+1) w a b * x a := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_eq_single b]
        · simp [v]
        · intro j _ hj
          simp [v,hj]
        · simp
      _ = 0 := hw w b
  have hv0 : v = 0 := hA (by simpa only [map_zero] using hv)
  funext a
  have h := congrFun hv0 (a,b)
  simpa [v] using h

theorem leftInverse {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (L : Matrix Y X ℂ) (hL : Function.Injective L.mulVecLin) :
    ∃ G : Matrix X Y ℂ, G*L=1 := by
  obtain ⟨a,ha,hb⟩ := LTI.InjectiveGram.injectiveMassLower L hL
  obtain ⟨G,P,hG,_,_,_,_,_,_⟩ := LTI.BlockProjection.blockProjection L a ha hb
  exact ⟨G,hG⟩

theorem rectangularIntersection (L : Matrix (P × D) D ℂ)
    (R : Matrix D (Q × D) ℂ) (G : Matrix D (P × D) ℂ) (hG : G*L=1)
    (U : Matrix D (Q × D) ℂ) (V : Matrix (P × D) D ℂ)
    (h : L*U=V*R) : ∃ Z : Matrix D D ℂ, L*U=L*Z*R := by
  refine ⟨G*V, ?_⟩
  have hU : U=G*(V*R) := by
    calc
      U = (G*L)*U := by rw [hG, Matrix.one_mul]
      _ = G*(L*U) := Matrix.mul_assoc _ _ _
      _ = _ := by rw [h]
  calc
    L*U = L*(G*(V*R)) := by rw [hU]
    _ = L*(G*V)*R := by simp only [Matrix.mul_assoc]

theorem tripleWindow (A : Tensor P D) (T : Tensor B D) (C : Tensor Q D)
    (Z : Matrix D D ℂ) (p : P) (s : B) (q : Q) :
    expandMiddle T (leftFlatten A * Z * rightFlatten C) (p,s,q) =
      ∑ ab : Pair D, ((A p * T s)*C q) ab.1 ab.2 * Z ab.1 ab.2 := by
  classical
  calc
    _ = ∑ uv : Pair D, ∑ ab : Pair D,
        T s uv.1 uv.2 * A p ab.1 uv.1 * Z ab.1 ab.2 * C q uv.2 ab.2 := by
      unfold expandMiddle
      apply Finset.sum_congr rfl
      intro uv _
      simp only [leftFlatten, rightFlatten, Matrix.mul_apply, Matrix.of_apply,
        Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = ∑ ab : Pair D, ∑ uv : Pair D,
        T s uv.1 uv.2 * A p ab.1 uv.1 * Z ab.1 ab.2 * C q uv.2 ab.2 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro ab _
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro u _
      ring

theorem overlappingWindowIntersection [DecidableEq P]
    (A : Tensor P D) (T : Tensor B D) (C : Tensor Q D)
    (hT : Function.Injective (block T).mulVecLin)
    (hL : Function.Injective (leftFlatten A).mulVecLin)
    (U : Matrix D (Q × D) ℂ) (V : Matrix (P × D) D ℂ)
    (h : expandMiddle T (leftFlatten A*U) = expandMiddle T (V*rightFlatten C)) :
    ∃ Z : Matrix D D ℂ, ∀ p s q,
      expandMiddle T (leftFlatten A*U) (p,s,q) =
        ∑ ab : Pair D, ((A p*T s)*C q) ab.1 ab.2 * Z ab.1 ab.2 := by
  classical
  obtain ⟨G,hG⟩ := leftInverse (leftFlatten A) hL
  have he := expandMiddleInjective T hT h
  obtain ⟨Z,hZ⟩ := rectangularIntersection (leftFlatten A) (rightFlatten C) G hG U V he
  refine ⟨Z,fun p s q => ?_⟩
  rw [hZ, tripleWindow]
end LTI.ParentIntersection

#print axioms LTI.ParentIntersection.expandMiddleInjective
#print axioms LTI.ParentIntersection.leftFlattenInjective
#print axioms LTI.ParentIntersection.leftInverse
#print axioms LTI.ParentIntersection.rectangularIntersection
#print axioms LTI.ParentIntersection.tripleWindow
#print axioms LTI.ParentIntersection.overlappingWindowIntersection
