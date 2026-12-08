import LTI.ParentSupport
import LTI.BondContext

/-! Every recursively imposed finite parent-window constraint is exactly
the MPS support. The overlap has at least the injective length k. -/
open scoped BigOperators
namespace LTI.ParentWordSupport
open LTI.Transfer (Tensor Word Pair wordTensor block)
open LTI.ParentSupport (LeftSupport RightSupport TripleSupport)
variable {d D : Type*} [Fintype d] [Fintype D] [DecidableEq D]
set_option maxHeartbeats 1000000

def WordSupport (A : Tensor d D) (n : ℕ) (f : Word d n → ℂ) : Prop :=
  ∃ c : Pair D → ℂ, ∀ x, f x = ∑ ab : Pair D, wordTensor A n x ab.1 ab.2 * c ab

def WindowConstraints (A : Tensor d D) (k : ℕ) :
    (n : ℕ) → (Word d (k+n+1) → ℂ) → Prop
  | 0, f => WordSupport A (k+1) f
  | n+1, f =>
      (∀ a : d, WindowConstraints A k n (fun x => f (Fin.cons a x))) ∧
      (∀ b : d, WindowConstraints A k n (fun x => f (Fin.snoc x b)))

def tripleWordEquiv (m : ℕ) : d × Word d m × d ≃ Word d (m+2) where
  toFun x := Fin.cons x.1 (Fin.snoc x.2.1 x.2.2)
  invFun x := (x 0, Fin.init (Fin.tail x), Fin.tail x (Fin.last m))
  left_inv := by
    rintro ⟨a,s,b⟩
    simp
  right_inv := by
    intro x
    change Fin.cons (x 0) (Fin.snoc (Fin.init (Fin.tail x)) (Fin.tail x (Fin.last m))) = x
    rw [Fin.snoc_init_self, Fin.cons_self_tail]

theorem tripleWordTensor (A : Tensor d D) (m : ℕ) (a : d) (s : Word d m) (b : d) :
    wordTensor A (m+2) (Fin.cons a (Fin.snoc s b)) =
      (A a * wordTensor A m s) * A b := by
  rw [LTI.Transfer.wordTensorCons, LTI.BondContext.wordTensorSnoc, Matrix.mul_assoc]

theorem wordSupportIntersection [DecidableEq d] (A : Tensor d D) (m : ℕ)
    (hmid : Function.Injective (block (wordTensor A m)).mulVecLin)
    (hleft : Function.Injective (LTI.ParentIntersection.leftFlatten A).mulVecLin)
    (f : Word d (m+2) → ℂ) :
    ((∀ a : d, WordSupport A (m+1) (fun x => f (Fin.cons a x))) ∧
      (∀ b : d, WordSupport A (m+1) (fun x => f (Fin.snoc x b)))) ↔
      WordSupport A (m+2) f := by
  classical
  let F : d × Word d m × d → ℂ := fun z => f (Fin.cons z.1 (Fin.snoc z.2.1 z.2.2))
  have hR : (∀ a : d, WordSupport A (m+1) (fun x => f (Fin.cons a x))) ↔
      RightSupport (wordTensor A m) A F := by
    constructor
    · intro h
      choose c hc using h
      refine ⟨c, ?_⟩
      intro a s b
      change f (Fin.cons a (Fin.snoc s b)) = _
      simpa only [LTI.BondContext.wordTensorSnoc] using hc a (Fin.snoc s b)
    · rintro ⟨c,hc⟩ a
      refine ⟨c a, ?_⟩
      intro x
      obtain ⟨⟨b,s⟩,rfl⟩ := (Fin.snocEquiv (fun _ : Fin (m+1) => d)).surjective x
      change f (Fin.cons a (Fin.snoc s b)) = _
      simp only [Fin.snocEquiv_apply, LTI.BondContext.wordTensorSnoc]
      exact hc a s b
  have hL : (∀ b : d, WordSupport A (m+1) (fun x => f (Fin.snoc x b))) ↔
      LeftSupport A (wordTensor A m) F := by
    constructor
    · intro h
      choose c hc using h
      refine ⟨c, ?_⟩
      intro a s b
      change f (Fin.cons a (Fin.snoc s b)) = _
      rw [Fin.cons_snoc_eq_snoc_cons]
      simpa only [LTI.Transfer.wordTensorCons] using hc b (Fin.cons a s)
    · rintro ⟨c,hc⟩ b
      refine ⟨c b, ?_⟩
      intro x
      obtain ⟨⟨a,s⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (m+1) => d)).surjective x
      change f (Fin.snoc (Fin.cons a s) b) = _
      simp only [Fin.consEquiv_apply]
      rw [← Fin.cons_snoc_eq_snoc_cons, LTI.Transfer.wordTensorCons]
      exact hc a s b
  have hT : TripleSupport A (wordTensor A m) A F ↔ WordSupport A (m+2) f := by
    constructor
    · rintro ⟨c,hc⟩
      refine ⟨c, ?_⟩
      intro x
      obtain ⟨⟨a,s,b⟩,rfl⟩ := (tripleWordEquiv (d := d) m).surjective x
      change f (Fin.cons a (Fin.snoc s b)) = _
      change f (Fin.cons a (Fin.snoc s b)) =
        ∑ ab : Pair D, wordTensor A (m+2) (Fin.cons a (Fin.snoc s b)) ab.1 ab.2 * c ab
      rw [tripleWordTensor]
      exact hc a s b
    · rintro ⟨c,hc⟩
      refine ⟨c, ?_⟩
      intro a s b
      change f (Fin.cons a (Fin.snoc s b)) = _
      rw [hc, tripleWordTensor]
  rw [hR,hL,and_comm, LTI.ParentSupport.physicalWindowIntersection A (wordTensor A m) A hmid hleft F, hT]

theorem windowConstraintsIff [DecidableEq d] [Nonempty D] (A : Tensor d D) (k : ℕ)
    (hk : 0 < k) (hinj : ∀ n ≥ k, Function.Injective (block (wordTensor A n)).mulVecLin)
    (n : ℕ) (f : Word d (k+n+1) → ℂ) :
    WindowConstraints A k n f ↔ WordSupport A (k+n+1) f := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change ((∀ a : d, WindowConstraints A k n (fun x => f (Fin.cons a x))) ∧
        (∀ b : d, WindowConstraints A k n (fun x => f (Fin.snoc x b)))) ↔ _
      have h1 : (∀ a : d, WindowConstraints A k n (fun x => f (Fin.cons a x))) ↔
          (∀ a : d, WordSupport A (k+n+1) (fun x => f (Fin.cons a x))) :=
        ⟨fun h a => (ih _).mp (h a),fun h a => (ih _).mpr (h a)⟩
      have h2 : (∀ b : d, WindowConstraints A k n (fun x => f (Fin.snoc x b))) ↔
          (∀ b : d, WordSupport A (k+n+1) (fun x => f (Fin.snoc x b))) :=
        ⟨fun h b => (ih _).mp (h b),fun h b => (ih _).mpr (h b)⟩
      rw [h1,h2]
      exact wordSupportIntersection A (k+n) (hinj (k+n) (by omega))
        (LTI.ParentIntersection.leftFlattenInjective A k hk (hinj k le_rfl)) f

theorem wordSupportRange (A : Tensor d D) (n : ℕ) (f : Word d n → ℂ) :
    WordSupport A n f ↔ ∃ c : Pair D → ℂ, Matrix.mulVec (block (wordTensor A n)) c=f := by
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c, ?_⟩
    funext x
    exact (hc x).symm
  · rintro ⟨c,hc⟩
    refine ⟨c, ?_⟩
    intro x
    exact (congrFun hc x).symm

theorem projectionFixedIff [DecidableEq d] (A : Tensor d D) (n : ℕ)
    (P : Matrix (Word d n) (Word d n) ℂ) (G : Matrix (Pair D) (Word d n) ℂ)
    (hPG : block (wordTensor A n)*G=P)
    (hPW : P*block (wordTensor A n)=block (wordTensor A n))
    (f : Word d n → ℂ) : P.mulVec f=f ↔ WordSupport A n f := by
  rw [wordSupportRange]
  constructor
  · intro h
    refine ⟨G.mulVec f, ?_⟩
    rw [Matrix.mulVec_mulVec,hPG,h]
  · rintro ⟨c,rfl⟩
    rw [Matrix.mulVec_mulVec,hPW]
end LTI.ParentWordSupport

#print axioms LTI.ParentWordSupport.tripleWordTensor
#print axioms LTI.ParentWordSupport.wordSupportIntersection
#print axioms LTI.ParentWordSupport.windowConstraintsIff
#print axioms LTI.ParentWordSupport.wordSupportRange
#print axioms LTI.ParentWordSupport.projectionFixedIff
