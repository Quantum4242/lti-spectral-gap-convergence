import LTI.ParentWordSupport
import LTI.Chain
import LTI.Intertwine

/-! Actual unweighted sliding parent Hamiltonian on the finite word space. -/
open scoped BigOperators ComplexOrder MatrixOrder
namespace LTI.ParentHamiltonian
open LTI.Chain (Op Word traceFirst traceLast LocallyTI liftAlong reduceAlong)
open LTI.ParentWordSupport (WordSupport WindowConstraints)
variable {d D : Type*} [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
set_option maxHeartbeats 1000000

def liftFirst {n : ℕ} (H : Op d n) : Op d (n+1) :=
  liftAlong (Fin.consEquiv (fun _ : Fin (n+1) => d)) H

def liftLast {n : ℕ} (H : Op d n) : Op d (n+1) :=
  liftAlong (Fin.snocEquiv (fun _ : Fin (n+1) => d)) H

theorem liftAction {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X]
    (e : X × Y ≃ Z) (H : Matrix Y Y ℂ) (v : Z → ℂ) (x : X) (y : Y) :
    Matrix.mulVec (liftAlong e H) v (e (x,y)) =
      Matrix.mulVec H (fun z => v (e (x,z))) y := by
  classical
  change (∑ z : Z, (if (e.symm (e (x,y))).1=(e.symm z).1 then
    H (e.symm (e (x,y))).2 (e.symm z).2 else 0)*v z)=_
  rw [← e.sum_comp (fun z : Z => (if (e.symm (e (x,y))).1=(e.symm z).1 then
    H (e.symm (e (x,y))).2 (e.symm z).2 else 0)*v z)]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · simp [Matrix.mulVec,dotProduct]
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

theorem liftZeroIff {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X]
    (e : X × Y ≃ Z) (H : Matrix Y Y ℂ) (v : Z → ℂ) :
    Matrix.mulVec (liftAlong e H) v=0 ↔ ∀ x : X, Matrix.mulVec H (fun y => v (e (x,y)))=0 := by
  constructor
  · intro h x
    funext y
    rw [← liftAction e H v x y,h]
    rfl
  · intro h
    funext z
    obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective z
    rw [liftAction e H v x y,h x]
    rfl

theorem liftFirstLast {n : ℕ} (H : Op d n) :
    liftFirst (liftLast H)=liftLast (liftFirst H) := by
  ext x y
  let e : d × Word d n × d ≃ Word d (n+2) := LTI.ParentWordSupport.tripleWordEquiv n
  obtain ⟨⟨a,s,b⟩,rfl⟩ := e.surjective x
  obtain ⟨⟨c,t,f⟩,rfl⟩ := e.surjective y
  change liftFirst (liftLast H) (Fin.cons a (Fin.snoc s b)) (Fin.cons c (Fin.snoc t f)) =
    liftLast (liftFirst H) (Fin.cons a (Fin.snoc s b)) (Fin.cons c (Fin.snoc t f))
  have h₁ : liftFirst (liftLast H) (Fin.cons a (Fin.snoc s b)) (Fin.cons c (Fin.snoc t f)) =
      (if a=c then (if b=f then H s t else 0) else 0) := by
    simp [liftFirst,liftLast,liftAlong]
  have ha : (Fin.cons a (Fin.snoc s b) : Word d (n+2)) = Fin.snoc (Fin.cons a s) b :=
    Fin.cons_snoc_eq_snoc_cons a s b
  have hc : (Fin.cons c (Fin.snoc t f) : Word d (n+2)) = Fin.snoc (Fin.cons c t) f :=
    Fin.cons_snoc_eq_snoc_cons c t f
  have h₂ : liftLast (liftFirst H) (Fin.snoc (Fin.cons a s) b) (Fin.snoc (Fin.cons c t) f) =
      (if b=f then (if a=c then H s t else 0) else 0) := by
    simp [liftFirst,liftLast,liftAlong]
  calc
    _ = (if a=c then (if b=f then H s t else 0) else 0) := h₁
    _ = (if b=f then (if a=c then H s t else 0) else 0) := by
      by_cases h : a=c <;> by_cases h' : b=f <;> simp [h,h']
    _ = liftLast (liftFirst H) (Fin.snoc (Fin.cons a s) b) (Fin.snoc (Fin.cons c t) f) := h₂.symm
    _ = _ := congrArg₂ (liftLast (liftFirst H)) ha.symm hc.symm

def parentTerm {k : ℕ} (q : Op d (k+1)) : (n j : ℕ) → Op d (k+n+1)
  | 0, 0 => q
  | 0, _+1 => 0
  | n+1, 0 => liftLast (parentTerm q n 0)
  | n+1, j+1 => liftFirst (parentTerm q n j)

theorem parentTermSnoc {k : ℕ} (q : Op d (k+1)) (n j : ℕ) (hj : j ≤ n) :
    parentTerm q (n+1) j=liftLast (parentTerm q n j) := by
  induction n generalizing j with
  | zero =>
    have h : j=0 := by omega
    subst j
    rfl
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j =>
      change liftFirst (parentTerm q (n+1) j) = liftLast (liftFirst (parentTerm q n j))
      rw [ih j (by omega),liftFirstLast]

theorem allParentKernels {k : ℕ} (A : LTI.Transfer.Tensor d D)
    (q : Op d (k+1)) (hq : ∀ v : Word d (k+1) → ℂ, q.mulVec v=0 ↔ WordSupport A (k+1) v)
    (n : ℕ) (f : Word d (k+n+1) → ℂ) :
    (∀ j ≤ n, (parentTerm q n j).mulVec f=0) ↔ WindowConstraints A k n f := by
  induction n with
  | zero =>
    change (∀ j≤0, (parentTerm q 0 j).mulVec f=0) ↔ WordSupport A (k+1) f
    constructor
    · intro h
      exact (hq f).mp (h 0 le_rfl)
    · intro h j hj
      have h' : j=0 := by omega
      subst j
      exact (hq f).mpr h
  | succ n ih =>
    change (∀ j ≤ n+1, (parentTerm q (n+1) j).mulVec f=0) ↔
      (∀ a : d, WindowConstraints A k n (fun x => f (Fin.cons a x))) ∧
      (∀ b : d, WindowConstraints A k n (fun x => f (Fin.snoc x b)))
    constructor
    · intro h
      constructor
      · intro a
        apply (ih _).mp
        intro j hj
        have h' := h (j+1) (by omega)
        change Matrix.mulVec (liftFirst (parentTerm q n j)) f=0 at h'
        exact ((liftZeroIff (Fin.consEquiv (fun _ : Fin (k+n+2) => d)) _ f).mp h') a
      · intro b
        apply (ih _).mp
        intro j hj
        have h' := h j (by omega)
        rw [parentTermSnoc q n j hj] at h'
        exact ((liftZeroIff (Fin.snocEquiv (fun _ : Fin (k+n+2) => d)) _ f).mp h') b
    · rintro ⟨hfirst,hlast⟩ j hj
      cases j with
      | zero =>
        change Matrix.mulVec (liftLast (parentTerm q n 0)) f=0
        apply (liftZeroIff (Fin.snocEquiv (fun _ : Fin (k+n+2) => d)) _ f).mpr
        intro b
        exact ((ih _).mpr (hlast b)) 0 (by omega)
      | succ j =>
        change Matrix.mulVec (liftFirst (parentTerm q n j)) f=0
        apply (liftZeroIff (Fin.consEquiv (fun _ : Fin (k+n+2) => d)) _ f).mpr
        intro a
        exact ((ih _).mpr (hfirst a)) j (by omega)

noncomputable def parentHamiltonian {k : ℕ} (q : Op d (k+1)) (n : ℕ) : Op d (k+n+1) :=
  ∑ j : Fin (n+1), parentTerm q n j.val

theorem parentHamiltonianKernel [Nonempty D] {k : ℕ} (A : LTI.Transfer.Tensor d D)
    (hk : 0 < k) (hinj : ∀ n ≥ k, Function.Injective (LTI.Transfer.block (LTI.Transfer.wordTensor A n)).mulVecLin)
    (q : Op d (k+1)) (hq : ∀ v : Word d (k+1) → ℂ, q.mulVec v=0 ↔ WordSupport A (k+1) v)
    (n : ℕ) (hp : ∀ j : Fin (n+1), (parentTerm q n j.val).PosSemidef)
    (f : Word d (k+n+1) → ℂ) :
    (parentHamiltonian q n).mulVec f=0 ↔ WordSupport A (k+n+1) f := by
  rw [← LTI.ParentWordSupport.windowConstraintsIff A k hk hinj n f,
    ← allParentKernels A q hq n f]
  unfold parentHamiltonian
  rw [LTI.ParentSupport.positiveSumKernel (fun j : Fin (n+1) => parentTerm q n j.val) hp]
  exact ⟨fun h j hj => h ⟨j,by omega⟩,fun h j => h j.val (by omega)⟩
end LTI.ParentHamiltonian

#print axioms LTI.ParentHamiltonian.liftAction
#print axioms LTI.ParentHamiltonian.liftZeroIff
#print axioms LTI.ParentHamiltonian.liftFirstLast
#print axioms LTI.ParentHamiltonian.parentTermSnoc
#print axioms LTI.ParentHamiltonian.allParentKernels
#print axioms LTI.ParentHamiltonian.parentHamiltonianKernel
