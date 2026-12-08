import LTI.RelativeSelection
import LTI.Transfer
import LTI.MPS
open scoped BigOperators
namespace LTI.BondContext
open LTI.Transfer (Tensor Word wordTensor)
open LTI.MPS (Annihilates blockMatrix)
open LTI.Chain (bond)
variable {d D : Type*} [Fintype d] [Fintype D] [DecidableEq D]
set_option maxHeartbeats 1000000

theorem wordTensorSnoc (A : Tensor d D) (n : ℕ) (x : Word d n) (a : d) :
    wordTensor A (n+1) (Fin.snoc x a) = wordTensor A n x * A a := by
  induction n with
  | zero => simp [wordTensor, Fin.snoc_zero]
  | succ n ih =>
    obtain ⟨⟨b,y⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => d)).surjective x
    change wordTensor A (n+2) (Fin.snoc (Fin.cons b y) a) =
      wordTensor A (n+1) (Fin.cons b y)*A a
    rw [← Fin.cons_snoc_eq_snoc_cons, LTI.Transfer.wordTensorCons,
      LTI.Transfer.wordTensorCons, ih, Matrix.mul_assoc]

theorem wordTensorCast (A : Tensor d D) {n m : ℕ} (h : n=m) (x : Word d m) :
    wordTensor A n (x ∘ Fin.cast h) = wordTensor A m x := by
  subst m
  rfl

theorem wordTensorAppend (A : Tensor d D) (n m : ℕ) (x : Word d n) (y : Word d m) :
    wordTensor A (n+m) (Fin.append x y) = wordTensor A n x * wordTensor A m y := by
  induction n with
  | zero =>
    have h : 0+m=m := Nat.zero_add m
    have he : (Fin.append x y : Word d (0+m)) = y ∘ Fin.cast h := by
      funext i
      have hi : Fin.natAdd 0 (Fin.cast h i)=i := by
        apply Fin.ext
        simp
      calc
        Fin.append x y i = Fin.append x y (Fin.natAdd 0 (Fin.cast h i)) :=
          congrArg (Fin.append x y) hi.symm
        _ = y (Fin.cast h i) := Fin.append_right x y _
    rw [he,wordTensorCast]
    simp [wordTensor]
  | succ n ih =>
    obtain ⟨⟨a,z⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => d)).surjective x
    change wordTensor A ((n+1)+m) (Fin.append (Fin.cons a z) y) =
      wordTensor A (n+1) (Fin.cons a z) * wordTensor A m y
    rw [Fin.append_cons, wordTensorCast, LTI.Transfer.wordTensorCons,
      LTI.Transfer.wordTensorCons, ih, Matrix.mul_assoc]

def twoSiteEquiv : d × d ≃ Word d 2 where
  toFun x := Fin.cons x.1 (fun _ => x.2)
  invFun x := (x 0,x 1)
  left_inv := by rintro ⟨a,b⟩; rfl
  right_inv := by intro x; funext i; fin_cases i <;> rfl

theorem twoSiteTensor (A : Tensor d D) (x : d × d) :
    wordTensor A 2 (twoSiteEquiv x) = A x.1 * A x.2 := by
  simp [twoSiteEquiv,wordTensor]

theorem twoSiteBond (h : Matrix (d × d) (d × d) ℂ) (x y : d × d) :
    bond h 2 0 (twoSiteEquiv x) (twoSiteEquiv y) = h x y := by
  classical
  have ho : ∀ i : Fin 2, i.val ≠ 0 → i.val ≠ 1 → twoSiteEquiv x i = twoSiteEquiv y i := by
    intro i
    fin_cases i <;> simp
  simp only [bond, dif_pos (by decide : 0+1 < (2:ℕ)), if_pos ho]
  rfl

theorem twoSiteAnnihilation (A : Tensor d D) (h : Matrix (d × d) (d × d) ℂ)
    (hh : Annihilates h (fun x : d × d => A x.1 * A x.2)) :
    Annihilates (bond h 2 0) (wordTensor A 2) := by
  intro p a b
  obtain ⟨x,rfl⟩ := twoSiteEquiv.surjective p
  rw [← twoSiteEquiv.sum_comp (fun q => bond h 2 0 (twoSiteEquiv x) q * wordTensor A 2 q a b)]
  simp only [Function.comp_def, twoSiteBond, twoSiteTensor]
  exact hh x a b

theorem consAnnihilation (A : Tensor d D) (h : Matrix (d × d) (d × d) ℂ)
    (n j : ℕ) (hj : j+1 < n) (hz : Annihilates (bond h n j) (wordTensor A n)) :
    Annihilates (bond h (n+1) (j+1)) (wordTensor A (n+1)) := by
  classical
  intro p a b
  let e : d × Word d n ≃ Word d (n+1) := Fin.consEquiv (fun _ => d)
  obtain ⟨⟨s,x⟩,rfl⟩ := e.surjective p
  rw [← e.sum_comp (fun q => bond h (n+1) (j+1) (e (s,x)) q * wordTensor A (n+1) q a b)]
  change (∑ q : d × Word d n, bond h (n+1) (j+1) (Fin.cons s x) (Fin.cons q.1 q.2) *
    wordTensor A (n+1) (Fin.cons q.1 q.2) a b)=0
  simp only [Fintype.sum_prod_type, LTI.RelativeSelection.consBond h n j hj, LTI.Transfer.wordTensorCons]
  rw [Finset.sum_eq_single s]
  · simp only [if_pos rfl]
    simpa only [Matrix.mul_one] using LTI.MPS.contextAnnihilation
      (bond h n j) (wordTensor A n) hz (A s) (1 : Matrix D D ℂ) x a b
  · intro t _ ht
    simp [Ne.symm ht]
  · simp

theorem snocAnnihilation (A : Tensor d D) (h : Matrix (d × d) (d × d) ℂ)
    (n j : ℕ) (hj : j+1 < n) (hz : Annihilates (bond h n j) (wordTensor A n)) :
    Annihilates (bond h (n+1) j) (wordTensor A (n+1)) := by
  classical
  intro p a b
  let e : d × Word d n ≃ Word d (n+1) := Fin.snocEquiv (fun _ => d)
  obtain ⟨⟨s,x⟩,rfl⟩ := e.surjective p
  rw [← e.sum_comp (fun q => bond h (n+1) j (e (s,x)) q * wordTensor A (n+1) q a b)]
  change (∑ q : d × Word d n, bond h (n+1) j (Fin.snoc x s) (Fin.snoc q.2 q.1) *
    wordTensor A (n+1) (Fin.snoc q.2 q.1) a b)=0
  simp only [Fintype.sum_prod_type, LTI.RelativeSelection.snocBond h n j hj, wordTensorSnoc]
  rw [Finset.sum_eq_single s]
  · simp only [if_pos rfl]
    simpa only [Matrix.one_mul] using LTI.MPS.contextAnnihilation
      (bond h n j) (wordTensor A n) hz (1 : Matrix D D ℂ) (A s) x a b
  · intro t _ ht
    simp [Ne.symm ht]
  · simp

theorem wordBondAnnihilation (A : Tensor d D) (h : Matrix (d × d) (d × d) ℂ)
    (hh : Annihilates h (fun x : d × d => A x.1 * A x.2))
    (n j : ℕ) (hj : j+1 < n) : Annihilates (bond h n j) (wordTensor A n) := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero =>
        have hj0 : j=0 := by omega
        subst j
        exact twoSiteAnnihilation A h hh
      | succ n =>
        cases j with
        | zero => exact snocAnnihilation A h (n+2) 0 (by omega) (ih 0 (by omega))
        | succ j => exact consAnnihilation A h (n+2) j (by omega) (ih j (by omega))

theorem annihilatesBlock {P : Type*} [Fintype P] (H : Matrix P P ℂ) (T : Tensor P D)
    (hz : Annihilates H T) : H*blockMatrix T=0 := by
  ext p ab
  change (∑ q : P, H p q * T q ab.1 ab.2)=0
  exact hz p ab.1 ab.2

theorem wordBondKillsBlock (A : Tensor d D) (h : Matrix (d × d) (d × d) ℂ)
    (hh : Annihilates h (fun x : d × d => A x.1 * A x.2))
    (n j : ℕ) (hj : j+1 < n) : bond h n j * blockMatrix (wordTensor A n)=0 :=
  annihilatesBlock _ _ (wordBondAnnihilation A h hh n j hj)

theorem reindexAnnihilation {P Q : Type*} [Fintype P] [Fintype Q]
    (e : P ≃ Q) (H : Matrix Q Q ℂ) (T : Tensor Q D) (hz : Annihilates H T) :
    Annihilates (Matrix.of fun x y : P => H (e x) (e y)) (fun p => T (e p)) := by
  intro p a b
  change (∑ q : P, H (e p) (e q)*T (e q) a b)=0
  rw [e.sum_comp (fun q : Q => H (e p) q*T q a b)]
  exact hz (e p) a b
end LTI.BondContext

#print axioms LTI.BondContext.wordTensorSnoc
#print axioms LTI.BondContext.wordTensorCast
#print axioms LTI.BondContext.wordTensorAppend
#print axioms LTI.BondContext.twoSiteTensor
#print axioms LTI.BondContext.twoSiteBond
#print axioms LTI.BondContext.twoSiteAnnihilation
#print axioms LTI.BondContext.consAnnihilation
#print axioms LTI.BondContext.snocAnnihilation
#print axioms LTI.BondContext.wordBondAnnihilation
#print axioms LTI.BondContext.annihilatesBlock
#print axioms LTI.BondContext.wordBondKillsBlock
#print axioms LTI.BondContext.reindexAnnihilation
