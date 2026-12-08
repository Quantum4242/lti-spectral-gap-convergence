import Mathlib

/-! Exact finite MPS transfer/Gram identities, in conjugate-first transfer
coordinates (a,c),(b,d). The primitive transfer limit is not assumed or
proved by this module. -/
open scoped BigOperators
namespace LTI.Transfer

variable {d D P Q : Type*} [Fintype d] [Fintype D] [Fintype P] [Fintype Q]

abbrev Tensor (P D : Type*) := P → Matrix D D ℂ
abbrev Pair (D : Type*) := D × D

def concat (A : Tensor P D) (B : Tensor Q D) : Tensor (P × Q) D :=
  fun pq => A pq.1 * B pq.2

def block (A : Tensor P D) : Matrix P (Pair D) ℂ :=
  Matrix.of fun p ab => A p ab.1 ab.2

def transfer (A : Tensor P D) : Matrix (Pair D) (Pair D) ℂ :=
  Matrix.of fun ac bd => ∑ p : P, star (A p ac.1 bd.1) * A p ac.2 bd.2

def reshuffle (E : Matrix (Pair D) (Pair D) ℂ) : Matrix (Pair D) (Pair D) ℂ :=
  Matrix.of fun ab cd => E (ab.1,cd.1) (ab.2,cd.2)

theorem gramReshuffle (A : Tensor P D) :
    (block A).conjTranspose * block A = reshuffle (transfer A) := by
  ext ab cd
  simp [block, transfer, reshuffle, Matrix.mul_apply]

theorem fourSumFactor (f : P → D → D → ℂ) (g : Q → D → D → ℂ) :
    (∑ p : P, ∑ q : Q, ∑ u : D, ∑ v : D, f p u v * g q u v) =
      ∑ u : D, ∑ v : D, (∑ p : P, f p u v) * (∑ q : Q, g q u v) := by
  classical
  calc
    _ = ∑ p : P, ∑ u : D, ∑ v : D, ∑ q : Q, f p u v * g q u v := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
    _ = ∑ u : D, ∑ p : P, ∑ v : D, ∑ q : Q, f p u v * g q u v :=
      Finset.sum_comm
    _ = ∑ u : D, ∑ v : D, ∑ p : P, ∑ q : Q, f p u v * g q u v := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]

theorem transferConcat (A : Tensor P D) (B : Tensor Q D) :
    transfer (concat A B) = transfer A * transfer B := by
  classical
  ext ac bd
  have hterm (p : P) (q : Q) :
      star ((A p * B q) ac.1 bd.1) * (A p * B q) ac.2 bd.2 =
        ∑ u : D, ∑ v : D,
          (star (A p ac.1 u) * A p ac.2 v) *
          (star (B q u bd.1) * B q v bd.2) := by
    simp only [Matrix.mul_apply, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    ring
  calc
    transfer (concat A B) ac bd =
        ∑ p : P, ∑ q : Q,
          star ((A p * B q) ac.1 bd.1) * (A p * B q) ac.2 bd.2 := by
      simp only [transfer, concat, Matrix.of_apply, Fintype.sum_prod_type]
    _ = ∑ p : P, ∑ q : Q, ∑ u : D, ∑ v : D,
          (star (A p ac.1 u) * A p ac.2 v) *
          (star (B q u bd.1) * B q v bd.2) := by
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      exact hterm p q
    _ = ∑ u : D, ∑ v : D,
          (∑ p : P, star (A p ac.1 u) * A p ac.2 v) *
          (∑ q : Q, star (B q u bd.1) * B q v bd.2) :=
      fourSumFactor (fun p u v => star (A p ac.1 u) * A p ac.2 v)
        (fun q u v => star (B q u bd.1) * B q v bd.2)
    _ = (transfer A * transfer B) ac bd := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, transfer, Matrix.of_apply]

theorem transferReindex (e : Q ≃ P) (A : Tensor P D) :
    transfer (fun q : Q => A (e q)) = transfer A := by
  ext ac bd
  exact e.sum_comp (fun p => star (A p ac.1 bd.1) * A p ac.2 bd.2)

abbrev Word (d : Type*) (n : ℕ) := Fin n → d

def wordTensor [DecidableEq D] (A : Tensor d D) : (n : ℕ) → Tensor (Word d n) D
  | 0, _ => 1
  | n+1, x => A (x 0) * wordTensor A n (fun i => x i.succ)

theorem wordTensorCons [DecidableEq D] (A : Tensor d D) (n : ℕ)
    (a : d) (x : Word d n) :
    wordTensor A (n+1) (Fin.cons a x) = A a * wordTensor A n x := by
  simp [wordTensor]

theorem transferEmpty [DecidableEq D] (A : Tensor d D) :
    transfer (wordTensor A 0) = (1 : Matrix (Pair D) (Pair D) ℂ) := by
  classical
  ext ac bd
  rcases ac with ⟨a,c⟩
  rcases bd with ⟨b,e⟩
  by_cases h₁ : a = b <;> by_cases h₂ : c = e <;>
    simp [transfer, wordTensor, Matrix.one_apply, Prod.mk.injEq, h₁, h₂]

theorem transferWordSucc [DecidableEq D] (A : Tensor d D) (n : ℕ) :
    transfer (wordTensor A (n+1)) = transfer A * transfer (wordTensor A n) := by
  let e : d × Word d n ≃ Word d (n+1) := Fin.consEquiv (fun _ => d)
  have h : (fun pq : d × Word d n => wordTensor A (n+1) (e pq)) =
      concat A (wordTensor A n) := by
    funext pq
    exact wordTensorCons A n pq.1 pq.2
  rw [← transferReindex e (wordTensor A (n+1)), h, transferConcat]

theorem transferWordPower [DecidableEq D] (A : Tensor d D) (n : ℕ) :
    transfer (wordTensor A n) = (transfer A)^n := by
  induction n with
  | zero => simpa using transferEmpty A
  | succ n ih => rw [transferWordSucc, ih, pow_succ']

theorem wordGramPower [DecidableEq D] (A : Tensor d D) (n : ℕ) :
    (block (wordTensor A n)).conjTranspose * block (wordTensor A n) =
      reshuffle ((transfer A)^n) := by
  rw [gramReshuffle, transferWordPower]

/-- The reshuffling of a rank-one transfer limit is an endpoint product. -/
def endpointProduct (L R : Matrix D D ℂ) : Matrix (Pair D) (Pair D) ℂ :=
  Matrix.of fun ab cd => L ab.1 cd.1 * R ab.2 cd.2

theorem reshuffleRankOne (L R : Matrix D D ℂ) :
    reshuffle (Matrix.of fun (ac : Pair D) (bd : Pair D) => L ac.1 ac.2 * R bd.1 bd.2) =
      endpointProduct L R := by
  rfl

theorem endpointProductMul (A B C E : Matrix D D ℂ) :
    endpointProduct A B * endpointProduct C E = endpointProduct (A*C) (B*E) := by
  ext ab cd
  simp only [endpointProduct, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem endpointProductAdjoint (A B : Matrix D D ℂ) :
    (endpointProduct A B).conjTranspose = endpointProduct A.conjTranspose B.conjTranspose := by
  ext ab cd
  simp [endpointProduct, star_mul, mul_comm]

theorem endpointProductOne [DecidableEq D] :
    endpointProduct (1 : Matrix D D ℂ) 1 = (1 : Matrix (Pair D) (Pair D) ℂ) := by
  ext ab cd
  rcases ab with ⟨a,b⟩
  rcases cd with ⟨c,e⟩
  by_cases h₁ : a = c <;> by_cases h₂ : b = e <;>
    simp [endpointProduct, Matrix.one_apply, Prod.mk.injEq, h₁, h₂]

theorem whitenProduct [DecidableEq D] (L R TL TR : Matrix D D ℂ)
    (hL : TL.conjTranspose * L * TL = 1)
    (hR : TR.conjTranspose * R * TR = 1) :
    (endpointProduct TL TR).conjTranspose * endpointProduct L R * endpointProduct TL TR = 1 := by
  rw [endpointProductAdjoint, endpointProductMul, endpointProductMul, hL, hR,
    endpointProductOne]

section Limit
open Filter
open scoped Topology

theorem whitenReshuffleContinuous (T : Matrix (Pair D) (Pair D) ℂ) :
    Continuous (fun E : Matrix (Pair D) (Pair D) ℂ =>
      T.conjTranspose * reshuffle E * T) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [Matrix.mul_apply, reshuffle, Matrix.of_apply]
  fun_prop

/-- Conditional on the primitive transfer limit and endpoint whiteners. -/
theorem whitenedGramLimit [DecidableEq D] (A : Tensor d D)
    (L R TL TR : Matrix D D ℂ)
    (hL : TL.conjTranspose * L * TL = 1)
    (hR : TR.conjTranspose * R * TR = 1)
    (hlim : Tendsto (fun n : ℕ => (transfer A)^n) atTop
      (𝓝 (Matrix.of fun (ac : Pair D) (bd : Pair D) => L ac.1 ac.2 * R bd.1 bd.2))) :
    Tendsto (fun n : ℕ =>
      (endpointProduct TL TR).conjTranspose *
        ((block (wordTensor A n)).conjTranspose * block (wordTensor A n)) *
        endpointProduct TL TR) atTop (𝓝 (1 : Matrix (Pair D) (Pair D) ℂ)) := by
  let T := endpointProduct TL TR
  have hh := ((whitenReshuffleContinuous T).tendsto _).comp hlim
  simpa only [Function.comp_def, reshuffleRankOne, T, whitenProduct L R TL TR hL hR,
    wordGramPower] using hh

end Limit

end LTI.Transfer

#print axioms LTI.Transfer.gramReshuffle
#print axioms LTI.Transfer.fourSumFactor
#print axioms LTI.Transfer.transferConcat
#print axioms LTI.Transfer.transferReindex
#print axioms LTI.Transfer.wordTensorCons
#print axioms LTI.Transfer.transferEmpty
#print axioms LTI.Transfer.transferWordSucc
#print axioms LTI.Transfer.transferWordPower
#print axioms LTI.Transfer.wordGramPower

#print axioms LTI.Transfer.reshuffleRankOne
#print axioms LTI.Transfer.endpointProductMul
#print axioms LTI.Transfer.endpointProductAdjoint
#print axioms LTI.Transfer.endpointProductOne
#print axioms LTI.Transfer.whitenProduct
#print axioms LTI.Transfer.whitenReshuffleContinuous
#print axioms LTI.Transfer.whitenedGramLimit
