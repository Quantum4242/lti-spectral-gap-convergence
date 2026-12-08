import Mathlib

open scoped BigOperators
namespace LTI.MPS

variable {D P Q O J V : Type*} [Fintype D] [Fintype P] [Fintype Q]
  [Fintype O] [Fintype J] [Fintype V]

/-- Physical coefficients of an MPS tensor with two virtual indices. -/
abbrev Tensor (P D : Type*) := P → Matrix D D ℂ

/-- Coefficients for concatenation of two physical blocks. -/
def join (U : Tensor P D) (W : Tensor Q D) : Tensor (P × Q) D :=
  fun pq => U pq.1 * W pq.2

/-- Contraction of the reset outer indices through the buffer tensor.
This is the unwhitened coefficient identity at the heart of sewing. -/
theorem sewingContraction (R B L : Matrix D D ℂ) (a c : D) :
    (∑ x : D, ∑ y : D, R a y * B y x * L x c) =
      ((R * B) * L) a c := by
  simp only [Matrix.mul_apply, Finset.sum_mul]

/-- A local interaction annihilates all boundary vectors of a tensor. -/
def Annihilates (h : Matrix P P ℂ) (T : Tensor P D) : Prop :=
  ∀ p : P, ∀ a b : D, (∑ i : P, h p i * T i a b) = 0

/-- Annihilation survives arbitrary virtual contractions on either side.
The surrounding matrices may depend on the exterior physical indices. -/
theorem contextAnnihilation (h : Matrix P P ℂ) (T : Tensor P D)
    (hz : Annihilates h T) (L R : Matrix D D ℂ) (p : P) (a b : D) :
    (∑ i : P, h p i * ((L * T i) * R) a b) = 0 := by
  calc
    (∑ i : P, h p i * ((L * T i) * R) a b) =
        ∑ y : D, ∑ x : D, L a x * (∑ i : P, h p i * T i x y) * R y b := by
      simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by simp [hz p]

/-- Complex virtual reset, including output space larger than the input
outer space (an appended buffer), preserves total squared mass. -/
theorem complexResetMass (ω : V → ℂ) (x : O → J → ℂ)
    (hω : (∑ a : V, ‖ω a‖ ^ 2) = 1) :
    (∑ j : O, ∑ a : V, ∑ b : J, ‖ω a * x j b‖ ^ 2) =
      ∑ j : O, ∑ b : J, ‖x j b‖ ^ 2 := by
  apply Finset.sum_congr rfl
  intro j _
  calc
    (∑ a : V, ∑ b : J, ‖ω a * x j b‖ ^ 2) =
        ∑ a : V, ‖ω a‖ ^ 2 * (∑ b : J, ‖x j b‖ ^ 2) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [norm_mul]
      ring
    _ = _ := by rw [← Finset.sum_mul, hω, one_mul]

section Excitation

/-- Boundary map of a physical block, with two virtual endpoints. -/
def blockMatrix (T : Tensor P D) : Matrix P (D × D) ℂ :=
  Matrix.of fun p ab => T p ab.1 ab.2

/-- Coefficients of the buffer with virtual indices in reversed order,
as required by the periodic trace contraction. -/
def bufferColumn (B : Tensor Q D) (q : Q) : D × D → ℂ :=
  fun ab => B q ab.2 ab.1

/-- The unnormalised periodic MPS is the contraction of the block map
with the reversed buffer coefficients. -/
theorem periodicTraceCoefficient (T : Tensor P D) (B : Tensor Q D)
    (p : P) (q : Q) :
    (Matrix.mulVec (blockMatrix T) (bufferColumn B q)) p = Matrix.trace (T p * B q) := by
  simp [blockMatrix, bufferColumn, Matrix.mulVec, dotProduct, Matrix.trace,
    Matrix.mul_apply, Fintype.sum_prod_type]

/-- Injectivity of the physical block map suffices for a local operator
that replaces all its virtual columns by any prescribed family.
The same operator works for every buffer vector. -/
theorem fixedLocalExcitation
    (T : Tensor P D) (F : Matrix P (D × D) ℂ)
    (hT : Function.Injective (blockMatrix T).mulVecLin) :
    ∃ A : (P → ℂ) →ₗ[ℂ] (P → ℂ),
      ∀ x : D × D → ℂ, A ((blockMatrix T).mulVecLin x) = F.mulVecLin x := by
  let V := (blockMatrix T).mulVecLin
  have hv : LinearMap.ker V = ⊥ := LinearMap.ker_eq_bot.mpr hT
  obtain ⟨G, hG⟩ := V.exists_leftInverse_of_injective hv
  refine ⟨F.mulVecLin.comp G, ?_⟩
  intro x
  have hgx : G (V x) = x := by
    change (G.comp V) x = x
    rw [hG]
    rfl
  change F.mulVecLin (G (V x)) = F.mulVecLin x
  rw [hgx]

/-- A single local excitation realizes the entire family of prescribed
coefficients for every finite buffer space and every buffer tensor. -/
theorem bufferedLocalExcitation
    (T : Tensor P D) (F : Matrix P (D × D) ℂ)
    (hT : Function.Injective (blockMatrix T).mulVecLin) :
    ∃ A : (P → ℂ) →ₗ[ℂ] (P → ℂ),
      ∀ (Q' : Type) [Fintype Q'] (B : Tensor Q' D) (q : Q'),
        A (fun p => Matrix.trace (T p * B q)) =
          F.mulVecLin (bufferColumn B q) := by
  obtain ⟨A, hA⟩ := fixedLocalExcitation T F hT
  refine ⟨A, ?_⟩
  intro Q' _ B q
  have h : (fun p => Matrix.trace (T p * B q)) =
      (blockMatrix T).mulVecLin (bufferColumn B q) := by
    funext p
    exact (periodicTraceCoefficient T B p q).symm
  rw [h]
  exact hA (bufferColumn B q)

end Excitation

end LTI.MPS

#print axioms LTI.MPS.sewingContraction
#print axioms LTI.MPS.contextAnnihilation
#print axioms LTI.MPS.complexResetMass

#print axioms LTI.MPS.periodicTraceCoefficient
#print axioms LTI.MPS.fixedLocalExcitation
#print axioms LTI.MPS.bufferedLocalExcitation
