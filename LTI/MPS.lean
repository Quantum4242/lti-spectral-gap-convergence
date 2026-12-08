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

end LTI.MPS

#print axioms LTI.MPS.sewingContraction
#print axioms LTI.MPS.contextAnnihilation
#print axioms LTI.MPS.complexResetMass
