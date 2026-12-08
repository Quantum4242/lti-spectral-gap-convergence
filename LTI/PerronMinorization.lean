import Mathlib

/-! Rank-one and Gram-factor minorization for the conjugate-first transfer.
The conversion to positive matrix order and full primitive limit are separate. -/
open scoped BigOperators
namespace LTI.PerronMinorization

variable {D W : Type*} [Fintype D] [Fintype W]

abbrev Mat (X Y : Type*) := Matrix X Y ℂ

noncomputable def mass {X : Type*} [Fintype X] (v : X → ℂ) : ℝ :=
  ∑ x : X, ‖v x‖ ^ 2

def block (A : W → Mat D D) : Mat W (D × D) :=
  Matrix.of fun w ab => A w ab.1 ab.2

def testVector (x y : D → ℂ) : D × D → ℂ :=
  fun ab => y ab.1 * star (x ab.2)

def amplitude (A : W → Mat D D) (w : W) (x y : D → ℂ) : ℂ :=
  ∑ a : D, ∑ b : D, star (y a) * star (A w a b) * x b

theorem testVectorMass (x y : D → ℂ) :
    mass (testVector x y) = mass y * mass x := by
  simp only [mass, testVector, Fintype.sum_prod_type, norm_mul, norm_star,
    mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]

theorem amplitudeBlock (A : W → Mat D D) (w : W) (x y : D → ℂ) :
    amplitude A w x y = star (Matrix.mulVec (block A) (testVector x y) w) := by
  simp only [amplitude, Matrix.mulVec, dotProduct, block, Matrix.of_apply,
    testVector, Fintype.sum_prod_type, star_sum, star_mul, star_star]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem rankOneMinorization (A : W → Mat D D) (l : ℝ)
    (hG : ∀ v, l * mass v ≤ mass (Matrix.mulVec (block A) v))
    (x y : D → ℂ) :
    l * mass x * mass y ≤ ∑ w : W, ‖amplitude A w x y‖ ^ 2 := by
  have h := hG (testVector x y)
  rw [testVectorMass] at h
  have hsum : (∑ w : W, ‖amplitude A w x y‖ ^ 2) =
      mass (Matrix.mulVec (block A) (testVector x y)) := by
    unfold mass
    simp only [amplitudeBlock, norm_star]
  rw [hsum]
  calc
    l * mass x * mass y = l * (mass y * mass x) := by ring
    _ ≤ _ := h

theorem gramMinorization {J : Type*} [Fintype J]
    (A : W → Mat D D) (l : ℝ)
    (hG : ∀ v, l * mass v ≤ mass (Matrix.mulVec (block A) v))
    (B : J → D → ℂ) (y : D → ℂ) :
    l * (∑ j : J, mass (B j)) * mass y ≤
      ∑ j : J, ∑ w : W, ‖amplitude A w (B j) y‖ ^ 2 := by
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_le_sum (fun j _ => rankOneMinorization A l hG (B j) y)

end LTI.PerronMinorization

#print axioms LTI.PerronMinorization.testVectorMass
#print axioms LTI.PerronMinorization.amplitudeBlock
#print axioms LTI.PerronMinorization.rankOneMinorization
#print axioms LTI.PerronMinorization.gramMinorization
