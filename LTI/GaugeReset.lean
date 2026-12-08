import Mathlib
open scoped BigOperators
namespace LTI.GaugeReset
variable {O J V : Type*} [Fintype O] [Fintype J] [Fintype V]

def transform (T : Matrix O O ℂ) (S : Matrix J J ℂ)
    (x : O → J → ℂ) (o : O) (k : J) : ℂ :=
  ∑ a : O, ∑ b : J, T o a * S k b * x a b

def reset (η : V → ℂ) (x : O → J → ℂ) (j : O) (v : V) (k : J) : ℂ :=
  η v * x j k

def outputTransform (U : Matrix V V ℂ) (S : Matrix J J ℂ)
    (y : V → J → ℂ) (v : V) (k : J) : ℂ :=
  ∑ a : V, ∑ b : J, U v a * S k b * y a b

theorem outputReset (U : Matrix V V ℂ) (S : Matrix J J ℂ)
    (η : V → ℂ) (x : O → J → ℂ) (j : O) (v : V) (k : J) :
    outputTransform U S (reset η x j) v k =
      (Matrix.mulVec U η v) * (∑ b : J, S k b * x j b) := by
  unfold outputTransform reset Matrix.mulVec dotProduct
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset J))]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem recoverInnerSlice [DecidableEq O] (T G : Matrix O O ℂ)
    (S : Matrix J J ℂ) (hG : G * T = 1)
    (x : O → J → ℂ) (j : O) (k : J) :
    (∑ o : O, G j o * transform T S x o k) =
      ∑ b : J, S k b * x j b := by
  classical
  calc
    _ = ∑ a : O, ∑ b : J, (G*T) j a * (S k b * x a b) := by
      simp only [transform, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro o _
      ring
    _ = _ := by
      rw [hG]
      simp [Matrix.one_apply, ite_mul]

theorem whitenedResetLinearCombination [DecidableEq O]
    (T G : Matrix O O ℂ) (U : Matrix V V ℂ) (S : Matrix J J ℂ)
    (hG : G*T=1) (η ηraw : V → ℂ) (c : ℂ)
    (hη : ∀ v, Matrix.mulVec U η v = c * ηraw v)
    (x : O → J → ℂ) (j : O) (v : V) (k : J) :
    outputTransform U S (reset η x j) v k =
      c * (∑ o : O, G j o * reset ηraw (transform T S x) o v k) := by
  rw [outputReset, hη v, ← recoverInnerSlice T G S hG x j k]
  unfold reset
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  ring

theorem annihilatedCombination {X : Type*} [Fintype X]
    (H : Matrix X X ℂ) (f : O → X → ℂ) (coeff : O → ℂ)
    (hz : ∀ o, Matrix.mulVec H (f o) = 0) :
    Matrix.mulVec H (fun x => ∑ o : O, coeff o * f o x) = 0 := by
  funext x
  change (∑ y : X, H x y * (∑ o : O, coeff o * f o y)) = 0
  calc
    _ = ∑ o : O, coeff o * (Matrix.mulVec H (f o) x) := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro o _
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = 0 := by simp [hz]
end LTI.GaugeReset

#print axioms LTI.GaugeReset.outputReset
#print axioms LTI.GaugeReset.recoverInnerSlice
#print axioms LTI.GaugeReset.whitenedResetLinearCombination
#print axioms LTI.GaugeReset.annihilatedCombination
