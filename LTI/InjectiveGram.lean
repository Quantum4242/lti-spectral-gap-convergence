import Mathlib
open scoped BigOperators
namespace LTI.InjectiveGram
variable {X Y : Type*} [Fintype X] [Fintype Y]
noncomputable def mass {I : Type*} [Fintype I] (v : I → ℂ) : ℝ :=
  ∑ i : I, ‖v i‖ ^ 2
noncomputable def rowBound (G : Matrix X Y ℂ) (i : X) : ℝ :=
  ∑ j : Y, ‖G i j‖
theorem massNonneg (v : Y → ℂ) : 0 ≤ mass v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem componentBound (v : Y → ℂ) (j : Y) : ‖v j‖ ≤ Real.sqrt (mass v) := by
  have h : ‖v j‖ ^ 2 ≤ mass v :=
    Finset.single_le_sum (f := fun i : Y => ‖v i‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have hs := Real.sq_sqrt (massNonneg v)
  nlinarith [norm_nonneg (v j), Real.sqrt_nonneg (mass v)]
theorem rowActionBound (G : Matrix X Y ℂ) (v : Y → ℂ) (i : X) :
    ‖Matrix.mulVec G v i‖ ≤ rowBound G i * Real.sqrt (mass v) := by
  calc
    ‖Matrix.mulVec G v i‖ ≤ ∑ j : Y, ‖G i j * v j‖ := by
      change ‖∑ j : Y, G i j * v j‖ ≤ _
      exact norm_sum_le _ _
    _ ≤ ∑ j : Y, ‖G i j‖ * Real.sqrt (mass v) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (componentBound v j) (norm_nonneg _)
    _ = _ := by rw [rowBound, Finset.sum_mul]
theorem matrixMassUpper (G : Matrix X Y ℂ) (v : Y → ℂ) :
    mass (Matrix.mulVec G v) ≤ (∑ i : X, (rowBound G i)^2) * mass v := by
  calc
    mass (Matrix.mulVec G v) ≤ ∑ i : X, (rowBound G i)^2 * mass v := by
      change (∑ i : X, ‖Matrix.mulVec G v i‖ ^ 2) ≤ _
      apply Finset.sum_le_sum
      intro i _
      have h := rowActionBound G v i
      have hs := mul_self_le_mul_self (norm_nonneg (Matrix.mulVec G v i)) h
      have hsq : ‖Matrix.mulVec G v i‖ ^ 2 ≤ (rowBound G i * Real.sqrt (mass v))^2 := by
        simpa only [pow_two] using hs
      rw [mul_pow, Real.sq_sqrt (massNonneg v)] at hsq
      exact hsq
    _ = _ := by rw [Finset.sum_mul]
/-- Every injective finite block has a strictly positive Gram mass bound. -/
theorem injectiveMassLower (A : Matrix Y X ℂ)
    (hA : Function.Injective A.mulVecLin) :
    ∃ l : ℝ, 0 < l ∧ ∀ v : X → ℂ,
      l * mass v ≤ mass (Matrix.mulVec A v) := by
  classical
  obtain ⟨G, hG⟩ := A.mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hA)
  let B : Matrix X Y ℂ := LinearMap.toMatrix' G
  let C : ℝ := 1 + ∑ i : X, (rowBound B i)^2
  have hC : 0 < C := by
    have h : 0 ≤ ∑ i : X, (rowBound B i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    dsimp [C]
    linarith
  refine ⟨C⁻¹, inv_pos.mpr hC, ?_⟩
  intro v
  have hback : Matrix.mulVec B (Matrix.mulVec A v) = v := by
    change Matrix.mulVec (LinearMap.toMatrix' G) (Matrix.mulVec A v) = v
    rw [LinearMap.toMatrix'_mulVec]
    change (G.comp A.mulVecLin) v = v
    rw [hG] <;> rfl
  have hb := matrixMassUpper B (Matrix.mulVec A v)
  rw [hback] at hb
  have h : mass v ≤ C * mass (Matrix.mulVec A v) := by
    calc
      mass v ≤ (∑ i : X, (rowBound B i)^2) * mass (Matrix.mulVec A v) := hb
      _ ≤ C * mass (Matrix.mulVec A v) :=
        mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (massNonneg _)
  calc
    C⁻¹ * mass v ≤ C⁻¹ * (C * mass (Matrix.mulVec A v)) :=
      mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hC.le)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hC), one_mul]
end LTI.InjectiveGram
#print axioms LTI.InjectiveGram.massNonneg
#print axioms LTI.InjectiveGram.componentBound
#print axioms LTI.InjectiveGram.rowActionBound
#print axioms LTI.InjectiveGram.matrixMassUpper
#print axioms LTI.InjectiveGram.injectiveMassLower
