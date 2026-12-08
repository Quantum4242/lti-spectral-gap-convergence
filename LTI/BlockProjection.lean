import LTI.Intertwine
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.BlockProjection
open LTI.Intertwine (squaredMass gramQuadratic)
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
set_option maxHeartbeats 1000000

theorem positiveMass {Z : Type*} [Fintype Z] (v : Z → ℂ) (hv : v ≠ 0) :
    0 < squaredMass v := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    apply hv
    funext i
    exact h i
  have hle : ‖v i‖^2 ≤ squaredMass v :=
    Finset.single_le_sum (f := fun j : Z => ‖v j‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hnorm : 0 < ‖v i‖ := norm_pos_iff.mpr hi
  exact (show 0 < ‖v i‖^2 by positivity).trans_le hle

theorem gramPositiveDefinite (W : Matrix Y X ℂ) (a : ℝ) (ha : 0 < a)
    (hb : ∀ v : X → ℂ, a * squaredMass v ≤ squaredMass (Matrix.mulVec W v)) :
    (W.conjTranspose * W).PosDef := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self W
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨hp.isHermitian, ?_⟩
  intro v hv
  have hr : 0 < (dotProduct (star v) (Matrix.mulVec (W.conjTranspose * W) v)).re := by
    rw [gramQuadratic]
    exact (mul_pos ha (positiveMass v hv)).trans_le (hb v)
  apply lt_of_le_of_ne ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hp).2 v)
  intro hzero
  have h := congrArg Complex.re hzero
  simp at h
  linarith

theorem blockProjection (W : Matrix Y X ℂ) (a : ℝ) (ha : 0 < a)
    (hb : ∀ v : X → ℂ, a * squaredMass v ≤ squaredMass (Matrix.mulVec W v)) :
    ∃ G : Matrix X Y ℂ, ∃ P : Matrix Y Y ℂ,
      G*W=1 ∧ W*G=P ∧ P.conjTranspose=P ∧ P*P=P ∧
      P*W=W ∧ G*P=G ∧ W*G*P=P := by
  let H := W.conjTranspose * W
  have hH : H.PosDef := gramPositiveDefinite W a ha hb
  have hunit : IsUnit H := hH.posSemidef.posDef_iff_isUnit.mp hH
  have hdet : IsUnit H.det := H.isUnit_iff_isUnit_det.mp hunit
  let G : Matrix X Y ℂ := H⁻¹ * W.conjTranspose
  let P : Matrix Y Y ℂ := W * G
  have hGW : G*W=1 := by
    change (H⁻¹ * W.conjTranspose) * W = 1
    rw [Matrix.mul_assoc]
    exact Matrix.nonsing_inv_mul H hdet
  have hPH : P.conjTranspose=P := by
    change (W * (H⁻¹ * W.conjTranspose)).conjTranspose = W * (H⁻¹ * W.conjTranspose)
    have hHerm : H.conjTranspose = H := hH.isHermitian.eq
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_nonsing_inv,
      hHerm, Matrix.mul_assoc]
  have hPP : P*P=P := by
    change (W*G)*(W*G)=W*G
    calc
      _ = W*(G*W)*G := by simp only [Matrix.mul_assoc]
      _ = W*G := by rw [hGW, Matrix.mul_one]
  have hPW : P*W=W := by
    change (W*G)*W=W
    rw [Matrix.mul_assoc,hGW,Matrix.mul_one]
  have hGP : G*P=G := by
    change G*(W*G)=G
    rw [← Matrix.mul_assoc,hGW,Matrix.one_mul]
  exact ⟨G,P,hGW,rfl,hPH,hPP,hPW,hGP,hPP⟩
end LTI.BlockProjection

#print axioms LTI.BlockProjection.positiveMass
#print axioms LTI.BlockProjection.gramPositiveDefinite
#print axioms LTI.BlockProjection.blockProjection
