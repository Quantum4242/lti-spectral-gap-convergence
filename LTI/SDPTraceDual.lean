import LTI.SDPCone

/-! Real trace representation and positive self-duality. -/
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.SDPTraceDual
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Mat (I : Type*) := Matrix I I ℂ
open LTI.Kraus (energy)
set_option maxHeartbeats 1000000

noncomputable def traceRepresenter (f : Mat I →ₗ[ℝ] ℝ) : Mat I :=
  Matrix.of fun i j => (f (Matrix.single j i 1) : ℂ) - (f (Matrix.single j i Complex.I) : ℂ)*Complex.I

theorem singleRealImag (i j : I) (z : ℂ) :
    Matrix.single i j z = z.re • Matrix.single i j (1 : ℂ) + z.im • Matrix.single i j Complex.I := by
  ext a b
  by_cases ha : i=a <;> by_cases hb : j=b
  · subst a; subst b
    simp [Matrix.single_apply, Complex.real_smul, Complex.re_add_im]
  · simp [Matrix.single_apply,ha,hb,Ne.symm hb]
  · simp [Matrix.single_apply,ha,hb,Ne.symm ha]
  · simp [Matrix.single_apply,ha,hb,Ne.symm ha,Ne.symm hb]

theorem traceRepresenterEntry (f : Mat I →ₗ[ℝ] ℝ) (i j : I) (z : ℂ) :
    f (Matrix.single i j z) = ((traceRepresenter f) j i * z).re := by
  rw [singleRealImag,map_add,map_smul,map_smul]
  simp [traceRepresenter,Matrix.of_apply,Complex.mul_re,Complex.mul_im,smul_eq_mul]
  <;> ring

theorem realTraceRepresentation (f : Mat I →ₗ[ℝ] ℝ) (A : Mat I) :
    f A = energy (traceRepresenter f) A := by
  calc
    f A = ∑ i : I, ∑ j : I, f (Matrix.single i j (A i j)) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single A]
      simp only [map_sum]
    _ = ∑ i : I, ∑ j : I, ((traceRepresenter f) j i * A i j).re := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_congr rfl (fun j _ => traceRepresenterEntry f i j (A i j))
    _ = energy (traceRepresenter f) A := by
      unfold energy
      simp only [Matrix.trace, Matrix.mul_apply]
      change (∑ i : I, ∑ j : I, Complex.reLm (traceRepresenter f j i * A i j)) =
        Complex.reLm (∑ i : I, ∑ j : I, traceRepresenter f i j * A j i)
      simp only [map_sum]
      exact Finset.sum_comm

noncomputable def hermPart (R : Mat I) : Mat I := (1/2 : ℂ) • (R+R.conjTranspose)

theorem hermPartHermitian (R : Mat I) : (hermPart R).IsHermitian := by
  change (hermPart R).conjTranspose=hermPart R
  simp [hermPart,Matrix.conjTranspose_smul, Matrix.conjTranspose_add, add_comm]

theorem traceAdjointPair (R H : Mat I) (hH : H.IsHermitian) :
    Matrix.trace (R.conjTranspose*H) = star (Matrix.trace (R*H)) := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hH.eq]
  exact Matrix.trace_mul_comm _ _

theorem hermPartSamePairing (R H : Mat I) (hH : H.IsHermitian) :
    energy (hermPart R) H=energy R H := by
  unfold energy hermPart
  rw [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add,
    traceAdjointPair R H hH]
  simp [smul_eq_mul,Complex.mul_re]
  <;> ring

theorem rankOnePairing (R : Mat I) (v : I → ℂ) :
    energy R (Matrix.vecMulVec v (star v)) = (dotProduct (star v) (Matrix.mulVec R v)).re := by
  unfold energy
  apply congrArg Complex.re
  simp only [Matrix.trace,Matrix.mul_apply,Matrix.vecMulVec_apply,Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change R i j * Matrix.vecMulVec v (star v) j i = star v i * (R i j * v j)
  rw [Matrix.vecMulVec_apply]
  ring

theorem positiveTraceRepresenter (f : Mat I →ₗ[ℝ] ℝ)
    (hf : ∀ P : Mat I, P.PosSemidef → 0≤f P) :
    (hermPart (traceRepresenter f)).PosSemidef := by
  let R := hermPart (traceRepresenter f)
  have hR : R.IsHermitian := hermPartHermitian _
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨hR,?_⟩
  intro v
  let P := Matrix.vecMulVec v (star v)
  have hP : P.PosSemidef := Matrix.posSemidef_vecMulVec_self_star v
  have h := hf P hP
  rw [realTraceRepresentation f P, ← hermPartSamePairing (traceRepresenter f) P hP.isHermitian,
    rankOnePairing] at h
  exact Complex.nonneg_iff.mpr ⟨h,(hR.im_star_dotProduct_mulVec_self v).symm⟩

theorem hermitianTraceRepresentation (f : Mat I →ₗ[ℝ] ℝ) (H : Mat I) (hH : H.IsHermitian) :
    f H = energy (hermPart (traceRepresenter f)) H := by
  rw [hermPartSamePairing _ _ hH]
  exact realTraceRepresentation f H

theorem positiveMatrixSeparator (S : Submodule ℝ (Mat I))
    (ht : ∀ A∈S, LTI.SDPCone.tr A=0) (hh : ∀ A∈S, A.IsHermitian)
    (B : Mat I) (hB : B.IsHermitian) (hb : B∉LTI.SDPCone.conePlus S) :
    ∃ R : Mat I, R.PosSemidef ∧ energy R B < 0 ∧ (∀ A∈S, energy R A=0) := by
  obtain ⟨f,hf,hp,hs⟩ := LTI.SDPCone.coneSeparator S ht B hb
  let F := f.toLinearMap
  let R := hermPart (traceRepresenter F)
  have hR : R.PosSemidef := positiveTraceRepresenter F hp
  refine ⟨R,hR,?_,?_⟩
  · change energy (hermPart (traceRepresenter F)) B < 0
    rw [← hermitianTraceRepresentation F B hB]
    exact hf
  · intro A hA
    change energy (hermPart (traceRepresenter F)) A=0
    rw [← hermitianTraceRepresentation F A (hh A hA)]
    exact hs A hA
end LTI.SDPTraceDual

#print axioms LTI.SDPTraceDual.singleRealImag
#print axioms LTI.SDPTraceDual.traceRepresenterEntry
#print axioms LTI.SDPTraceDual.realTraceRepresentation
#print axioms LTI.SDPTraceDual.hermPartHermitian
#print axioms LTI.SDPTraceDual.traceAdjointPair
#print axioms LTI.SDPTraceDual.hermPartSamePairing
#print axioms LTI.SDPTraceDual.rankOnePairing
#print axioms LTI.SDPTraceDual.positiveTraceRepresenter
#print axioms LTI.SDPTraceDual.hermitianTraceRepresentation
#print axioms LTI.SDPTraceDual.positiveMatrixSeparator
