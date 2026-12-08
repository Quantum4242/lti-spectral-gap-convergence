import LTI.PerronCompact
import LTI.PerronSeries
import LTI.PerronWeighted

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
open Filter
namespace LTI.PerronExtension
open LTI.PerronCompact
open LTI.PerronSeries (iterate)
variable {D : Type*} [Fintype D] [DecidableEq D]
set_option maxHeartbeats 1000000

noncomputable def gram (X : Mat D) : Mat D := X.conjTranspose * X

theorem gramPositive (X : Mat D) : (gram X).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self X

theorem gramCross (X : Mat D) (c : ℂ) :
    gram (X + c • (1 : Mat D)) - gram (X - c • (1 : Mat D)) =
      (2*c) • X.conjTranspose + (2*star c) • X := by
  simp only [gram, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.add_mul,
    Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem fourGramDecomposition (X : Mat D) :
    X = (1/4 : ℂ) • (gram (X+1) - gram (X-1)) +
      (Complex.I/4) • (gram (X+Complex.I • (1 : Mat D)) -
        gram (X-Complex.I • (1 : Mat D))) := by
  have h := gramCross X 1
  simp only [one_smul, star_one, mul_one] at h
  rw [h, gramCross X Complex.I]
  have hs : star Complex.I = -Complex.I := by simp
  rw [hs]
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination ((X a b - X.conjTranspose a b) / 2) * Complex.I_mul_I

theorem iterateAdd (U : Mat D →ₗ[ℂ] Mat D) (X Y : Mat D) (n : ℕ) :
    iterate U (X+Y) n = iterate U X n + iterate U Y n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterate, ih, map_add]

theorem iterateSub (U : Mat D →ₗ[ℂ] Mat D) (X Y : Mat D) (n : ℕ) :
    iterate U (X-Y) n = iterate U X n - iterate U Y n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterate, ih, map_sub]

theorem iterateSmul (U : Mat D →ₗ[ℂ] Mat D) (X : Mat D) (c : ℂ) (n : ℕ) :
    iterate U (c • X) n = c • iterate U X n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterate, ih, map_smul]

theorem allMatrixLimit (U : Mat D →ₗ[ℂ] Mat D) (R : Mat D)
    (hlim : ∀ X : Mat D, X.PosSemidef →
      ∃ s : ℂ, Tendsto (iterate U X) atTop (𝓝 (s • R))) (X : Mat D) :
    ∃ s : ℂ, Tendsto (iterate U X) atTop (𝓝 (s • R)) := by
  obtain ⟨a,ha⟩ := hlim (gram (X+1)) (gramPositive _)
  obtain ⟨b,hb⟩ := hlim (gram (X-1)) (gramPositive _)
  obtain ⟨c,hc⟩ := hlim (gram (X+Complex.I • (1 : Mat D))) (gramPositive _)
  obtain ⟨d,hd⟩ := hlim (gram (X-Complex.I • (1 : Mat D))) (gramPositive _)
  refine ⟨(1/4 : ℂ)*(a-b)+(Complex.I/4)*(c-d), ?_⟩
  have h := ((ha.sub hb).const_smul (1/4 : ℂ)).add
    ((hc.sub hd).const_smul (Complex.I/4))
  have hfun : (fun n => (1/4 : ℂ) • (iterate U (gram (X+1)) n -
      iterate U (gram (X-1)) n) + (Complex.I/4) •
      (iterate U (gram (X+Complex.I • (1 : Mat D))) n -
        iterate U (gram (X-Complex.I • (1 : Mat D))) n)) = iterate U X := by
    funext n
    rw [← iterateSub, ← iterateSub, ← iterateSmul, ← iterateSmul, ← iterateAdd,
      ← fourGramDecomposition X]
  rw [hfun] at h
  simpa only [← sub_smul, smul_smul, ← add_smul] using h

theorem coefficientUnique (U : Mat D →ₗ[ℂ] Mat D) (R X : Mat D)
    (htR : Matrix.trace R = 1) (a b : ℂ)
    (ha : Tendsto (iterate U X) atTop (𝓝 (a • R)))
    (hb : Tendsto (iterate U X) atTop (𝓝 (b • R))) : a=b := by
  have h := congrArg Matrix.trace (tendsto_nhds_unique ha hb)
  simpa [Matrix.trace_smul, htR, smul_eq_mul] using h

theorem limitFunctional (U : Mat D →ₗ[ℂ] Mat D) (R : Mat D)
    (htR : Matrix.trace R = 1)
    (hlim : ∀ X : Mat D, X.PosSemidef →
      ∃ s : ℂ, Tendsto (iterate U X) atTop (𝓝 (s • R))) :
    ∃ F : Mat D →ₗ[ℂ] ℂ, ∀ X, Tendsto (iterate U X) atTop (𝓝 (F X • R)) := by
  classical
  choose f hf using (allMatrixLimit U R hlim)
  let F : Mat D →ₗ[ℂ] ℂ :=
    { toFun := f
      map_add' := by
        intro X Y
        apply coefficientUnique U R (X+Y) htR _ _ (hf (X+Y))
        have h := (hf X).add (hf Y)
        simpa only [← add_smul, ← iterateAdd U X Y] using h
      map_smul' := by
        intro c X
        apply coefficientUnique U R (c • X) htR _ _ (hf (c • X))
        have h := (hf X).const_smul c
        simpa only [← iterateSmul U X c, smul_smul, smul_eq_mul, RingHom.id_apply] using h }
  exact ⟨F,hf⟩

theorem iterateComm (U : Mat D →ₗ[ℂ] Mat D) (X : Mat D) (n : ℕ) :
    iterate U (U X) n = U (iterate U X n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterate, ih]

theorem iterateAddSteps (U : Mat D →ₗ[ℂ] Mat D) (X : Mat D) (m n : ℕ) :
    iterate U X (m+n) = iterate U (iterate U X m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change U (iterate U X (m+n)) = U (iterate U (iterate U X m) n)
      exact congrArg (fun Z : Mat D => U Z) ih

end LTI.PerronExtension

#print axioms LTI.PerronExtension.gramPositive
#print axioms LTI.PerronExtension.gramCross
#print axioms LTI.PerronExtension.fourGramDecomposition
#print axioms LTI.PerronExtension.iterateAdd
#print axioms LTI.PerronExtension.iterateSub
#print axioms LTI.PerronExtension.iterateSmul
#print axioms LTI.PerronExtension.allMatrixLimit
#print axioms LTI.PerronExtension.coefficientUnique
#print axioms LTI.PerronExtension.limitFunctional
#print axioms LTI.PerronExtension.iterateComm
#print axioms LTI.PerronExtension.iterateAddSteps
