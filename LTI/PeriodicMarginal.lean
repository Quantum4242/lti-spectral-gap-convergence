import LTI.Transfer
import LTI.PerronTransferBridge
import LTI.PerronExtension
import LTI.PerronCompact

/-! Fixed-block reduced density and normalization of the periodic trace
state. Explicit reversed virtual indices avoid transpose ambiguities. -/
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Filter
namespace LTI.PeriodicMarginal
open LTI.Transfer (Tensor Pair block transfer concat wordTensor)
open LTI.PerronTransferBridge (endpointCoefficient)
open LTI.PerronSeries (iterate)
variable {D d P Q : Type*} [Fintype D] [DecidableEq D] [Fintype d]
  [Fintype P] [Fintype Q]
set_option maxHeartbeats 1000000

def periodicAmplitude (A : Tensor P D) (B : Tensor Q D) : Matrix P Q ℂ :=
  Matrix.of fun p q => Matrix.trace (A p * B q)

def reverseBuffer (B : Tensor Q D) : Matrix (Pair D) Q ℂ :=
  Matrix.of fun ab q => B q ab.2 ab.1

def bufferKernel (G : Matrix (Pair D) (Pair D) ℂ) : Matrix (Pair D) (Pair D) ℂ :=
  Matrix.of fun ab cd => G (cd.2,cd.1) (ab.2,ab.1)

def marginal (A : Tensor P D) (B : Tensor Q D) : Matrix P P ℂ :=
  periodicAmplitude A B * (periodicAmplitude A B).conjTranspose

theorem amplitudeFactor (A : Tensor P D) (B : Tensor Q D) :
    periodicAmplitude A B = block A * reverseBuffer B := by
  ext p q
  simp [periodicAmplitude, reverseBuffer, block, Matrix.trace, Matrix.mul_apply,
    Fintype.sum_prod_type]

theorem reversedGram (B : Tensor Q D) :
    reverseBuffer B * (reverseBuffer B).conjTranspose =
      bufferKernel ((block B).conjTranspose * block B) := by
  ext ab cd
  simp only [reverseBuffer, bufferKernel, block, Matrix.of_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro q _
  ring

theorem marginalFactor (A : Tensor P D) (B : Tensor Q D) :
    marginal A B = block A * bufferKernel ((block B).conjTranspose * block B) *
      (block A).conjTranspose := by
  unfold marginal
  rw [amplitudeFactor, Matrix.conjTranspose_mul, ← reversedGram]
  simp only [Matrix.mul_assoc]

theorem marginalPositive (A : Tensor P D) (B : Tensor Q D) :
    (marginal A B).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

theorem marginalLimit {Qn : ℕ → Type*} [∀ n, Fintype (Qn n)]
    (A : Tensor P D) (B : (n : ℕ) → Tensor (Qn n) D)
    (G : Matrix (Pair D) (Pair D) ℂ)
    (hG : Tendsto (fun n => (block (B n)).conjTranspose * block (B n)) atTop (𝓝 G)) :
    Tendsto (fun n => marginal A (B n)) atTop
      (𝓝 (block A * bufferKernel G * (block A).conjTranspose)) := by
  have hc : Continuous (fun E : Matrix (Pair D) (Pair D) ℂ =>
      block A * bufferKernel E * (block A).conjTranspose) := by
    apply continuous_pi
    intro p
    apply continuous_pi
    intro q
    simp only [bufferKernel, Matrix.mul_apply, Matrix.of_apply]
    fun_prop
  have h := (hc.tendsto G).comp hG
  change Tendsto (fun n => block A * bufferKernel ((block (B n)).conjTranspose * block (B n)) *
    (block A).conjTranspose) atTop (𝓝 (block A * bufferKernel G * (block A).conjTranspose)) at h
  simpa only [marginalFactor] using h

theorem transferTrace (A : Tensor P D) :
    Matrix.trace (transfer A) = ∑ p : P, star (Matrix.trace (A p)) * Matrix.trace (A p) := by
  simp only [Matrix.trace, transfer, Matrix.of_apply, Fintype.sum_prod_type,
    star_sum, Finset.sum_mul, Finset.mul_sum]
  calc
    (∑ a : D, ∑ c : D, ∑ p : P, star (A p a a) * A p c c) =
      ∑ a : D, ∑ p : P, ∑ c : D, star (A p a a) * A p c c := by
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
      rfl

theorem marginalTrace (A : Tensor P D) (B : Tensor Q D) :
    Matrix.trace (marginal A B) = Matrix.trace (transfer A * transfer B) := by
  rw [← LTI.Transfer.transferConcat, transferTrace]
  simp only [marginal, periodicAmplitude, Matrix.trace, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, concat, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  change Matrix.trace (A p * B q) * star (Matrix.trace (A p * B q)) =
    star (Matrix.trace (A p * B q)) * Matrix.trace (A p * B q)
  exact mul_comm _ _

theorem fixedCoefficient (U : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ)
    (R : Matrix D D ℂ) (F : Matrix D D ℂ →ₗ[ℂ] ℂ)
    (hR : U R = R) (htr : Matrix.trace R = 1)
    (hlim : Tendsto (iterate U R) atTop (𝓝 (F R • R))) : F R = 1 := by
  have hfix (n : ℕ) : iterate U R n = R := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [iterate, ih, hR]
  have hc : Tendsto (iterate U R) atTop (𝓝 R) := by
    rw [show iterate U R = fun _ => R from funext hfix]
    exact tendsto_const_nhds
  have h := congrArg Matrix.trace (tendsto_nhds_unique hlim hc)
  simpa [Matrix.trace_smul, htr, smul_eq_mul] using h

theorem rankOneTrace (R : Matrix D D ℂ) (F : Matrix D D ℂ →ₗ[ℂ] ℂ) :
    Matrix.trace (Matrix.of fun (ac : Pair D) (bd : Pair D) =>
      R ac.1 ac.2 * endpointCoefficient F bd.1 bd.2) = F R := by
  have hR : R = ∑ a : D, ∑ c : D, R a c • Matrix.single a c (1 : ℂ) := by
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
    exact Matrix.matrix_eq_sum_single R
  conv_rhs => rw [hR]
  simp only [Matrix.trace, Matrix.of_apply, Fintype.sum_prod_type, endpointCoefficient,
    map_sum, map_smul, smul_eq_mul, Matrix.diag_apply]

theorem traceNormLimit (A : Tensor d D) (R Q₀ : Matrix D D ℂ)
    (hlim : Tendsto (fun n : ℕ => (transfer A)^n) atTop
      (𝓝 (Matrix.of fun (ac : Pair D) (bd : Pair D) => R ac.1 ac.2 * Q₀ bd.1 bd.2)))
    (htr : Matrix.trace (Matrix.of fun (ac : Pair D) (bd : Pair D) =>
      R ac.1 ac.2 * Q₀ bd.1 bd.2) = 1) :
    Tendsto (fun n : ℕ => ∑ p : LTI.Transfer.Word d n,
      star (Matrix.trace (wordTensor A n p)) * Matrix.trace (wordTensor A n p))
      atTop (𝓝 (1 : ℂ)) := by
  have h := (LTI.PerronCompact.traceContinuous.tendsto _).comp hlim
  change Tendsto (fun n : ℕ => Matrix.trace ((transfer A)^n)) atTop _ at h
  rw [htr] at h
  simpa only [← LTI.Transfer.transferWordPower A, transferTrace] using h
end LTI.PeriodicMarginal

#print axioms LTI.PeriodicMarginal.amplitudeFactor
#print axioms LTI.PeriodicMarginal.reversedGram
#print axioms LTI.PeriodicMarginal.marginalFactor
#print axioms LTI.PeriodicMarginal.marginalPositive
#print axioms LTI.PeriodicMarginal.marginalLimit
#print axioms LTI.PeriodicMarginal.transferTrace
#print axioms LTI.PeriodicMarginal.marginalTrace
#print axioms LTI.PeriodicMarginal.fixedCoefficient
#print axioms LTI.PeriodicMarginal.rankOneTrace
#print axioms LTI.PeriodicMarginal.traceNormLimit
