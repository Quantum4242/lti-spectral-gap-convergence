import LTI.Transfer
import LTI.PerronMinorization
import LTI.PerronSeries
open scoped BigOperators Topology
open Filter
namespace LTI.PerronTransferBridge
open LTI.PerronSeries (iterate)
variable {D W : Type*} [Fintype D] [DecidableEq D] [Fintype W]
abbrev Mat (X Y : Type*) := Matrix X Y ℂ
set_option maxHeartbeats 1000000

def vec (X : Mat D D) : D × D → ℂ := fun ac => X ac.1 ac.2

theorem vecCP (A : W → Mat D D) (X : Mat D D) :
    vec (LTI.PerronMinorization.cpLinear A X) =
      Matrix.mulVec (LTI.Transfer.transfer A) (vec X) := by
  funext ac
  exact LTI.PerronMinorization.cpTransferAction A X ac.1 ac.2

theorem vecScaledCP (A : W → Mat D D) (a : ℂ) (X : Mat D D) :
    vec ((a • LTI.PerronMinorization.cpLinear A) X) =
      Matrix.mulVec (a • LTI.Transfer.transfer A) (vec X) := by
  rw [LinearMap.smul_apply, Matrix.smul_mulVec, ← vecCP]
  rfl

theorem vecIterateCP (A : W → Mat D D) (a : ℂ) (X : Mat D D) (n : ℕ) :
    vec (iterate (a • LTI.PerronMinorization.cpLinear A) X n) =
      Matrix.mulVec ((a • LTI.Transfer.transfer A)^n) (vec X) := by
  induction n with
  | zero => simp [iterate, Matrix.one_mulVec]
  | succ n ih =>
      change vec ((a • LTI.PerronMinorization.cpLinear A)
        (iterate (a • LTI.PerronMinorization.cpLinear A) X n)) = _
      rw [vecScaledCP, ih, Matrix.mulVec_mulVec, pow_succ']

theorem vecSingle (b d : D) :
    vec (Matrix.single b d (1 : ℂ)) = Pi.single (b,d) 1 := by
  funext ac
  rcases ac with ⟨i,j⟩
  by_cases h₁ : b = i <;> by_cases h₂ : d = j <;>
    simp [vec, Matrix.single_apply, Pi.single_apply, Prod.mk.injEq, h₁, h₂, eq_comm]

def endpointCoefficient (F : Mat D D →ₗ[ℂ] ℂ) : Mat D D :=
  Matrix.of fun b d => F (Matrix.single b d 1)

theorem transferEntryFromCP (A : W → Mat D D) (a : ℂ) (n : ℕ) (i j : D × D) :
    ((a • LTI.Transfer.transfer A)^n) i j =
      iterate (a • LTI.PerronMinorization.cpLinear A) (Matrix.single j.1 j.2 1) n i.1 i.2 := by
  have h := congrFun (vecIterateCP A a (Matrix.single j.1 j.2 1) n) i
  rw [vecSingle, Matrix.mulVec_single_one, Matrix.col_apply] at h
  exact h.symm

theorem transferRankOneLimit (A : W → Mat D D) (a : ℂ) (R : Mat D D)
    (F : Mat D D →ₗ[ℂ] ℂ)
    (hlim : ∀ X : Mat D D, Tendsto
      (iterate (a • LTI.PerronMinorization.cpLinear A) X) atTop (𝓝 (F X • R))) :
    Tendsto (fun n : ℕ => (a • LTI.Transfer.transfer A)^n) atTop
      (𝓝 (Matrix.of fun (ac : D × D) (bd : D × D) => R ac.1 ac.2 * endpointCoefficient F bd.1 bd.2)) := by
  apply tendsto_pi_nhds.mpr
  intro ac
  apply tendsto_pi_nhds.mpr
  intro bd
  have h := ((continuous_apply ac.2).comp (continuous_apply ac.1)).tendsto
    (F (Matrix.single bd.1 bd.2 1) • R)
  have ht := h.comp (hlim (Matrix.single bd.1 bd.2 1))
  change Tendsto (fun n : ℕ =>
    iterate (a • LTI.PerronMinorization.cpLinear A) (Matrix.single bd.1 bd.2 1) n ac.1 ac.2)
    atTop (𝓝 ((F (Matrix.single bd.1 bd.2 1) • R) ac.1 ac.2)) at ht
  simpa only [transferEntryFromCP, endpointCoefficient, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul, mul_comm] using ht

theorem rescaleTransfer (A : W → Mat D D) (s : ℝ) :
    LTI.Transfer.transfer (fun w => (s : ℂ) • A w) =
      ((s^2 : ℝ) : ℂ) • LTI.Transfer.transfer A := by
  have hs : star (s : ℂ) = (s : ℂ) := by simp
  ext ac bd
  simp only [LTI.Transfer.transfer, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, star_mul, hs, Finset.mul_sum, Complex.ofReal_pow]
  apply Finset.sum_congr rfl
  intro w _
  ring

theorem normalizedWordGramLimit (A : W → Mat D D) (μ : ℝ) (hμ : 0 < μ)
    (R TL TR : Mat D D) (F : Mat D D →ₗ[ℂ] ℂ)
    (hL : TL.conjTranspose * R * TL = 1)
    (hR : TR.conjTranspose * endpointCoefficient F * TR = 1)
    (hlim : ∀ X : Mat D D, Tendsto
      (iterate (((μ⁻¹ : ℝ) : ℂ) • LTI.PerronMinorization.cpLinear A) X)
        atTop (𝓝 (F X • R))) :
    let A' : W → Mat D D := fun w => ((Real.sqrt μ⁻¹ : ℝ) : ℂ) • A w
    let T := LTI.Transfer.endpointProduct TL TR
    Tendsto (fun n : ℕ => T.conjTranspose *
      ((LTI.Transfer.block (LTI.Transfer.wordTensor A' n)).conjTranspose *
        LTI.Transfer.block (LTI.Transfer.wordTensor A' n)) * T)
      atTop (𝓝 (1 : Mat (D × D) (D × D))) := by
  dsimp only
  let A' : W → Mat D D := fun w => ((Real.sqrt μ⁻¹ : ℝ) : ℂ) • A w
  have hs : LTI.Transfer.transfer A' = ((μ⁻¹ : ℝ) : ℂ) • LTI.Transfer.transfer A := by
    change LTI.Transfer.transfer (fun w => ((Real.sqrt μ⁻¹ : ℝ) : ℂ) • A w) = _
    rw [rescaleTransfer, Real.sq_sqrt (inv_nonneg.mpr hμ.le)]
  apply LTI.Transfer.whitenedGramLimit A' R (endpointCoefficient F) TL TR hL hR
  simpa only [hs] using transferRankOneLimit A ((μ⁻¹ : ℝ) : ℂ) R F hlim

end LTI.PerronTransferBridge

#print axioms LTI.PerronTransferBridge.vecCP
#print axioms LTI.PerronTransferBridge.vecScaledCP
#print axioms LTI.PerronTransferBridge.vecIterateCP
#print axioms LTI.PerronTransferBridge.vecSingle
#print axioms LTI.PerronTransferBridge.transferEntryFromCP
#print axioms LTI.PerronTransferBridge.transferRankOneLimit
#print axioms LTI.PerronTransferBridge.rescaleTransfer
#print axioms LTI.PerronTransferBridge.normalizedWordGramLimit
