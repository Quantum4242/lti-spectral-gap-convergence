import LTI.PeriodicMarginal
import LTI.BondContext
import LTI.ParentWordSupport
import LTI.Chain

/-! Identify the infinite density family of the normalized trace MPS. -/
open Filter
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.PhysicalGroundIdentification
open LTI.Transfer (Tensor Pair wordTensor block transfer)
open LTI.Chain (Word Op CenteredFamily centerTrace InfiniteFF Positive expectation)
open LTI.PeriodicMarginal (marginal periodicAmplitude bufferKernel)
variable {d D : Type*} [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
set_option maxHeartbeats 3000000

theorem rotateCollarTrace (A : Tensor d D) (l r : ℕ) (a b : d)
    (x : Word d l) (q : Word d r) :
    Matrix.trace (wordTensor A (l+2) (Fin.cons a (Fin.snoc x b))*wordTensor A r q) =
    Matrix.trace (wordTensor A l x * wordTensor A (r+2) (Fin.cons b (Fin.snoc q a))) := by
  rw [LTI.ParentWordSupport.tripleWordTensor,LTI.ParentWordSupport.tripleWordTensor]
  calc
    _ = Matrix.trace (A a * (wordTensor A l x * (A b * wordTensor A r q))) := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((wordTensor A l x * (A b * wordTensor A r q))*A a) :=
      Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

theorem finiteCenterConsistency (A : Tensor d D) (m r : ℕ) :
    centerTrace m (marginal (wordTensor A (2*(m+1)+1)) (wordTensor A r)) =
      marginal (wordTensor A (2*m+1)) (wordTensor A (r+2)) := by
  classical
  ext x y
  let e : d × Word d r × d ≃ Word d (r+2) := LTI.ParentWordSupport.tripleWordEquiv r
  change (∑ a : d, ∑ b : d,
      marginal (wordTensor A (2*(m+1)+1)) (wordTensor A r)
        (Fin.cons a (Fin.snoc x b)) (Fin.cons a (Fin.snoc y b))) = _
  simp only [marginal,Matrix.mul_apply,Matrix.conjTranspose_apply,periodicAmplitude,Matrix.of_apply]
  rw [← e.sum_comp (fun z : Word d (r+2) =>
    Matrix.trace (wordTensor A (2*m+1) x * wordTensor A (r+2) z) *
    star (Matrix.trace (wordTensor A (2*m+1) y * wordTensor A (r+2) z)))]
  simp only [Fintype.sum_prod_type]
  change (∑ a : d, ∑ b : d, ∑ q : Word d r,
    Matrix.trace (wordTensor A ((2*m+1)+2) (Fin.cons a (Fin.snoc x b))*wordTensor A r q) *
    star (Matrix.trace (wordTensor A ((2*m+1)+2) (Fin.cons a (Fin.snoc y b))*wordTensor A r q))) =
    ∑ b : d, ∑ q : Word d r, ∑ a : d,
      Matrix.trace (wordTensor A (2*m+1) x*wordTensor A (r+2) (Fin.cons b (Fin.snoc q a))) *
      star (Matrix.trace (wordTensor A (2*m+1) y*wordTensor A (r+2) (Fin.cons b (Fin.snoc q a))))
  simp only [rotateCollarTrace]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  exact Finset.sum_comm

def limitDensity (A : Tensor d D) (G : Matrix (Pair D) (Pair D) ℂ) (l : ℕ) : Op d l :=
  block (wordTensor A l) * bufferKernel G * (block (wordTensor A l)).conjTranspose

theorem limitDensityConvergence (A : Tensor d D) (G : Matrix (Pair D) (Pair D) ℂ)
    (hG : Tendsto (fun r : ℕ => (block (wordTensor A r)).conjTranspose * block (wordTensor A r))
      atTop (𝓝 G)) (l : ℕ) :
    Tendsto (fun r : ℕ => marginal (wordTensor A l) (wordTensor A r)) atTop
      (𝓝 (limitDensity A G l)) :=
  LTI.PeriodicMarginal.marginalLimit (wordTensor A l) (wordTensor A) G hG

theorem limitDensityPositive (A : Tensor d D) (G : Matrix (Pair D) (Pair D) ℂ)
    (hG : Tendsto (fun r : ℕ => (block (wordTensor A r)).conjTranspose * block (wordTensor A r))
      atTop (𝓝 G)) (l : ℕ) : (limitDensity A G l).PosSemidef := by
  apply Matrix.posSemidef_is_closed.mem_of_tendsto (limitDensityConvergence A G hG l)
  exact Eventually.of_forall (fun r => LTI.PeriodicMarginal.marginalPositive (wordTensor A l) (wordTensor A r))

theorem shiftAtTop (l : ℕ) : Tendsto (fun r : ℕ => l+r) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop b] with r hr
  omega

theorem limitDensityTrace (A : Tensor d D) (G : Matrix (Pair D) (Pair D) ℂ)
    (hG : Tendsto (fun r : ℕ => (block (wordTensor A r)).conjTranspose * block (wordTensor A r))
      atTop (𝓝 G))
    (ht : Tendsto (fun n : ℕ => Matrix.trace ((transfer A)^n)) atTop (𝓝 (1:ℂ))) (l : ℕ) :
    Matrix.trace (limitDensity A G l)=1 := by
  have h1 := (LTI.PerronCompact.traceContinuous.tendsto (limitDensity A G l)).comp
    (limitDensityConvergence A G hG l)
  have h2 := ht.comp (shiftAtTop l)
  have h3 : Tendsto (fun r : ℕ => Matrix.trace (marginal (wordTensor A l) (wordTensor A r)))
      atTop (𝓝 (1:ℂ)) := by
    apply h2.congr'
    exact Eventually.of_forall (fun r => by
      change Matrix.trace ((transfer A)^(l+r)) = Matrix.trace (marginal (wordTensor A l) (wordTensor A r))
      rw [LTI.PeriodicMarginal.marginalTrace,LTI.Transfer.transferWordPower,LTI.Transfer.transferWordPower,pow_add])
  exact tendsto_nhds_unique h1 h3

theorem centerContinuous (m : ℕ) : Continuous (fun R : Op d (2*(m+1)+1) => centerTrace m R) := by
  apply continuous_pi
  intro x
  apply continuous_pi
  intro y
  simp only [centerTrace,Matrix.of_apply]
  fun_prop

theorem limitDensityConsistent (A : Tensor d D) (G : Matrix (Pair D) (Pair D) ℂ)
    (hG : Tendsto (fun r : ℕ => (block (wordTensor A r)).conjTranspose * block (wordTensor A r))
      atTop (𝓝 G)) (m : ℕ) :
    centerTrace m (limitDensity A G (2*(m+1)+1)) = limitDensity A G (2*m+1) := by
  have h1 := ((centerContinuous (d := d) m).tendsto _).comp (limitDensityConvergence A G hG (2*(m+1)+1))
  have h2 := (limitDensityConvergence A G hG (2*m+1)).comp (shiftAtTop 2)
  have h3 : Tendsto (fun r : ℕ => centerTrace m (marginal (wordTensor A (2*(m+1)+1)) (wordTensor A r)))
      atTop (𝓝 (limitDensity A G (2*m+1))) := by
    apply h2.congr'
    exact Eventually.of_forall (fun r => by
      change marginal (wordTensor A (2*m+1)) (wordTensor A (2+r)) = centerTrace m (marginal (wordTensor A (2*(m+1)+1)) (wordTensor A r))
      rw [Nat.add_comm 2 r,finiteCenterConsistency])
  exact tendsto_nhds_unique h1 h3

theorem limitDensityKilled (A : Tensor d D) (G : Matrix (Pair D) (Pair D) ℂ)
    (l : ℕ) (H : Op d l) (hH : H.IsHermitian)
    (hz : H*block (wordTensor A l)=0) :
    H*limitDensity A G l=0 ∧ limitDensity A G l*H=0 := by
  have hright : (block (wordTensor A l)).conjTranspose*H=0 := by
    have he := congrArg Matrix.conjTranspose hz
    simpa only [Matrix.conjTranspose_mul,hH.eq,Matrix.conjTranspose_zero] using he
  constructor
  · unfold limitDensity
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hz,Matrix.zero_mul,Matrix.zero_mul]
  · unfold limitDensity
    rw [Matrix.mul_assoc,Matrix.mul_assoc,hright,Matrix.mul_zero,Matrix.mul_zero]

theorem limitDensityBondKilled (A : Tensor d D) (G : Matrix (Pair D) (Pair D) ℂ)
    (h : Matrix (d × d) (d × d) ℂ)
    (hh : LTI.MPS.Annihilates h (fun x : d × d => A x.1*A x.2))
    (hp : ∀ l j, j+1<l → (LTI.Chain.bond h l j).PosSemidef)
    (l j : ℕ) (hj : j+1<l) :
    expectation (limitDensity A G l) (LTI.Chain.bond h l j)=0 := by
  have hz := LTI.BondContext.wordBondKillsBlock A h hh l j hj
  have hzero := (limitDensityKilled A G l _ (hp l j hj).isHermitian hz).2
  rw [LTI.Chain.expectationTrace,hzero,Matrix.trace_zero,Complex.zero_re]

theorem actualGroundFamily (A : Tensor d D) (G : Matrix (Pair D) (Pair D) ℂ)
    (hG : Tendsto (fun r : ℕ => (block (wordTensor A r)).conjTranspose * block (wordTensor A r))
      atTop (𝓝 G))
    (ht : Tendsto (fun n : ℕ => Matrix.trace ((transfer A)^n)) atTop (𝓝 (1:ℂ)))
    (h : Matrix (d × d) (d × d) ℂ)
    (hh : LTI.MPS.Annihilates h (fun x : d × d => A x.1*A x.2))
    (hp : ∀ l j, j+1<l → (LTI.Chain.bond h l j).PosSemidef) :
    InfiniteFF h (fun m => limitDensity A G (2*m+1)) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro m
    exact ⟨(LTI.Chain.positiveIffPSD _).mpr (limitDensityPositive A G hG _),limitDensityTrace A G hG ht _⟩
  · exact limitDensityConsistent A G hG
  · intro m j hj
    exact limitDensityBondKilled A G h hh hp _ j hj

theorem identifyGroundMarginal (A : Tensor d D) (G : Matrix (Pair D) (Pair D) ℂ)
    (hG : Tendsto (fun r : ℕ => (block (wordTensor A r)).conjTranspose * block (wordTensor A r))
      atTop (𝓝 G))
    (ht : Tendsto (fun n : ℕ => Matrix.trace ((transfer A)^n)) atTop (𝓝 (1:ℂ)))
    (h : Matrix (d × d) (d × d) ℂ)
    (hh : LTI.MPS.Annihilates h (fun x : d × d => A x.1*A x.2))
    (hp : ∀ l j, j+1<l → (LTI.Chain.bond h l j).PosSemidef)
    (omega : CenteredFamily d) (hu : ∀ F : CenteredFamily d, InfiniteFF h F → F=omega) (m : ℕ) :
    Tendsto (fun r : ℕ => marginal (wordTensor A (2*m+1)) (wordTensor A r)) atTop (𝓝 (omega m)) := by
  have he := congrFun (hu _ (actualGroundFamily A G hG ht h hh hp)) m
  change limitDensity A G (2*m+1) = omega m at he
  rw [← he]
  exact limitDensityConvergence A G hG _

theorem groundParentDefectZero (A : Tensor d D) (G : Matrix (Pair D) (Pair D) ℂ)
    (l : ℕ) (P : Op d l) (hP : P.IsHermitian)
    (hPW : P*block (wordTensor A l)=block (wordTensor A l)) :
    expectation (limitDensity A G l) (1-P)=0 := by
  have hH : (1-P).IsHermitian := by
    change (1-P).conjTranspose=1-P
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hP.eq]
  have hz : (1-P)*block (wordTensor A l)=0 := by rw [Matrix.sub_mul,Matrix.one_mul,hPW,sub_self]
  rw [LTI.Chain.expectationTrace,(limitDensityKilled A G l (1-P) hH hz).2,Matrix.trace_zero,Complex.zero_re]
end LTI.PhysicalGroundIdentification

#print axioms LTI.PhysicalGroundIdentification.rotateCollarTrace
#print axioms LTI.PhysicalGroundIdentification.finiteCenterConsistency
#print axioms LTI.PhysicalGroundIdentification.limitDensityConvergence
#print axioms LTI.PhysicalGroundIdentification.limitDensityPositive
#print axioms LTI.PhysicalGroundIdentification.shiftAtTop
#print axioms LTI.PhysicalGroundIdentification.limitDensityTrace
#print axioms LTI.PhysicalGroundIdentification.centerContinuous
#print axioms LTI.PhysicalGroundIdentification.limitDensityConsistent
#print axioms LTI.PhysicalGroundIdentification.limitDensityKilled
#print axioms LTI.PhysicalGroundIdentification.limitDensityBondKilled
#print axioms LTI.PhysicalGroundIdentification.actualGroundFamily
#print axioms LTI.PhysicalGroundIdentification.identifyGroundMarginal
#print axioms LTI.PhysicalGroundIdentification.groundParentDefectZero
