import LTI.Chain
import LTI.LocalMoment
import LTI.BufferedExcitation
import LTI.PeriodicMarginal
import LTI.SewingEnergyAssembly
import LTI.FiniteCorrelation
import LTI.SewingLimit
import LTI.InjectiveGram
import LTI.BlockProjection

/-! Fixed finite rank decomposition of sewn density matrices and
the local variational principle. -/
open Filter
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.LocalExcitationAssembly
open LTI.Kraus (energy channel)
open LTI.PeriodicMarginal (periodicAmplitude marginal)
open LTI.LocalMoment (pairing pairingNonneg centeredVariance)
variable {X Y J P Q D : Type*} [Fintype X] [Fintype Y] [Fintype J]
  [Fintype P] [Fintype Q] [Fintype D] [DecidableEq X] [DecidableEq Y]
  [DecidableEq P] [DecidableEq Q] [DecidableEq D]
abbrev Mat (I K : Type*) := Matrix I K ℂ
set_option maxHeartbeats 1000000

theorem densityColumns (rho : Mat X X) (hrho : rho.PosSemidef) :
    ∃ R : Mat X X, rho = R*R.conjTranspose := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hrho.nonneg
  rw [Matrix.star_eq_conjTranspose] at hB
  refine ⟨B.conjTranspose, ?_⟩
  rw [Matrix.conjTranspose_conjTranspose]
  exact hB

def column (R : Mat Y X) (i : X) : Y → ℂ := fun y => R y i

theorem gramColumns (R : Mat Y X) :
    R*R.conjTranspose = ∑ i : X, Matrix.vecMulVec (column R i) (star (column R i)) := by
  ext y z
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, column, Pi.star_apply]

theorem channelColumns (K : J → Mat Y X) (rho : Mat X X) (R : Mat X X)
    (hR : rho = R*R.conjTranspose) :
    channel K rho = ∑ j : J, ∑ i : X,
      Matrix.vecMulVec (column (K j*R) i) (star (column (K j*R) i)) := by
  unfold channel
  apply Finset.sum_congr rfl
  intro j _
  rw [← gramColumns, Matrix.conjTranspose_mul,hR]
  simp only [Matrix.mul_assoc]

theorem columnMul (A : Mat Y X) (R : Mat X X) (i : X) :
    column (A*R) i = A.mulVec (column R i) := rfl

def reshape (v : P × Q → ℂ) : Mat P Q := Matrix.of fun p q => v (p,q)

theorem reduceRankOne (v : P × Q → ℂ) :
    LTI.Chain.reduceAlong (Equiv.prodComm Q P)
      (Matrix.vecMulVec v (star v)) = reshape v * (reshape v).conjTranspose := by
  ext p p'
  simp only [LTI.Chain.reduceAlong, Matrix.of_apply, Matrix.vecMulVec_apply,
    Matrix.mul_apply,Matrix.conjTranspose_apply,reshape,Equiv.prodComm_apply,Pi.star_apply,Prod.swap]

theorem reshapeLocal (A : Mat P P) (U : LTI.Transfer.Tensor P D)
    (B : LTI.Transfer.Tensor Q D) (v : P × Q → ℂ)
    (hv : ∀ p q, v (p,q) = A.mulVec (fun x => Matrix.trace (U x * B q)) p) :
    reshape v = A * periodicAmplitude U B := by
  ext p q
  exact hv p q

theorem localExcitationDensity (A : Mat P P) (U : LTI.Transfer.Tensor P D)
    (B : LTI.Transfer.Tensor Q D) (v : P × Q → ℂ)
    (hv : ∀ p q, v (p,q) = A.mulVec (fun x => Matrix.trace (U x * B q)) p) :
    LTI.Chain.reduceAlong (Equiv.prodComm Q P)
      (Matrix.vecMulVec v (star v)) = A * marginal U B * A.conjTranspose := by
  rw [reduceRankOne,reshapeLocal A U B v hv, Matrix.conjTranspose_mul]
  unfold marginal
  simp only [Matrix.mul_assoc]

theorem excitationEnergy (rho A H : Mat P P) :
    energy (A*rho*A.conjTranspose) H = energy rho (A.conjTranspose*H*A) := by
  unfold energy
  apply congrArg Complex.re
  calc
    Matrix.trace ((A*rho*A.conjTranspose)*H) = Matrix.trace (A*(rho*(A.conjTranspose*H))) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((rho*(A.conjTranspose*H))*A) := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

theorem localExcitationEnergy (A H : Mat P P) (U : LTI.Transfer.Tensor P D)
    (B : LTI.Transfer.Tensor Q D) (v : P × Q → ℂ)
    (hv : ∀ p q, v (p,q) = A.mulVec (fun x => Matrix.trace (U x * B q)) p) :
    energy (Matrix.vecMulVec v (star v)) (LTI.Chain.liftAlong (Equiv.prodComm Q P) H) =
      energy (marginal U B) (A.conjTranspose*H*A) := by
  unfold energy
  rw [LTI.Chain.liftAlongTrace,localExcitationDensity A U B v hv]
  exact excitationEnergy _ A H

theorem channelLocalEnergy (K : J → Mat (P × Q) X) (rho R : Mat X X)
    (hR : rho=R*R.conjTranspose) (U : LTI.Transfer.Tensor P D)
    (B : LTI.Transfer.Tensor Q D) (A : J → X → Mat P P)
    (hA : ∀ j i p q, column (K j*R) i (p,q)=
      (A j i).mulVec (fun x => Matrix.trace (U x*B q)) p) (H : Mat P P) :
    energy (channel K rho) (LTI.Chain.liftAlong (Equiv.prodComm Q P) H) =
      ∑ j : J, ∑ i : X, energy (marginal U B) ((A j i).conjTranspose*H*(A j i)) := by
  rw [channelColumns K rho R hR]
  unfold energy
  simp only [Matrix.sum_mul,Matrix.trace_sum]
  change Complex.reLm (∑ j : J, ∑ i : X, Matrix.trace
    (Matrix.vecMulVec (column (K j*R) i) (star (column (K j*R) i)) *
      LTI.Chain.liftAlong (Equiv.prodComm Q P) H)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact localExcitationEnergy (A j i) H U B _ (hA j i)

theorem energyContinuous (H : Mat P P) : Continuous (fun rho : Mat P P => energy rho H) := by
  unfold energy
  exact Complex.continuous_re.comp (LTI.PerronCompact.traceContinuous.comp (continuous_id.mul continuous_const))

theorem excitationSumLimit {Qn : ℕ → Type*} [∀ n, Fintype (Qn n)]
    (U : LTI.Transfer.Tensor P D) (B : (n : ℕ) → LTI.Transfer.Tensor (Qn n) D)
    (rho : Mat P P) (hlim : Tendsto (fun n => marginal U (B n)) atTop (𝓝 rho))
    (A : J → X → Mat P P) (H : Mat P P) :
    Tendsto (fun n => ∑ j : J, ∑ i : X,
      energy (marginal U (B n)) ((A j i).conjTranspose*H*(A j i))) atTop
      (𝓝 (∑ j : J, ∑ i : X, energy rho ((A j i).conjTranspose*H*(A j i)))) := by
  have hc : Continuous (fun R : Mat P P => ∑ j : J, ∑ i : X,
      energy R ((A j i).conjTranspose*H*(A j i))) := by
    have hs (j : J) : Continuous (fun R : Mat P P =>
        ∑ i : X, energy R ((A j i).conjTranspose*H*(A j i))) := by
      classical
      generalize (Finset.univ : Finset X) = S
      induction S using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using (continuous_const : Continuous (fun _ : Mat P P => (0 : ℝ)))
      | insert i S hi ih =>
        simp only [Finset.sum_insert hi]
        exact (energyContinuous _).add ih
    classical
    generalize (Finset.univ : Finset J) = S
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (continuous_const : Continuous (fun _ : Mat P P => (0 : ℝ)))
    | insert j S hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hs j).add ih
  exact (hc.tendsto rho).comp hlim

noncomputable def variance (rho A : Mat P P) : ℝ :=
  energy rho (A.conjTranspose*A) - ‖Matrix.trace (rho*A)‖^2

theorem varianceNonneg (rho A : Mat P P) (hrho : rho.PosSemidef) (ht : Matrix.trace rho=1) :
    0 ≤ variance rho A := by
  unfold variance
  rw [← centeredVariance rho A hrho.isHermitian ht]
  exact pairingNonneg _ _ hrho

theorem localInfRayleigh {W : Type*} (E V : W → ℝ) (g : ℝ)
    (hd : g=sInf {x : ℝ | ∃ w : W, 0 < V w ∧ x=E w/V w})
    (hE : ∀ w, 0 ≤ E w) (hV : ∀ w, 0 ≤ V w) (w : W) :
    g*V w ≤ E w := by
  by_cases hz : V w=0
  · rw [hz,mul_zero]
    exact hE w
  · have hv : 0 < V w := lt_of_le_of_ne (hV w) (Ne.symm hz)
    have hb : BddBelow {x : ℝ | ∃ w : W, 0 < V w ∧ x=E w/V w} := by
      refine ⟨0,?_⟩
      rintro x ⟨w,hw,rfl⟩
      exact div_nonneg (hE w) hw.le
    rw [hd]
    apply (le_div_iff₀ hv).mp
    exact csInf_le hb ⟨w,hv,rfl⟩

theorem excitationSumRayleigh (rho H C : Mat P P) (A : J → X → Mat P P)
    (g : ℝ) (hg : 0 ≤ g) (hrho : rho.PosSemidef) (ht : Matrix.trace rho=1)
    (hH : H.PosSemidef) (hC : C≤1) (hzH : rho*H=0)
    (hzC : C*rho=0) (hzC' : rho*C=0)
    (hgap : ∀ j i, g*variance rho (A j i) ≤ energy rho ((A j i).conjTranspose*H*(A j i))) :
    g*(∑ j : J, ∑ i : X, energy rho ((A j i).conjTranspose*C*(A j i))) ≤
      ∑ j : J, ∑ i : X, energy rho ((A j i).conjTranspose*H*(A j i)) ∧
    g*(∑ j : J, ∑ i : X, energy rho ((A j i).conjTranspose*H*(A j i))) ≤
      ∑ j : J, ∑ i : X, energy rho ((A j i).conjTranspose*(H*H)*(A j i)) := by
  have h (j : J) (i : X) := LTI.LocalMoment.localVarianceRayleigh rho (A j i) H C g hg
    hrho ht hH hC hzH hzC hzC' (hgap j i)
  constructor
  · simp only [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun i _ => (h j i).1))
  · simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro i _
    simpa only [Matrix.conjTranspose_mul,hH.isHermitian.eq, Matrix.mul_assoc] using (h j i).2

section ActualBranch
open LTI.PhysicalSewing (Pair End Out outputBlock kraus)
open LTI.BufferedExcitation (fixedCoefficients fixedCoefficientsFactor)
variable {E I : Type*} [Fintype E] [Fintype I] [DecidableEq E] [DecidableEq I]
abbrev Old := (E × E) × I

theorem fixedBlockInverse (U : LTI.Transfer.Tensor (Old (E := E) (I := I)) D)
    (hU : Function.Injective (LTI.MPS.blockMatrix U).mulVecLin) :
    ∃ G : Mat (Pair D) (Old (E := E) (I := I)), G*LTI.MPS.blockMatrix U=1 := by
  obtain ⟨a,ha,hlo⟩ := LTI.InjectiveGram.injectiveMassLower _ hU
  obtain ⟨G,P,hGW,_,_,_,_,_,_⟩ := LTI.BlockProjection.blockProjection _ a ha hlo
  exact ⟨G,hGW⟩

noncomputable def excitationMatrix (W : Mat E (Pair D))
    (G : Mat (End D) (E × E)) (p : Mat (E × E) (E × E))
    (eta : End D → ℂ) (beta : Pair D → ℂ) (T : Mat (Pair D) (Pair D))
    (R : Mat (Old (E := E) (I := I)) (Old (E := E) (I := I)))
    (L : Mat (Pair D) (Old (E := E) (I := I)))
    (j : Pair D ⊕ Unit) (i : Old (E := E) (I := I)) : Mat (Old (E := E) (I := I)) (Old (E := E) (I := I)) :=
  fixedCoefficients W G p eta beta T (column R i) j * L

noncomputable def orderedBranch (W : Mat E (Pair D)) (B : LTI.Transfer.Tensor Q D)
    (G : Mat (End D) (E × E)) (p : Mat (E × E) (E × E))
    (eta : End D → ℂ) (beta : Pair D → ℂ) (T : Mat (Pair D) (Pair D))
    (j : Pair D ⊕ Unit) : Mat (Old (E := E) (I := I) × Q) (Old (E := E) (I := I)) :=
  Matrix.of fun y z => LTI.Intertwine.exterior (kraus
    (outputBlock W (LTI.MPS.blockMatrix B*T)) G p eta
    (Matrix.mulVec (LTI.MPS.blockMatrix B*T) beta) j) ((y.1.1,y.2),y.1.2) z

theorem actualBranchColumn (U : LTI.Transfer.Tensor (Old (E := E) (I := I)) D)
    (B : LTI.Transfer.Tensor Q D) (W : Mat E (Pair D))
    (G : Mat (End D) (E × E)) (p : Mat (E × E) (E × E))
    (eta : End D → ℂ) (beta : Pair D → ℂ) (T : Mat (Pair D) (Pair D))
    (R : Mat (Old (E := E) (I := I)) (Old (E := E) (I := I)))
    (L : Mat (Pair D) (Old (E := E) (I := I))) (hL : L*LTI.MPS.blockMatrix U=1)
    (j : Pair D ⊕ Unit) (i x : Old (E := E) (I := I)) (q : Q) :
    column (orderedBranch W B G p eta beta T j*R) i (x,q) =
      (excitationMatrix W G p eta beta T R L j i).mulVec (fun y => Matrix.trace (U y*B q)) x := by
  have h := fixedCoefficientsFactor W B G p eta beta T (column R i) j x.1 q x.2
  change Matrix.mulVec (orderedBranch W B G p eta beta T j) (column R i) (x,q) = _
  have ha : (fun y => Matrix.trace (U y*B q)) =
      Matrix.mulVec (LTI.MPS.blockMatrix U) (LTI.MPS.bufferColumn B q) := by
    funext y
    exact (LTI.MPS.periodicTraceCoefficient U B y q).symm
  rw [ha]
  unfold excitationMatrix
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc,hL,Matrix.mul_one]
  exact h

theorem actualChannelLocalEnergy (U : LTI.Transfer.Tensor (Old (E := E) (I := I)) D)
    (B : LTI.Transfer.Tensor Q D) (W : Mat E (Pair D))
    (G : Mat (End D) (E × E)) (p : Mat (E × E) (E × E))
    (eta : End D → ℂ) (beta : Pair D → ℂ) (T : Mat (Pair D) (Pair D))
    (rho R : Mat (Old (E := E) (I := I)) (Old (E := E) (I := I)))
    (hR : rho=R*R.conjTranspose)
    (L : Mat (Pair D) (Old (E := E) (I := I))) (hL : L*LTI.MPS.blockMatrix U=1)
    (H : Mat (Old (E := E) (I := I)) (Old (E := E) (I := I))) :
    energy (channel (orderedBranch W B G p eta beta T) rho)
      (LTI.Chain.liftAlong (Equiv.prodComm Q (Old (E := E) (I := I))) H) =
      ∑ j : Pair D ⊕ Unit, ∑ i : Old (E := E) (I := I),
        energy (marginal U B) ((excitationMatrix W G p eta beta T R L j i).conjTranspose *
          H * excitationMatrix W G p eta beta T R L j i) := by
  exact channelLocalEnergy _ rho R hR U B _
    (fun j i x q => actualBranchColumn U B W G p eta beta T R L hL j i x q) H
end ActualBranch
end LTI.LocalExcitationAssembly

#print axioms LTI.LocalExcitationAssembly.densityColumns
#print axioms LTI.LocalExcitationAssembly.gramColumns
#print axioms LTI.LocalExcitationAssembly.channelColumns
#print axioms LTI.LocalExcitationAssembly.columnMul
#print axioms LTI.LocalExcitationAssembly.reduceRankOne
#print axioms LTI.LocalExcitationAssembly.reshapeLocal
#print axioms LTI.LocalExcitationAssembly.localExcitationDensity
#print axioms LTI.LocalExcitationAssembly.excitationEnergy
#print axioms LTI.LocalExcitationAssembly.localExcitationEnergy
#print axioms LTI.LocalExcitationAssembly.channelLocalEnergy
#print axioms LTI.LocalExcitationAssembly.energyContinuous
#print axioms LTI.LocalExcitationAssembly.excitationSumLimit
#print axioms LTI.LocalExcitationAssembly.varianceNonneg
#print axioms LTI.LocalExcitationAssembly.localInfRayleigh
#print axioms LTI.LocalExcitationAssembly.excitationSumRayleigh
#print axioms LTI.LocalExcitationAssembly.fixedBlockInverse
#print axioms LTI.LocalExcitationAssembly.actualBranchColumn
#print axioms LTI.LocalExcitationAssembly.actualChannelLocalEnergy
