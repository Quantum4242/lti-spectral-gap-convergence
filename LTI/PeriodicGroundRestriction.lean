import LTI.RingHamiltonianGeometry
import LTI.PeriodicGroundLimit
import LTI.PeriodicRayleigh
import LTI.ParentSupport

/-! Uniform local restrictions of every finite-ring zero-energy state. -/
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.PeriodicGroundRestriction
open LTI.Chain (Op Word expectation Positive reduceAlong liftAlong centeredRestriction)
open LTI.PhysicalPeriodicBond (Config Mat Outside splitSites localEmbed)
open LTI.PeriodicRingIndex (window)
open LTI.MPS (squaredMass)
open LTI.PeriodicRayleigh (sesq)
variable {d : Type*} [Fintype d] [DecidableEq d]
set_option maxHeartbeats 3000000
section General
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

theorem reducePSD (e : X × Y ≃ Z) (rho : Mat Z) (hp : rho.PosSemidef) :
    (reduceAlong e rho).PosSemidef := by
  have he : reduceAlong e rho = ∑ x : X, rho.submatrix (fun y => e (x,y)) (fun y => e (x,y)) := by
    ext y z
    simp only [reduceAlong,Matrix.of_apply,Matrix.sum_apply,Matrix.submatrix_apply]
  rw [he]
  exact Matrix.posSemidef_sum _ (fun x _ => hp.submatrix (fun y => e (x,y)))

theorem reduceTrace (e : X × Y ≃ Z) (rho : Mat Z) :
    Matrix.trace (reduceAlong e rho)=Matrix.trace rho := by
  change (∑ y : Y, ∑ x : X, rho (e (x,y)) (e (x,y)))=∑ z : Z, rho z z
  calc
    _ = ∑ x : X, ∑ y : Y, rho (e (x,y)) (e (x,y)) := Finset.sum_comm
    _ = ∑ xy : X × Y, rho (e xy) (e xy) := (Fintype.sum_prod_type (fun xy : X × Y => rho (e xy) (e xy))).symm
    _ = _ := e.sum_comp (fun z => rho z z)

theorem pureTrace (v : Z → ℂ) :
    Matrix.trace (Matrix.vecMulVec v (star v))=(squaredMass v : ℂ) := by
  rw [← LTI.PeriodicRayleigh.massPair]
  change (∑ z : Z, v z * star (v z))=∑ z : Z, star (v z)*v z
  apply Finset.sum_congr rfl
  intro z _
  exact mul_comm _ _

theorem purePair (v : Z → ℂ) (H : Mat Z) :
    Matrix.trace (Matrix.vecMulVec v (star v)*H)=sesq H v v := by
  unfold sesq
  simp only [Matrix.trace,Matrix.mul_apply,Matrix.vecMulVec_apply,Pi.star_apply,
    dotProduct,Matrix.mulVec,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro y _
  simp only [Matrix.vecMulVec, Matrix.of_apply, Pi.star_apply]
  ring
end General

section Embedding
variable {S T : Type*} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

theorem localLift (e : S ↪ T) (H : Mat (Config S d)) :
    localEmbed e H=liftAlong (splitSites (d := d) e).symm H := by
  classical
  ext x y
  rw [LTI.PhysicalPeriodicBond.localEntry]
  change (if ∀ i : T, i ∉ Set.range e → x i=y i then H (fun a => x (e a)) (fun a => y (e a)) else 0) =
    (if (fun i : Outside e => x i.val)=(fun i : Outside e => y i.val) then H (fun a => x (e a)) (fun a => y (e a)) else 0)
  have he := LTI.PhysicalPeriodicBond.outsideIff e x y
  by_cases ho : ∀ i : T, i ∉ Set.range e → x i=y i
  · rw [if_pos ho,if_pos (he.mpr ho)]
  · rw [if_neg ho,if_neg (fun h => ho (he.mp h))]

noncomputable def localDensity (e : S ↪ T) (rho : Mat (Config T d)) : Mat (Config S d) :=
  reduceAlong (splitSites (d := d) e).symm rho

theorem localDensityPSD (e : S ↪ T) (rho : Mat (Config T d)) (hp : rho.PosSemidef) :
    (localDensity e rho).PosSemidef := by
  classical
  exact reducePSD _ _ hp

theorem localDensityTrace (e : S ↪ T) (rho : Mat (Config T d)) :
    Matrix.trace (localDensity e rho)=Matrix.trace rho := by
  classical
  exact reduceTrace _ _

theorem localDensityPair (e : S ↪ T) (rho : Mat (Config T d)) (H : Mat (Config S d)) :
    Matrix.trace (localDensity e rho*H)=Matrix.trace (rho*localEmbed e H) := by
  classical
  rw [localLift]
  exact (LTI.Chain.liftAlongTrace _ _ _).symm
end Embedding

section Ring
variable (N : ℕ) [NeZero N]

theorem allRingBondsZero (h : Mat (d × d)) (hp : h.PosSemidef)
    (ht : (1 : ZMod N) ≠ 0) (v : Config (ZMod N) d → ℂ)
    (hz : (LTI.PeriodicCertificate.total (LTI.PhysicalPeriodicBond.periodicBond h 1 ht)).mulVec v=0) :
    ∀ i : ZMod N, (LTI.PhysicalPeriodicBond.periodicBond h 1 ht i).mulVec v=0 :=
  (LTI.ParentSupport.positiveSumKernel _
    (LTI.PhysicalPeriodicBond.periodicBondPositive h hp 1 ht) v).mp hz

theorem windowGroundEnergy (h : Mat (d × d)) (hp : h.PosSemidef)
    (ht : (1 : ZMod N) ≠ 0) (v : Config (ZMod N) d → ℂ)
    (hz : (LTI.PeriodicCertificate.total (LTI.PhysicalPeriodicBond.periodicBond h 1 ht)).mulVec v=0)
    (l j : ℕ) (hl : l≤N) (hj : j+1<l) (i : ZMod N) :
    expectation (localDensity (window N l hl i) (Matrix.vecMulVec v (star v))) (LTI.Chain.bond h l j)=0 := by
  rw [LTI.Chain.expectationTrace,localDensityPair,
    LTI.PeriodicSDPBridge.embedBond N h l j hl hj ht i,purePair,sesq,
    allRingBondsZero N h hp ht v hz,dotProduct_zero,Complex.zero_re]

theorem centeredRingBondZero (h : Mat (d × d)) (hp : h.PosSemidef)
    (ht : (1 : ZMod N) ≠ 0) (v : Config (ZMod N) d → ℂ)
    (hz : (LTI.PeriodicCertificate.total (LTI.PhysicalPeriodicBond.periodicBond h 1 ht)).mulVec v=0)
    (K m j : ℕ) (hK : 2*K+1≤N) (hm : m≤K) (hj : j+1<2*m+1) (i : ZMod N) :
    expectation (centeredRestriction K (localDensity (window N (2*K+1) hK i)
      (Matrix.vecMulVec v (star v))) m) (LTI.Chain.bond h (2*m+1) j)=0 := by
  rw [LTI.IntervalGeometry.centeredIntervalValue K m hm,
    LTI.RingHamiltonianGeometry.intervalBond h (2*K+1) (2*m+1) (K-m) j (by omega) hj]
  exact windowGroundEnergy N h hp ht v hz (2*K+1) (K-m+j) hK (by omega) i

theorem uniformRingGroundReal (h : Mat (d × d)) (hp : h.PosSemidef)
    (omega : LTI.Chain.CenteredFamily d)
    (hu : ∀ F : LTI.Chain.CenteredFamily d, LTI.Chain.InfiniteFF h F → F=omega)
    (m : ℕ) (A : Op d (2*m+1)) (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℕ, m≤K ∧ ∀ (N : ℕ) [NeZero N], 2*K+1≤N → (hl : 2*m+1≤N) →
      ∀ (ht : (1 : ZMod N) ≠ 0) (i : ZMod N) (v : Config (ZMod N) d → ℂ),
        squaredMass v=1 →
        (LTI.PeriodicCertificate.total (LTI.PhysicalPeriodicBond.periodicBond h 1 ht)).mulVec v=0 →
        |(sesq (localEmbed (window N (2*m+1) hl i) A) v v).re-expectation (omega m) A| < ε := by
  obtain ⟨K0,hK0⟩ := LTI.PeriodicGroundLimit.uniformGroundExpectation h omega hu m A ε he
  let K := max m K0
  have hm : m≤K := le_max_left _ _
  refine ⟨K,hm,?_⟩
  intro N _ hN hl ht i v hv hz
  let j : ZMod N := i-((K-m : ℕ) : ZMod N)
  let rho := Matrix.vecMulVec v (star v)
  let R := localDensity (window N (2*K+1) hN j) rho
  have hR : Positive R := (LTI.Chain.positiveIffPSD R).mpr
    (localDensityPSD _ _ (Matrix.posSemidef_vecMulVec_self_star v))
  have htr : Matrix.trace R=1 := by
    unfold R rho
    rw [localDensityTrace,pureTrace,hv,Complex.ofReal_one]
  have hff (m' k' : ℕ) (hm' : m'≤K) (hk' : k'+1<2*m'+1) :
      expectation (centeredRestriction K R m') (LTI.Chain.bond h (2*m'+1) k')=0 :=
    centeredRingBondZero N h hp ht v hz K m' k' hN hm' hk' j
  have hclose := hK0 K (le_max_right _ _) R hR htr hff
  rw [LTI.IntervalGeometry.centeredIntervalValue K m hm,LTI.Chain.expectationTrace] at hclose
  change |(Matrix.trace (localDensity (window N (2*K+1) hN j) rho *
    LTI.IntervalGeometry.intervalLift (2*K+1) (2*m+1) (K-m) (by omega) A)).re-expectation (omega m) A| < ε at hclose
  rw [localDensityPair,LTI.RingHamiltonianGeometry.intervalRingLift N (2*K+1) (2*m+1) (K-m) hN (by omega) j A] at hclose
  have heq : j+((K-m : ℕ) : ZMod N)=i := by dsimp [j]; abel
  rw [heq] at hclose
  change |(Matrix.trace (Matrix.vecMulVec v (star v)*localEmbed (window N (2*m+1) (by omega) i) A)).re-
    expectation (omega m) A| < ε at hclose
  rw [purePair] at hclose
  exact hclose
end Ring
end LTI.PeriodicGroundRestriction

#print axioms LTI.PeriodicGroundRestriction.reducePSD
#print axioms LTI.PeriodicGroundRestriction.reduceTrace
#print axioms LTI.PeriodicGroundRestriction.pureTrace
#print axioms LTI.PeriodicGroundRestriction.purePair
#print axioms LTI.PeriodicGroundRestriction.localLift
#print axioms LTI.PeriodicGroundRestriction.localDensityPSD
#print axioms LTI.PeriodicGroundRestriction.localDensityTrace
#print axioms LTI.PeriodicGroundRestriction.localDensityPair
#print axioms LTI.PeriodicGroundRestriction.allRingBondsZero
#print axioms LTI.PeriodicGroundRestriction.windowGroundEnergy
#print axioms LTI.PeriodicGroundRestriction.centeredRingBondZero
#print axioms LTI.PeriodicGroundRestriction.uniformRingGroundReal
