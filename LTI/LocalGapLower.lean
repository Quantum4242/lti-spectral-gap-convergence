import LTI.PhysicalRayleighUpper
import LTI.LocalExcitationAssembly

/-! The same local variational infimum used in the periodic upper bound
controls the variance of arbitrary local observables, including tests of
zero variance. The collar ground identities are derived from InfiniteFF. -/
open Filter
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.LocalGapLower
open LTI.Chain (Op CenteredFamily InfiniteFF expectation)
open LTI.Kraus (energy)
open LTI.PhysicalPeriodicBond (Config localEmbed)
open LTI.PhysicalRayleighBridge (collarA collarH)
open LTI.PhysicalRayleighUpper (LocalTest localGap testMass testEnergy)
variable {d : Type*} [Fintype d] [DecidableEq d]
set_option maxHeartbeats 3000000

/-- A vanishing positive trace pairing implies both annihilation identities. -/
theorem psdZeroPair {X : Type*} [Fintype X] [DecidableEq X]
    (rho H : Matrix X X ℂ) (hr : rho.PosSemidef) (hH : H.PosSemidef)
    (hz : energy rho H=0) : H*rho=0 ∧ rho*H=0 := by
  obtain ⟨R,hR⟩ := LTI.LocalExcitationAssembly.densityColumns rho hr
  let v := fun j : X => LTI.LocalExcitationAssembly.column R j
  have hsum : (∑ j : X, (LTI.PeriodicRayleigh.sesq H (v j) (v j)).re)=0 := by
    rw [hR,LTI.LocalExcitationAssembly.gramColumns] at hz
    unfold energy at hz
    simp only [Matrix.sum_mul,Matrix.trace_sum] at hz
    change Complex.reLm (∑ j : X, Matrix.trace
      (Matrix.vecMulVec (v j) (star (v j))*H))=0 at hz
    rw [map_sum] at hz
    change (∑ j : X, (Matrix.trace
      (Matrix.vecMulVec (v j) (star (v j))*H)).re)=0 at hz
    simpa only [LTI.PeriodicGroundRestriction.purePair] using hz
  have hn (j : X) : 0 ≤ (LTI.PeriodicRayleigh.sesq H (v j) (v j)).re :=
    (Complex.nonneg_iff.mp (hH.dotProduct_mulVec_nonneg (v j))).1
  have hcol (j : X) : H.mulVec (v j)=0 := by
    have hj : (LTI.PeriodicRayleigh.sesq H (v j) (v j)).re≤0 := by
      rw [← hsum]
      exact Finset.single_le_sum
        (f := fun i : X => (LTI.PeriodicRayleigh.sesq H (v i) (v i)).re)
        (fun i _ => hn i) (Finset.mem_univ j)
    have hzero : dotProduct (star (v j)) (H.mulVec (v j))=0 := by
      apply Complex.ext
      · exact le_antisymm hj (hn j)
      · simpa using (Complex.nonneg_iff.mp (hH.dotProduct_mulVec_nonneg (v j))).2.symm
    exact (Matrix.PosSemidef.dotProduct_mulVec_zero_iff hH).mp hzero
  have hHR : H*R=0 := by
    ext i j
    change (H.mulVec (v j)) i=0
    exact congrFun (hcol j) i
  have hh : H*rho=0 := by
    rw [hR,← Matrix.mul_assoc,hHR,Matrix.zero_mul]
  refine ⟨hh,?_⟩
  have ht := congrArg Matrix.conjTranspose hh
  simpa only [Matrix.conjTranspose_mul,hr.isHermitian.eq,hH.isHermitian.eq,
    Matrix.conjTranspose_zero] using ht

theorem collarPositive (h : Matrix (d × d) (d × d) ℂ) (hp : h.PosSemidef)
    (l : ℕ) : (collarH h l).PosSemidef := by
  unfold collarH
  apply Matrix.posSemidef_sum
  intro j hj
  exact LTI.PhysicalLTIMoments.physicalBondPSD h hp _ j
    (by have := Finset.mem_range.mp hj; omega)

theorem collarGround (h : Matrix (d × d) (d × d) ℂ) (hp : h.PosSemidef)
    (ω : CenteredFamily d) (hω : InfiniteFF h ω) (m : ℕ) :
    collarH h (2*m+1)*Matrix.of (ω (m+1))=0 ∧ Matrix.of (ω (m+1))*collarH h (2*m+1)=0 := by
  have hr := (LTI.Chain.positiveIffPSD _).mp (hω.1.1 (m+1)).1
  have hb (j : ℕ) (hj : j ∈ Finset.range (2*m+1+1)) :
      LTI.Chain.bond h (2*m+1+2) j*Matrix.of (ω (m+1))=0 ∧
      Matrix.of (ω (m+1))*LTI.Chain.bond h (2*m+1+2) j=0 := by
    have hj' : j+1<2*(m+1)+1 := by have := Finset.mem_range.mp hj; omega
    exact psdZeroPair _ _ hr
      (LTI.PhysicalLTIMoments.physicalBondPSD h hp _ j hj') (hω.2 (m+1) j hj')
  unfold collarH
  constructor
  · rw [Matrix.sum_mul]
    exact Finset.sum_eq_zero (fun j hj => (hb j hj).1)
  · rw [Matrix.mul_sum]
    exact Finset.sum_eq_zero (fun j hj => (hb j hj).2)

theorem centeredTrace (ω : CenteredFamily d) (h : Matrix (d × d) (d × d) ℂ)
    (hω : InfiniteFF h ω) (m : ℕ) (A : Op d (2*m+1)) :
    Matrix.trace (Matrix.of (ω m)*(A-Matrix.trace (Matrix.of (ω m)*A) • (1 : Op d (2*m+1))))=0 := by
  have ht : Matrix.trace (Matrix.of (ω m))=1 := (hω.1.1 m).2
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_sub,Matrix.trace_smul,
    ht,smul_eq_mul,mul_one,sub_self]

theorem localSub {S T : Type*} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    (e : S ↪ T) (A B : Matrix (Config S d) (Config S d) ℂ) :
    localEmbed e (A-B)=localEmbed e A-localEmbed e B :=
  LTI.PeriodicSDPBridge.embedSub e A B

theorem collarCenter (m : ℕ) (A : Op d (2*m+1)) (c : ℂ) :
    collarA (2*m+1) (A-c • (1 : Op d (2*m+1))) =
      collarA (2*m+1) A-c • (1 : Op d (2*m+3)) := by
  unfold collarA LTI.IntervalGeometry.intervalLift
  rw [localSub,LTI.PhysicalRayleighUpper.localScale,LTI.PhysicalSeamBounds.embedOne]

theorem testMassNonneg (h : Matrix (d × d) (d × d) ℂ) (ω : CenteredFamily d)
    (hω : InfiniteFF h ω) (t : LocalTest ω) : 0≤testMass ω t := by
  exact LTI.Chain.expectationPSDNonneg _ _
    ((LTI.Chain.positiveIffPSD _).mp (hω.1.1 t.1).1)
    (Matrix.posSemidef_conjTranspose_mul_self _)

theorem centeredTestLower (h : Matrix (d × d) (d × d) ℂ) (hp : h.PosSemidef)
    (ω : CenteredFamily d) (hω : InfiniteFF h ω) (t : LocalTest ω) :
    localGap h ω*testMass ω t≤testEnergy h ω t :=
  LTI.LocalExcitationAssembly.localInfRayleigh (testEnergy h ω) (testMass ω)
    (localGap h ω) rfl (LTI.PhysicalRayleighUpper.testEnergyNonneg h hp ω hω)
    (testMassNonneg h ω hω) t

theorem localGapVariance (h : Matrix (d × d) (d × d) ℂ) (hp : h.PosSemidef)
    (ω : CenteredFamily d) (hω : InfiniteFF h ω) (m : ℕ) (A : Op d (2*m+1)) :
    localGap h ω * (expectation (ω m) (A.conjTranspose*A) -
      ‖Matrix.trace (Matrix.of (ω m)*A)‖^2) ≤
      expectation (ω (m+1)) ((collarA (2*m+1) A).conjTranspose*
        collarH h (2*m+1)*collarA (2*m+1) A) := by
  let c := Matrix.trace (Matrix.of (ω m)*A)
  let B := A-c • (1 : Op d (2*m+1))
  let t : LocalTest ω := ⟨m,⟨B,centeredTrace ω h hω m A⟩⟩
  have ht := centeredTestLower h hp ω hω t
  have hr := (LTI.Chain.positiveIffPSD _).mp (hω.1.1 m).1
  have hm : testMass ω t=expectation (ω m) (A.conjTranspose*A)-‖c‖^2 := by
    exact LTI.LocalMoment.centeredVariance (ω m) A hr.isHermitian (hω.1.1 m).2
  have hz := collarGround h hp ω hω m
  have he : testEnergy h ω t=expectation (ω (m+1))
      ((collarA (2*m+1) A).conjTranspose*collarH h (2*m+1)*collarA (2*m+1) A) := by
    change expectation (ω (m+1)) ((collarA (2*m+1) B).conjTranspose*
      collarH h (2*m+1)*collarA (2*m+1) B)=_
    dsimp only [B]
    rw [collarCenter]
    exact LTI.LocalMoment.centeredObservable (ω (m+1)) (collarA (2*m+1) A)
      (collarH h (2*m+1)) c hz.1 hz.2
  rw [hm,he] at ht
  exact ht

end LTI.LocalGapLower

#print axioms LTI.LocalGapLower.psdZeroPair
#print axioms LTI.LocalGapLower.collarPositive
#print axioms LTI.LocalGapLower.collarGround
#print axioms LTI.LocalGapLower.centeredTrace
#print axioms LTI.LocalGapLower.localSub
#print axioms LTI.LocalGapLower.collarCenter
#print axioms LTI.LocalGapLower.testMassNonneg
#print axioms LTI.LocalGapLower.centeredTestLower
#print axioms LTI.LocalGapLower.localGapVariance
