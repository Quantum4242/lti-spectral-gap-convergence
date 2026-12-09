import LTI.LocalGapLower
import LTI.WhitenedMassSchedule
import LTI.PhysicalSewingInstance

/-! First-moment bootstrap with the actual retained support complement.
The local variational inequality is applied to the same physical collar
and the same fixed branch coefficients as the second-moment estimate. -/
open Filter
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.PhysicalRelativeBridge
open LTI.Chain (Op Word CenteredFamily InfiniteFF expectation centeredRestriction)
open LTI.Transfer (Tensor wordTensor block Pair endpointProduct)
open LTI.MPS (blockMatrix squaredMass Annihilates)
open LTI.IntervalGeometry (intervalLift intervalSites)
open LTI.FixedWindowCoordinates (oldOdd innerWord)
open LTI.PhysicalSewingInstance (ExteriorData SupportData Mid Old branches)
open LTI.RawMomentLimits (rawK rawLift limitingMoment)
open LTI.PhysicalSewnAction (sewnHamiltonian oldInterior innerOperator)
open LTI.PhysicalRayleighBridge (collarA collarH)
open LTI.Kraus (energy channel)
open LTI.Intertwine (interior)
variable {d D : Type*} [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
set_option maxHeartbeats 8000000
abbrev Mat (X Y : Type*) := Matrix X Y ℂ

-- Changing an interval offset transports its dependent endpoint proof as
-- well. The equality is between matrices of the same fixed volume.
private theorem intervalOffset {n l j k : ℕ} (e : j=k)
    (hj : j+l≤n) (hk : k+l≤n) (F : Op d l) :
    intervalLift n l j hj F=intervalLift n l k hk F := by
  subst k
  rfl

/-- Exact input pairing for an arbitrary retained interior observable. -/
theorem retainedEnergy (m s : ℕ) (rho : Op d (2*(m+s+1)+1)) (F : Op d (2*s+3)) :
    energy (rho.submatrix (oldOdd m s) (oldOdd m s))
      (interior (Word d m × Word d m) (F.submatrix (innerWord s) (innerWord s))) =
    expectation (centeredRestriction (m+s+1) rho (s+1)) F := by
  have he := LTI.SewingCollar.reindexEnergy (oldOdd m s) rho
    (intervalLift (2*(m+s+1)+1) (2*s+3) m (by omega) F)
  rw [LTI.PhysicalSewnAction.oldObservableReindex] at he
  rw [he]
  have hc := LTI.IntervalGeometry.centeredIntervalValue (m+s+1) (s+1) (by omega) rho F
  have hm : m+s+1-(s+1)=m := by omega
  have hshift : intervalLift (2*(m+s+1)+1) (2*s+3) (m+s+1-(s+1)) (by omega) F =
      intervalLift (2*(m+s+1)+1) (2*s+3) m (by omega) F :=
    intervalOffset hm _ _ F
  have hh : expectation (centeredRestriction (m+s+1) rho (s+1)) F =
      expectation rho (intervalLift (2*(m+s+1)+1) (2*s+3) (m+s+1-(s+1)) (by omega) F) := hc
  exact (hh.trans (congrArg (expectation rho) hshift)).symm

noncomputable def collarDefect (m s : ℕ) (Q : Op d (2*s+3)) : Op d (2*(m+s+2)+1) :=
  collarA (2*(m+s+1)+1) (intervalLift (2*(m+s+1)+1) (2*s+3) m (by omega) Q)

/-- The fixed interior observable of the actual output channel is precisely
its physical collar lift; the middle buffer carries the identity. -/
theorem retainedRawLift (m s r : ℕ) (Q : Op d (2*s+3)) :
    interior ((Word d m × Word d m) × Word d (r+2))
      (Q.submatrix (innerWord s) (innerWord s)) = rawLift (m+s+1) r (oldOdd m s) (collarDefect m s Q) := by
  let eR := LTI.SewnChannelCoordinates.collarRaw (E := Word d m) (I := Mid d s)
    (LTI.SewnChannelCoordinates.bufferWord (d := d) r)
  have he : (interior ((Word d m × Word d m) × Word d (r+2))
      (Q.submatrix (innerWord s) (innerWord s))).submatrix eR eR =
      (rawLift (m+s+1) r (oldOdd m s) (collarDefect m s Q)).submatrix eR eR := by
    let e := oldOdd (d := d) m s
    let eC := LTI.PhysicalSewnMomentLimit.collarWord (m+s+1) e
    let eS := Equiv.prodComm (Word d r) (LTI.SewingCollar.Collar d (Old d m s))
    let A := intervalLift (2*(m+s+1)+1) (2*s+3) m (by omega) Q
    let F := Q.submatrix (innerWord s) (innerWord s)
    have hi : (interior ((Word d m × Word d m) × Word d (r+2)) F).submatrix eR eR =
        LTI.Chain.liftAlong eS (LTI.SewingCollar.collarOperator (C := d)
          (interior (Word d m × Word d m) F)) :=
      LTI.SewnChannelCoordinates.interiorCollarReindex
        (LTI.SewnChannelCoordinates.bufferWord (d := d) r) F
    have ho : A.submatrix e e=interior (Word d m × Word d m) F :=
      LTI.PhysicalSewnAction.oldObservableReindex m s Q
    have hc : LTI.SewingCollar.collarOperator (C := d) (A.submatrix e e)=
        (collarDefect m s Q).submatrix eC eC :=
      LTI.PhysicalSewnMomentLimit.collarReindexOperator (m+s+1) e A
    calc
      _ = LTI.Chain.liftAlong eS (LTI.SewingCollar.collarOperator (C := d)
            (interior (Word d m × Word d m) F)) := hi
      _ = LTI.Chain.liftAlong eS ((collarDefect m s Q).submatrix eC eC) := by
        rw [← ho,hc]
      _ = _ := by
        ext i j
        simp only [rawLift,eR,eS,eC,e,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  ext i j
  obtain ⟨u,rfl⟩ := eR.surjective i
  obtain ⟨v,rfl⟩ := eR.surjective j
  exact congrArg (fun H : Mat (LTI.SewingCollar.Collar d (Old d m s) × Word d r)
      (LTI.SewingCollar.Collar d (Old d m s) × Word d r) => H u v) he

/-- A support complement remains a positive contraction when lifted.
Its zero ground expectation follows from consistency of omega. -/
theorem collarDefectGround (h : Mat (d × d) (d × d)) (ω : CenteredFamily d)
    (hω : InfiniteFF h ω) (m s : ℕ) (Q : Op d (2*s+3))
    (hQ : Q.PosSemidef) (hQc : Q≤1) (hz : expectation (ω (s+1)) Q=0) :
    (collarDefect m s Q).PosSemidef ∧ collarDefect m s Q≤1 ∧
      collarDefect m s Q*Matrix.of (ω (m+s+2))=0 ∧
      Matrix.of (ω (m+s+2))*collarDefect m s Q=0 := by
  have hform : collarDefect m s Q = intervalLift (2*(m+s+2)+1) (2*s+3) (m+1) (by omega) Q := by
    unfold collarDefect collarA
    rw [LTI.AllLengthRelative.nestedInterval] <;> congr 1 <;> omega
  rw [hform]
  let e := intervalSites (2*(m+s+2)+1) (2*s+3) (m+1) (by omega)
  let C := intervalLift (2*(m+s+2)+1) (2*s+3) (m+1) (by omega) Q
  have hp : C.PosSemidef := LTI.PhysicalPeriodicBond.localPositive e Q hQ
  have hc := LTI.PhysicalSeamBounds.embedOrder e Q 1 hQc
  rw [LTI.PhysicalSeamBounds.embedOne] at hc
  have hres : centeredRestriction (m+s+2) (Matrix.of (ω (m+s+2))) (s+1) =
      Matrix.of (ω (s+1)) := by
    have hall : ∀ N j : ℕ, j≤N →
        centeredRestriction N (Matrix.of (ω N)) j=Matrix.of (ω j) := by
      intro N
      induction N with
      | zero =>
        intro j hj
        have he : j=0 := by omega
        subst j
        exact LTI.Chain.centeredRestrictionTop 0 (Matrix.of (ω 0))
      | succ N ih =>
        intro j hj
        by_cases he : j=N+1
        · subst j
          exact LTI.Chain.centeredRestrictionTop (N+1) (Matrix.of (ω (N+1)))
        · have hcons : LTI.Chain.centerTrace N (Matrix.of (ω (N+1)))=Matrix.of (ω N) :=
            hω.1.2 N
          have he1 := LTI.Chain.centeredRestrictionBelow N j (Matrix.of (ω (N+1))) (by omega)
          have he2 := congrArg (fun R : Op d (2*N+1) => centeredRestriction N R j) hcons
          exact he1.trans (he2.trans (ih j (by omega)))
    exact hall _ _ (by omega)
  let rho := Matrix.of (ω (m+s+2))
  have hv := LTI.IntervalGeometry.centeredIntervalValue (m+s+2) (s+1) (by omega) rho Q
  have hj : m+s+2-(s+1)=m+1 := by omega
  have hshift : intervalLift (2*(m+s+2)+1) (2*s+3) (m+s+2-(s+1)) (by omega) Q=C :=
    intervalOffset hj _ _ Q
  have hval : expectation (centeredRestriction (m+s+2) rho (s+1)) Q =
      expectation rho (intervalLift (2*(m+s+2)+1) (2*s+3) (m+s+2-(s+1)) (by omega) Q) := hv
  have hz' : expectation (Matrix.of (ω (s+1))) Q=0 := hz
  have hleft : expectation (centeredRestriction (m+s+2) rho (s+1)) Q=0 :=
    (congrArg (fun R : Op d (2*s+3) => expectation R Q) hres).trans hz'
  have hzero : energy rho C=0 :=
    (hval.trans (congrArg (expectation rho) hshift)).symm.trans hleft
  have hρ := (LTI.Chain.positiveIffPSD _).mp (hω.1.1 (m+s+2)).1
  exact ⟨hp,hc,LTI.LocalGapLower.psdZeroPair _ C hρ hp hzero⟩

/-- Actual first-moment comparison. Only the raw support factorization and
its defect bound enter, not any relative h/q bound. -/
theorem firstMomentBootstrap (A : Tensor d D) (h : Mat (d × d) (d × d))
    (hp : h.PosSemidef) (hc : h≤1) (hh : Annihilates h (fun z : d × d => A z.1*A z.2))
    (ω : CenteredFamily d) (hω : InfiniteFF h ω) (m s : ℕ)
    (x : ExteriorData A m) (y : SupportData A m s)
    (rho : Op d (2*(m+s+1)+1)) (hr : rho.PosSemidef)
    (R : Mat (Old d m s) (Old d m s))
    (hR : rho.submatrix (oldOdd m s) (oldOdd m s)=R*R.conjTranspose)
    (L : Mat (Pair D) (Old d m s))
    (hL : L*blockMatrix (fun z => wordTensor A (2*(m+s+1)+1) (oldOdd m s z))=1)
    (hlim : Tendsto (fun r : ℕ => LTI.PeriodicMarginal.marginal
      (wordTensor A (2*(m+s+2)+1)) (wordTensor A r)) atTop (𝓝 (Matrix.of (ω (m+s+2)))))
    (Q : Op d (2*s+3)) (hQ : Q.PosSemidef) (hQc : Q≤1) (hz : expectation (ω (s+1)) Q=0)
    (lr ur : ℕ → ℝ) (hlr : Tendsto lr atTop (𝓝 1)) (hur : Tendsto ur atTop (𝓝 1))
    (hB : ∀ᶠ r in atTop, 0≤lr r ∧ 0≤ur r ∧ ∀ v,
      lr r*squaredMass v ≤ squaredMass ((blockMatrix (wordTensor A (r+2))*endpointProduct x.TL x.TR).mulVec v) ∧
      squaredMass ((blockMatrix (wordTensor A (r+2))*endpointProduct x.TL x.TR).mulVec v)≤ur r*squaredMass v)
    (e : ℝ) (he : energy (rho.submatrix (oldOdd m s) (oldOdd m s)) (1-y.P)≤e)
    (hg : 0≤LTI.PhysicalRayleighUpper.localGap h ω) :
    LTI.PhysicalRayleighUpper.localGap h ω*(x.l^2/x.u^2)*
      expectation (centeredRestriction (m+s+1) rho (s+1)) Q ≤
      (x.u^2/x.l^2)*expectation rho (oldInterior h m s)+(2*(m:ℝ)+2)*(x.u^2/x.l^2)*e := by
  let Rho := rho.submatrix (oldOdd m s) (oldOdd m s)
  let b := branches x Rho R L
  let ar := fun r => x.l^2*lr r/x.u^2
  let br := fun r => x.u^2*ur r/x.l^2
  let C := collarDefect m s Q
  let H := collarH h (2*(m+s+1)+1)
  let F := Q.submatrix (innerWord s) (innerWord s)
  let E := expectation rho (oldInterior h m s)
  let X := expectation (centeredRestriction (m+s+1) rho (s+1)) Q
  let M : ℝ := 2*(m:ℝ)+2
  obtain ⟨ha,hb⟩ := LTI.WhitenedMassSchedule.fixedEndpointMassLimit x.l x.u x.lPos x.uPos lr ur hlr hur
  have hC := collarDefectGround h ω hω m s Q hQ hQc hz
  have hlimC := LTI.RawMomentLimits.rawMomentLimit A (m+s+1) (oldOdd m s) ω b hR hL hlim C
  obtain ⟨hlimH,_⟩ := LTI.PhysicalSewnAction.actualSewnMomentLimits A h hp hh m s ω b hR hL hlim
  have hlower : ∀ᶠ r in atTop, ar r*X≤energy (channel (rawK A b r) Rho) (rawLift (m+s+1) r (oldOdd m s) C) := by
    filter_upwards [hB] with r hr'
    have h := LTI.PhysicalSewingInstance.retainedObservableLower A m s r x Rho R (hr.submatrix _) L F
      (hQ.submatrix _) (lr r) (ur r) hr'.1 hr'.2.1 hr'.2.2
    change ar r*energy (rho.submatrix (oldOdd m s) (oldOdd m s))
        (interior (Word d m × Word d m) (Q.submatrix (innerWord s) (innerWord s))) ≤
      energy (channel (rawK A b r) Rho)
        (interior ((Word d m × Word d m) × Word d (r+2)) (Q.submatrix (innerWord s) (innerWord s))) at h
    rw [retainedEnergy m s rho Q,retainedRawLift m s r Q] at h
    exact h
  have hupper : ∀ᶠ r in atTop, energy (channel (rawK A b r) Rho) (sewnHamiltonian h m s r)≤br r*E+M*br r*e := by
    filter_upwards [hB] with r hr'
    have hbound := (LTI.PhysicalSewingInstance.channelBounds A h hp hc hh m s r x y Rho R (hr.submatrix _) L
      (lr r) (ur r) e hr'.1 hr'.2.1 hr'.2.2 he).2.1
    have hi := LTI.SewingCollar.reindexEnergy (oldOdd m s) rho (oldInterior h m s)
    rw [LTI.PhysicalSewnAction.oldInteriorReindex] at hi
    change energy (channel (rawK A b r) Rho) (sewnHamiltonian h m s r) ≤
      br r*energy (rho.submatrix (oldOdd m s) (oldOdd m s))
        (interior (Word d m × Word d m) (innerOperator h s))+M*br r*e at hbound
    rw [hi] at hbound
    exact hbound
  have hRay := LTI.PhysicalSewnMomentLimit.actualBranchMomentRayleigh h hp ω hω (m+s+1) (oldOdd m s)
    b.W b.G b.p b.eta b.beta b.T b.R b.L C hg hC.2.1 hC.2.2.1 hC.2.2.2
  have hLo := le_of_tendsto_of_tendsto (ha.mul_const X) hlimC hlower
  have hUp := le_of_tendsto_of_tendsto hlimH ((hb.mul_const E).add ((hb.const_mul M).mul_const e)) hupper
  calc
    _ = LTI.PhysicalRayleighUpper.localGap h ω*((x.l^2/x.u^2)*X) := by dsimp [X]; ring
    _ ≤ LTI.PhysicalRayleighUpper.localGap h ω*limitingMoment (m+s+1) (oldOdd m s) ω b C :=
      mul_le_mul_of_nonneg_left hLo hg
    _ ≤ limitingMoment (m+s+1) (oldOdd m s) ω b H := hRay.1
    _ ≤ _ := hUp
end LTI.PhysicalRelativeBridge

#print axioms LTI.PhysicalRelativeBridge.retainedEnergy
#print axioms LTI.PhysicalRelativeBridge.retainedRawLift
#print axioms LTI.PhysicalRelativeBridge.collarDefectGround
#print axioms LTI.PhysicalRelativeBridge.firstMomentBootstrap
