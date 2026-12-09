import LTI.ParentWindowGap
import LTI.RelativeCompactness
import LTI.InjectiveGram
import LTI.PhysicalRelativeBridge
import LTI.PhysicalConvergence

/-! Actual parent bootstrap and fixed-width SDP lower estimate. -/
open Filter
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.PhysicalLowerAssembly
open LTI.Chain (Op Word CenteredFamily InfiniteFF LocallyTI centeredRestriction expectation bond)
open LTI.Transfer (Tensor wordTensor endpointProduct Pair)
open LTI.MPS (blockMatrix squaredMass Annihilates)
open LTI.PhysicalSewingInstance (ExteriorData SupportData Old Mid branches endpointSupport)
open LTI.PhysicalSewnAction (oldInterior innerHamiltonian innerOperator sewnHamiltonian)
open LTI.FixedWindowCoordinates (oldOdd innerWord)
open LTI.RelativeSelection (admissible localValue)
open LTI.ParentHamiltonian (parentHamiltonian)
open LTI.Kraus (energy channel)
open LTI.RawMomentLimits (rawK)
open LTI.Intertwine (interior)
open LTI.ExactSDP (DualFeasible objective primalValue)
open LTI.PhysicalRayleighUpper (localGap)
variable {d D : Type*} [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
abbrev Mat (X Y : Type*) := Matrix X Y ℂ
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 400000

structure ParentEnd (A : Tensor d D) (k t : ℕ) (q : Op d (2*k+1)) where
  P : Op d (2*k+t+1)
  G : Mat (Pair D) (Word d (2*k+t+1))
  factor : blockMatrix (wordTensor A (2*k+t+1))*G=P
  herm : P.IsHermitian
  idem : P*P=P
  delta : ℝ
  deltaPos : 0<delta
  gap : (delta:ℂ) • (1-P)≤parentHamiltonian q t

theorem existsParentEnd [Nonempty D] (A : Tensor d D) (k t : ℕ) (hk : 0<k)
    (hinj : ∀ n≥2*k, Function.Injective (blockMatrix (wordTensor A n)).mulVecLin)
    (P : Op d (2*k+1)) (G : Mat (Pair D) (Word d (2*k+1)))
    (hP : P.IsHermitian) (hPP : P*P=P)
    (hPG : blockMatrix (wordTensor A (2*k+1))*G=P)
    (hPW : P*blockMatrix (wordTensor A (2*k+1))=blockMatrix (wordTensor A (2*k+1))) :
    Nonempty (ParentEnd A k t (1-P)) := by
  obtain ⟨Q,J,δ,hQG,hQ,hQQ,_,hδ,hgap⟩ := LTI.ParentWindowGap.actualFiniteParentGap A (2*k)
    (by omega) hinj P G hP hPP hPG hPW t
  exact ⟨⟨Q,J,hQG,hQ,hQQ,δ,hδ,hgap⟩⟩

theorem groundDefectOfMarginal (A : Tensor d D) (ω : CenteredFamily d) (L : ℕ)
    (P : Op d (2*L+1)) (hP : P.IsHermitian)
    (hPW : P * (blockMatrix (wordTensor A (2*L+1)) : Mat (Word d (2*L+1)) (Pair D)) =
      blockMatrix (wordTensor A (2*L+1)))
    (hlim : Tendsto (fun r : ℕ => LTI.PeriodicMarginal.marginal
      (wordTensor A (2*L+1)) (wordTensor A r)) atTop (𝓝 (Matrix.of (ω L)))) :
    expectation (ω L) (1-P)=0 := by
  let Q : Op d (2*L+1) := 1-P
  have hz : Q*blockMatrix (wordTensor A (2*L+1))=0 := by
    dsimp [Q]
    rw [Matrix.sub_mul,Matrix.one_mul,hPW,sub_self]
  have hm (r : ℕ) : Q*LTI.PeriodicMarginal.marginal (wordTensor A (2*L+1)) (wordTensor A r)=0 := by
    rw [LTI.PeriodicMarginal.marginalFactor]
    let W := blockMatrix (wordTensor A (2*L+1))
    let K := LTI.PeriodicMarginal.bufferKernel
      ((blockMatrix (wordTensor A r)).conjTranspose*blockMatrix (wordTensor A r))
    change Q*(W*K*W.conjTranspose)=0
    calc
      Q*(W*K*W.conjTranspose) = ((Q*W)*K)*W.conjTranspose := by
        simp only [Matrix.mul_assoc]
      _ = 0 := by rw [show Q*W=0 from hz,Matrix.zero_mul,Matrix.zero_mul]
  have hcont : Continuous (fun M : Op d (2*L+1) => Q*M) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun M : Op d (2*L+1) => (Q*M) i j)
    simp only [Matrix.mul_apply]
    fun_prop
  have ht := (hcont.tendsto (Matrix.of (ω L))).comp hlim
  change Tendsto (fun r : ℕ => Q*LTI.PeriodicMarginal.marginal (wordTensor A (2*L+1)) (wordTensor A r)) atTop
    (𝓝 (Q*Matrix.of (ω L))) at ht
  have ht0 : Tendsto (fun r : ℕ => Q*LTI.PeriodicMarginal.marginal
      (wordTensor A (2*L+1)) (wordTensor A r)) atTop (𝓝 (0 : Op d (2*L+1))) := by
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : Op d (2*L+1))) atTop (𝓝 0)).congr'
    exact Eventually.of_forall (fun r => (hm r).symm)
  have hzlim : Q*Matrix.of (ω L)=0 := tendsto_nhds_unique ht ht0
  change expectation (Matrix.of (ω L)) Q = 0
  rw [LTI.Chain.expectationTrace]
  rw [Matrix.trace_mul_comm,hzlim,Matrix.trace_zero,Complex.zero_re]

theorem prepareInput (A : Tensor d D) (m s : ℕ)
    (rho : Op d (2*(m+s+1)+1)) (hr : rho.PosSemidef)
    (hinj : Function.Injective (blockMatrix (wordTensor A (2*(m+s+1)+1))).mulVecLin) :
    ∃ (R : Mat (Old d m s) (Old d m s)) (L : Mat (Pair D) (Old d m s)),
      rho.submatrix (oldOdd m s) (oldOdd m s)=R*R.conjTranspose ∧
      L*blockMatrix (fun z => wordTensor A (2*(m+s+1)+1) (oldOdd m s z))=1 := by
  obtain ⟨R,hR⟩ := LTI.LocalExcitationAssembly.densityColumns _ (hr.submatrix (oldOdd m s))
  let W : Mat (Word d (2*(m+s+1)+1)) (Pair D) := blockMatrix (wordTensor A (2*(m+s+1)+1))
  obtain ⟨a,ha,hlo⟩ := LTI.InjectiveGram.injectiveMassLower W hinj
  obtain ⟨G,P,hGW,_,_,_,_,_,_⟩ := LTI.BlockProjection.blockProjection W a ha hlo
  let e := oldOdd (d := d) m s
  let L := G.submatrix (Equiv.refl (Pair D)) e
  refine ⟨R,L,hR,?_⟩
  change (G.submatrix (Equiv.refl (Pair D)) e)*
    ((blockMatrix (wordTensor A (2*(m+s+1)+1))).submatrix e (Equiv.refl (Pair D)))=1
  have hGW' : G*blockMatrix (wordTensor A (2*(m+s+1)+1))=1 := hGW
  rw [Matrix.submatrix_mul_equiv,hGW'] <;> rfl

theorem oldInteriorLocalEnergy (h : Mat (d × d) (d × d)) (m s : ℕ)
    (rho : Op d (2*(m+s+1)+1)) (hti : LocallyTI rho) :
    expectation rho (oldInterior h m s) =
      (2*s+2 : ℝ)*localValue (m+s+1) 1 rho (bond h 3 0) := by
  rw [LTI.PhysicalSewnAction.oldInteriorBondSum]
  change energy rho _ = _
  rw [LTI.FiniteCorrelation.energySum]
  rw [LTI.RelativeSelection.centeredBondZero h (m+s+1) rho hti (by omega)]
  calc
    _ = ∑ _j ∈ Finset.range (2*s+2), expectation rho (bond h (2*(m+s+1)+1) 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact LTI.RelativeSelection.uniformBondValue h (2*(m+s+1)) (m+j) rho hti
        (by have := Finset.mem_range.mp hj; omega)
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]

theorem relativeFromFixedData (A : Tensor d D) (h : Mat (d × d) (d × d))
    (hp : h.PosSemidef) (hc : h≤1) (hh : Annihilates h (fun z : d × d => A z.1*A z.2))
    (ω : CenteredFamily d) (hω : InfiniteFF h ω)
    (hu : ∀ F : CenteredFamily d, InfiniteFF h F → F=ω) (hg : 0<localGap h ω)
    (k t : ℕ) (hk : 0<k)
    (hinj : ∀ n≥2*k, Function.Injective (blockMatrix (wordTensor A n)).mulVecLin)
    (P : (L : ℕ) → Op d (2*L+1))
    (hP : ∀ L, (P L).IsHermitian) (hPP : ∀ L, P L*P L=P L)
    (hPW : ∀ L ≥ k, P L * (blockMatrix (wordTensor A (2*L+1)) : Mat (Word d (2*L+1)) (Pair D)) =
      blockMatrix (wordTensor A (2*L+1)))
    (hannih : ∀ L i j : ℕ, i≤L → j+1<2*i+1 →
      P L*LTI.Chain.centeredLift i (bond h (2*i+1) j) L=0 ∧
      LTI.Chain.centeredLift i (bond h (2*i+1) j) L*P L=0)
    (hparent : ∀ L≥k, P L*LTI.Chain.centeredLift k (1-P k) L=0 ∧
      LTI.Chain.centeredLift k (1-P k) L*P L=0)
    (hparentCap : ∀ L≥k, (1-LTI.Chain.centeredLift k (1-P k) L).PosSemidef)
    (x : ExteriorData A (2*k+t)) (y : ParentEnd A k t (1-P k))
    (hlim : ∀ L, Tendsto (fun r : ℕ => LTI.PeriodicMarginal.marginal
      (wordTensor A (2*L+1)) (wordTensor A r)) atTop (𝓝 (Matrix.of (ω L))))
    (lr ur : ℕ → ℝ) (hlr : Tendsto lr atTop (𝓝 1)) (hur : Tendsto ur atTop (𝓝 1))
    (hB : ∀ᶠ r in atTop, 0≤lr r ∧ 0≤ur r ∧ ∀ v,
      lr r*squaredMass v ≤ squaredMass ((blockMatrix (wordTensor A (r+2))*endpointProduct x.TL x.TR).mulVec v) ∧
      squaredMass ((blockMatrix (wordTensor A (r+2))*endpointProduct x.TL x.TR).mulVec v)≤ur r*squaredMass v) :
    ∃ N0 C, 0<C ∧ LTI.AllLengthRelative.OddComparison h k (1-P k) N0 C := by
  let m := 2*k+t
  let a := localGap h ω*(x.l^2/x.u^2)
  let b := x.u^2/x.l^2
  let e : ℝ := 2*((t+1:ℝ)/y.delta)
  let B : ℝ := (2*(m:ℝ)+2)*b*e
  have ha : 0<a := mul_pos hg (div_pos (sq_pos_of_pos x.lPos) (sq_pos_of_pos x.uPos))
  have hb : 0≤b := div_nonneg (sq_nonneg x.u) (sq_nonneg x.l)
  have hd := y.deltaPos
  have he : 0≤e := mul_nonneg (by norm_num) (div_nonneg (by positivity) hd.le)
  have hM : 0≤2*(m:ℝ)+2 := by positivity
  have hB0 : 0≤B := mul_nonneg (mul_nonneg hM hb) he
  have hground (L : ℕ) (hL : k≤L) : expectation (ω L) (1-P L)=0 :=
    groundDefectOfMarginal A ω L (P L) (hP L) (hPW L hL) (hlim L)
  apply LTI.RelativeCompactness.relativeComparisonFromSewing h ω hu k m (1-P k) (hground k le_rfl)
    P hP hPP (LTI.PhysicalLTIMoments.physicalBondPSD h hp 3 0 (by omega)) hannih hparent hparentCap
    a b B ha hb hB0
  intro L hkL hL
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L≠0)
  have hlen : s+1+m=m+s+1 := by omega
  rw [hlen]
  intro rho hρ hnorm
  have hr := (LTI.Chain.positiveIffPSD _).mp hρ.1
  let Y := endpointSupport A m s y.P y.G y.factor y.herm y.idem
  have hEnd := LTI.PhysicalWindowDefect.rawEndDefectParent k t s (by omega) rho hr hρ.2 (1-P k) y.P
    y.herm y.idem y.delta y.deltaPos y.gap
  change expectation (centeredRestriction (m+s+1) rho k) (1-P k)=1 at hnorm
  rw [hnorm,mul_one] at hEnd
  have hDef : energy (rho.submatrix (oldOdd m s) (oldOdd m s)) (1-Y.P)≤e := by
    dsimp only [Y]
    rw [LTI.PhysicalSewingInstance.endpointSupportProjection]
    exact hEnd
  obtain ⟨R,J,hR,hJ⟩ := prepareInput A m s rho hr (hinj _ (by dsimp [m]; omega))
  let Q := 1-P (s+1)
  have hQ : Q.PosSemidef := LTI.SewingParentSupport.complementPositive _ (hP _) (hPP _)
  have hQc : Q≤1 := by
    apply Matrix.le_iff.mpr
    have h := LTI.SewingParentSupport.projectionPositive _ (hP (s+1)) (hPP (s+1))
    simpa only [Q,sub_sub_cancel] using h
  have hfirst := LTI.PhysicalRelativeBridge.firstMomentBootstrap A h hp hc hh ω hω m s x Y rho hr
    R hR J hJ (hlim (m+s+2)) Q hQ hQc (hground (s+1) hkL) lr ur hlr hur hB e hDef hg.le
  rw [oldInteriorLocalEnergy h m s rho hρ.2] at hfirst
  let E := localValue (m+s+1) 1 rho (bond h 3 0)
  have hE : 0≤E := by
    dsimp [E]
    rw [LTI.RelativeSelection.centeredBondZero h (m+s+1) rho hρ.2 (by omega)]
    exact LTI.Chain.expectationPSDNonneg _ _ hr (LTI.PhysicalLTIMoments.physicalBondPSD h hp _ 0 (by omega))
  have hcount : (2*(s:ℝ)+2)≤2*((m+s+1:ℕ):ℝ)+1 := by
    push_cast
    linarith [show 0≤(m:ℝ) by positivity]
  change a*expectation (centeredRestriction (m+s+1) rho (s+1)) Q≤b*(2*((m+s+1:ℕ):ℝ)+1)*E+B
  calc
    _ ≤ b*(2*(s:ℝ)+2)*E+B := by
      have hs : localGap h ω*(x.l^2/x.u^2) = a := rfl
      have hright : (x.u^2/x.l^2)*((2*(s:ℝ)+2)*E) +
          (2*(m:ℝ)+2)*(x.u^2/x.l^2)*e = b*(2*(s:ℝ)+2)*E+B := by
        dsimp only [b,B]
        ring
      change localGap h ω*(x.l^2/x.u^2)*expectation (centeredRestriction (m+s+1) rho (s+1)) Q ≤
        (x.u^2/x.l^2)*((2*(s:ℝ)+2)*E)+(2*(m:ℝ)+2)*(x.u^2/x.l^2)*e at hfirst
      rw [hs,hright] at hfirst
      exact hfirst
    _ ≤ _ := by
      have he' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcount hb) hE
      linarith only [he']

theorem fixedSDPBound (A : Tensor d D) (h : Mat (d × d) (d × d))
    (hp : h.PosSemidef) (hc : h≤1) (hcap : h*h≤h)
    (hh : Annihilates h (fun z : d × d => A z.1*A z.2))
    (ω : CenteredFamily d) (hω : InfiniteFF h ω) (hg : 0≤localGap h ω)
    (k t s N0 : ℕ) (hk : 0<k) (hN : N0≤2*k+t+s+1)
    (q : Op d (2*k+1)) (C : ℝ) (hC : 0≤C)
    (hrel : LTI.AllLengthRelative.OddComparison h k q N0 C)
    (x : ExteriorData A (2*k+t)) (y : ParentEnd A k t q)
    (rho : Op d (2*((2*k+t)+s+1)+1)) (hr : DualFeasible h (2*((2*k+t)+s+1)) rho)
    (hinj : Function.Injective (blockMatrix (wordTensor A (2*((2*k+t)+s+1)+1))).mulVecLin)
    (hlim : Tendsto (fun r : ℕ => LTI.PeriodicMarginal.marginal
      (wordTensor A (2*((2*k+t)+s+2)+1)) (wordTensor A r)) atTop (𝓝 (Matrix.of (ω (2*k+t+s+2)))))
    (lr ur : ℕ → ℝ) (hlr : Tendsto lr atTop (𝓝 1)) (hur : Tendsto ur atTop (𝓝 1))
    (hB : ∀ᶠ r in atTop, 0≤lr r ∧ 0≤ur r ∧ ∀ v,
      lr r*squaredMass v ≤ squaredMass ((blockMatrix (wordTensor A (r+2))*endpointProduct x.TL x.TR).mulVec v) ∧
      squaredMass ((blockMatrix (wordTensor A (r+2))*endpointProduct x.TL x.TR).mulVec v)≤ur r*squaredMass v) :
    let m := 2*k+t
    let a := x.l^2/x.u^2
    let b := x.u^2/x.l^2
    let e := 2*((t+1:ℝ)/y.delta)*C
    let E := (2*(m:ℝ)+2)^2*b*e
    let n := 2*(m+s+1)
    let L := (2*s+2:ℝ)
    localGap h ω*a*L≤(Real.sqrt (b*(L*expectation rho (objective h n)+2))+Real.sqrt E)^2 := by
  dsimp only
  let m := 2*k+t
  let n := 2*(m+s+1)
  let a := x.l^2/x.u^2
  let b := x.u^2/x.l^2
  let e := 2*((t+1:ℝ)/y.delta)*C
  let M : ℝ := 2*(m:ℝ)+2
  let Y := endpointSupport A m s y.P y.G y.factor y.herm y.idem
  have hrel' := hrel (m+s+1) hN rho ⟨(LTI.Chain.positiveIffPSD _).mpr hr.1,hr.2.1⟩
  rw [LTI.RelativeSelection.centeredBondZero h (m+s+1) rho hr.2.1 (by omega),hr.2.2,mul_one] at hrel'
  change expectation (centeredRestriction (m+s+1) rho k) q≤C at hrel'
  have hEnd := LTI.PhysicalWindowDefect.rawEndDefectParent k t s (by omega) rho hr.1 hr.2.1 q y.P
    y.herm y.idem y.delta y.deltaPos y.gap
  have hd := y.deltaPos
  have hDef : energy (rho.submatrix (oldOdd m s) (oldOdd m s)) (1-Y.P)≤e := by
    dsimp only [Y]
    rw [LTI.PhysicalSewingInstance.endpointSupportProjection]
    exact hEnd.trans (mul_le_mul_of_nonneg_left hrel'
      (mul_nonneg (by norm_num) (div_nonneg (by positivity) hd.le)))
  obtain ⟨R,J,hR,hJ⟩ := prepareInput A m s rho hr.1 hinj
  let Rho := rho.submatrix (oldOdd m s) (oldOdd m s)
  let B := branches x Rho R J
  let ar := fun r => x.l^2*lr r/x.u^2
  let br := fun r => x.u^2*ur r/x.l^2
  let cr := fun r => M^2*br r*e
  let F := interior (Word d m × Word d m) (innerOperator h s)
  have hF : energy Rho F = (2*s+2:ℝ) := by
    have hpair := LTI.SewingCollar.reindexEnergy (oldOdd m s) rho (oldInterior h m s)
    rw [LTI.PhysicalSewnAction.oldInteriorReindex h m s] at hpair
    change energy Rho F=energy rho (oldInterior h m s) at hpair
    have hsum : oldInterior h m s=∑ j ∈ Finset.range (2*s+2), bond h (n+1) (m+j) :=
      LTI.PhysicalSewnAction.oldInteriorBondSum h m s
    have hcast : ((2*s+2 : ℕ) : ℝ)=(2*s+2:ℝ) := by push_cast <;> ring
    calc
      energy Rho F = energy rho (oldInterior h m s) := hpair
      _ = energy rho (∑ j ∈ Finset.range (2*s+2), bond h (n+1) (m+j)) := congrArg (energy rho) hsum
      _ = ((2*s+2 : ℕ) : ℝ) := LTI.PhysicalLTIMoments.actualInteriorFirstMoment h n m (2*s+2)
        (by dsimp [n]; omega) rho hr
      _ = _ := hcast
  have hF2 : energy Rho (F*F)≤(2*s+2:ℝ)*expectation rho (objective h n)+2 := by
    have hpair := LTI.SewingCollar.reindexEnergy (oldOdd m s) rho (oldInterior h m s*oldInterior h m s)
    have hprod : (oldInterior h m s*oldInterior h m s).submatrix (oldOdd m s) (oldOdd m s) =
        (oldInterior h m s).submatrix (oldOdd m s) (oldOdd m s) *
          (oldInterior h m s).submatrix (oldOdd m s) (oldOdd m s) := by
      rw [Matrix.submatrix_mul_equiv]
    rw [hprod] at hpair
    simp only [LTI.PhysicalSewnAction.oldInteriorReindex] at hpair
    rw [LTI.PhysicalSewnAction.oldInteriorBondSum h m s] at hpair
    change energy Rho (F*F)=_ at hpair
    rw [hpair]
    have h2 := LTI.PhysicalLTIMoments.actualInteriorSecondMoment h hp hcap n m (2*s+2)
      (by dsimp [n,m]; omega) (by omega) (by dsimp [n,m]; omega) (by dsimp [n]; omega) rho hr
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using h2
  obtain ⟨ha,hb⟩ := LTI.WhitenedMassSchedule.fixedEndpointMassLimit x.l x.u x.lPos x.uPos lr ur hlr hur
  have hcr : Tendsto cr atTop (𝓝 (M^2*b*e)) := (hb.const_mul (M^2)).mul_const e
  have hLo : ∀ᶠ r in atTop, ar r*(2*s+2:ℝ)≤energy (channel (rawK A B r) Rho) (sewnHamiltonian h m s r) := by
    filter_upwards [hB] with r hr'
    have z := (LTI.PhysicalSewingInstance.channelBounds A h hp hc hh m s r x Y Rho R (hr.1.submatrix _) J
      (lr r) (ur r) e hr'.1 hr'.2.1 hr'.2.2 hDef).1
    change ar r*energy Rho F≤_ at z
    rwa [hF] at z
  have hHi : ∀ᶠ r in atTop, energy (channel (rawK A B r) Rho) (sewnHamiltonian h m s r*sewnHamiltonian h m s r)≤
      (Real.sqrt (br r*((2*s+2:ℝ)*expectation rho (objective h n)+2))+Real.sqrt (cr r))^2 := by
    filter_upwards [hB] with r hr'
    have z := (LTI.PhysicalSewingInstance.channelBounds A h hp hc hh m s r x Y Rho R (hr.1.submatrix _) J
      (lr r) (ur r) e hr'.1 hr'.2.1 hr'.2.2 hDef).2.2
    change _≤(Real.sqrt (br r*energy Rho (F*F))+Real.sqrt (cr r))^2 at z
    apply z.trans
    have hb' : 0≤br r := div_nonneg (mul_nonneg (sq_nonneg x.u) hr'.2.1) (sq_nonneg x.l)
    have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hF2 hb')
    have hs' : Real.sqrt (br r*energy Rho (F*F)) + Real.sqrt (cr r) ≤
        Real.sqrt (br r*((2*s+2:ℝ)*expectation rho (objective h n)+2)) + Real.sqrt (cr r) := by
      linarith only [hs]
    have hnonneg : 0 ≤ Real.sqrt (br r*energy Rho (F*F)) + Real.sqrt (cr r) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    exact pow_le_pow_left₀ hnonneg hs' 2
  exact LTI.PhysicalSewnAction.actualSewnSecondComparison A h hp hh m s ω hω B hR hJ hlim
    (localGap h ω) a b (M^2*b*e) (2*s+2) (expectation rho (objective h n)) rfl hg ar br cr ha hb hcr hLo hHi

end LTI.PhysicalLowerAssembly

#print axioms LTI.PhysicalLowerAssembly.existsParentEnd
#print axioms LTI.PhysicalLowerAssembly.groundDefectOfMarginal
#print axioms LTI.PhysicalLowerAssembly.prepareInput
#print axioms LTI.PhysicalLowerAssembly.oldInteriorLocalEnergy
#print axioms LTI.PhysicalLowerAssembly.relativeFromFixedData
#print axioms LTI.PhysicalLowerAssembly.fixedSDPBound
