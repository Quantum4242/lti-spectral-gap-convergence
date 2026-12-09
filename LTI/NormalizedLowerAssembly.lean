import LTI.CenteredMPSSupport
import LTI.WhitenedMassSchedule
import LTI.SewingGauge
import LTI.PerronMass
import LTI.PhysicalLowerAssembly
import LTI.SpectralConvergenceBridge

/-! Construct all lower-bound constants from one normalized tensor. -/
open Filter
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.NormalizedLowerAssembly
open LTI.Chain (Op Word CenteredFamily InfiniteFF expectation)
open LTI.Transfer (Tensor wordTensor endpointProduct Pair)
open LTI.MPS (blockMatrix squaredMass Annihilates)
open LTI.PhysicalSewingInstance (ExteriorData)
open LTI.PhysicalLowerAssembly (ParentEnd)
open LTI.PhysicalRayleighUpper (localGap)
open LTI.ExactSDP (primalValue)
variable {d D : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype D] [DecidableEq D] [Nonempty D]
abbrev Mat (X Y : Type*) := Matrix X Y ℂ
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 400000

theorem bufferMassSequence (A : Tensor d D) (T : Mat (Pair D) (Pair D))
    (hW : Tendsto (fun n : ℕ => (blockMatrix (wordTensor A n)*T).conjTranspose*
      (blockMatrix (wordTensor A n)*T)) atTop (𝓝 (1 : Mat (Pair D) (Pair D)))) :
    ∃ lr ur : ℕ → ℝ, Tendsto lr atTop (𝓝 1) ∧ Tendsto ur atTop (𝓝 1) ∧
      ∀ᶠ r in atTop, 0≤lr r ∧ 0≤ur r ∧ ∀ v,
        lr r*squaredMass v ≤ squaredMass ((blockMatrix (wordTensor A (r+2))*T).mulVec v) ∧
        squaredMass ((blockMatrix (wordTensor A (r+2))*T).mulVec v)≤ur r*squaredMass v := by
  let W : (r : ℕ) → Mat (Word d (r+2)) (Pair D) :=
    fun r => blockMatrix (wordTensor A (r+2))*T
  let δ : ℕ → ℝ := fun r => ∑ i : Pair D, ∑ j : Pair D, ‖((W r).conjTranspose * W r - 1 : Mat (Pair D) (Pair D)) i j‖
  let c : ℝ := (Fintype.card (Pair D) : ℝ)^2
  have hshift : Tendsto (fun r : ℕ => r+2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [eventually_ge_atTop n] with r hr
    omega
  have hg : Tendsto (fun r => (W r).conjTranspose*W r) atTop (𝓝 (1 : Mat (Pair D) (Pair D))) := hW.comp hshift
  have hentry (i j : Pair D) : Continuous (fun H : Mat (Pair D) (Pair D) => ‖(H - 1 : Mat (Pair D) (Pair D)) i j‖) := by
    change Continuous (fun H : Mat (Pair D) (Pair D) => ‖H i j-(1 : Mat (Pair D) (Pair D)) i j‖)
    have hcoord : Continuous (fun H : Mat (Pair D) (Pair D) => H i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact (hcoord.sub continuous_const).norm
  have hcont : Continuous (fun H : Mat (Pair D) (Pair D) => ∑ i : Pair D, ∑ j : Pair D, ‖(H - 1 : Mat (Pair D) (Pair D)) i j‖) := by
    first
    | exact continuous_finset_sum _ (fun i _ => continuous_finset_sum _ (fun j _ => hentry i j))
    | exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ => hentry i j))
    | fun_prop
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have ht := (hcont.tendsto (1 : Mat (Pair D) (Pair D))).comp hg
    simpa only [δ,Function.comp_def,sub_self,Matrix.zero_apply,norm_zero,Finset.sum_const_zero] using ht
  let lr := fun r => 1-δ r*c
  let ur := fun r => 1+δ r*c
  have hl : Tendsto lr atTop (𝓝 1) := by
    simpa only [lr,zero_mul,sub_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).sub (hδ.mul_const c)
  have hu : Tendsto ur atTop (𝓝 1) := by
    simpa only [ur,zero_mul,add_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).add (hδ.mul_const c)
  refine ⟨lr,ur,hl,hu,?_⟩
  filter_upwards [hl.eventually (lt_mem_nhds zero_lt_one),hu.eventually (lt_mem_nhds zero_lt_one)] with r hl' hu'
  refine ⟨hl'.le,hu'.le,?_⟩
  intro v
  have hd : 0≤δ r := by dsimp [δ]; positivity
  have he (i j : Pair D) : ‖((W r).conjTranspose * W r - 1 : Mat (Pair D) (Pair D)) i j‖≤δ r := by
    dsimp only [δ]
    calc
      _ ≤ ∑ k : Pair D, ‖((W r).conjTranspose * W r - 1 : Mat (Pair D) (Pair D)) i k‖ :=
        Finset.single_le_sum (f := fun k : Pair D => ‖((W r).conjTranspose * W r - 1 : Mat (Pair D) (Pair D)) i k‖)
          (fun k _ => norm_nonneg _) (Finset.mem_univ j)
      _ ≤ _ := Finset.single_le_sum
        (f := fun k : Pair D => ∑ a : Pair D, ‖((W r).conjTranspose * W r - 1 : Mat (Pair D) (Pair D)) k a‖)
        (fun k _ => Finset.sum_nonneg (fun a _ => norm_nonneg _)) (Finset.mem_univ i)
  exact LTI.Intertwine.gramCloseMass (W r) (δ r) hd he v

theorem ungaugeInjective {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (W : Mat Y X) (T S : Mat X X) (hTS : T*S=1)
    (h : Function.Injective (W*T).mulVecLin) : Function.Injective W.mulVecLin := by
  intro v w hvw
  have hWTS : (W*T)*S=W := by rw [Matrix.mul_assoc,hTS,Matrix.mul_one]
  have hv : (W*T).mulVec (S.mulVec v)=W.mulVec v := by
    rw [Matrix.mulVec_mulVec,hWTS]
  have hw : (W*T).mulVec (S.mulVec w)=W.mulVec w := by
    rw [Matrix.mulVec_mulVec,hWTS]
  have he : (W*T).mulVecLin (S.mulVec v)=(W*T).mulVecLin (S.mulVec w) := by
    change (W*T).mulVec (S.mulVec v)=(W*T).mulVec (S.mulVec w)
    rw [hv,hw]
    exact hvw
  have hh : T.mulVec (S.mulVec v)=T.mulVec (S.mulVec w) :=
    congrArg (fun z : X → ℂ => T.mulVec z) (h he)
  simpa only [Matrix.mulVec_mulVec,hTS,Matrix.one_mulVec] using hh

theorem eventuallyInjective (A : Tensor d D) (T S : Mat (Pair D) (Pair D)) (hTS : T*S=1)
    (hW : Tendsto (fun n : ℕ => (blockMatrix (wordTensor A n)*T).conjTranspose*
      (blockMatrix (wordTensor A n)*T)) atTop (𝓝 (1 : Mat (Pair D) (Pair D)))) :
    ∃ k : ℕ, 0<k ∧ ∀ n≥2*k, Function.Injective (blockMatrix (wordTensor A n)).mulVecLin := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (LTI.WhitenedMassSchedule.gramMassEventually
    (fun n => blockMatrix (wordTensor A n)*T) hW (1/2) (by norm_num))
  refine ⟨N+1,by omega,?_⟩
  intro n hn
  apply ungaugeInjective _ T S hTS
  apply LTI.PerronMass.massBoundInjective _ (1/2) (by norm_num)
  intro v
  have he := (hN n (by omega) v).1
  norm_num at he ⊢
  exact he

theorem positiveLowerFromData (A : Tensor d D) (h : Mat (d × d) (d × d))
    (hp : h.PosSemidef) (hc : h≤1) (hcap : h*h≤h) (hNZ : h≠0)
    (hh : Annihilates h (fun z : d × d => A z.1*A z.2))
    (ω : CenteredFamily d) (hω : InfiniteFF h ω) (hg : 0≤localGap h ω)
    (k : ℕ) (hk : 0<k)
    (hinj : ∀ n≥2*k, Function.Injective (blockMatrix (wordTensor A n)).mulVecLin)
    (q : Op d (2*k+1)) (N0 : ℕ) (C : ℝ) (hC : 0<C)
    (hrel : LTI.AllLengthRelative.OddComparison h k q N0 C)
    (t : ℕ → ℕ) (x : (i : ℕ) → ExteriorData A (2*k+t i)) (y : (i : ℕ) → ParentEnd A k (t i) q)
    (hl : Tendsto (fun i => (x i).l) atTop (𝓝 1)) (hu : Tendsto (fun i => (x i).u) atTop (𝓝 1))
    (hlim : ∀ L, Tendsto (fun r : ℕ => LTI.PeriodicMarginal.marginal
      (wordTensor A (2*L+1)) (wordTensor A r)) atTop (𝓝 (Matrix.of (ω L))))
    (lr ur : ℕ → ℝ) (hlr : Tendsto lr atTop (𝓝 1)) (hur : Tendsto ur atTop (𝓝 1))
    (hB : ∀ i, ∀ᶠ r in atTop, 0≤lr r ∧ 0≤ur r ∧ ∀ v,
      lr r*squaredMass v ≤ squaredMass ((blockMatrix (wordTensor A (r+2))*endpointProduct (x i).TL (x i).TR).mulVec v) ∧
      squaredMass ((blockMatrix (wordTensor A (r+2))*endpointProduct (x i).TL (x i).TR).mulVec v)≤ur r*squaredMass v) :
    ∀ ε>0, ∃ N : ℕ, ∀ n≥N, localGap h ω-ε≤primalValue h n := by
  let M := fun i => 2*k+t i
  let a := fun i => (x i).l^2/(x i).u^2
  let b := fun i => (x i).u^2/(x i).l^2
  let E := fun i => (2*(M i:ℝ)+2)^2*b i*(2*((t i+1:ℝ)/(y i).delta)*C)
  let τ := fun i : ℕ => 1/((i:ℝ)+1)
  obtain ⟨ha,hb⟩ := LTI.WhitenedMassSchedule.endpointRatioLimit (fun i => (x i).l) (fun i => (x i).u) hl hu
  have hS : LTI.PhysicalConvergence.SewnBoundAlong h (localGap h ω) (fun n => 2*n) M a b E := by
    intro i
    filter_upwards [eventually_ge_atTop (max N0 (M i+1))] with n hn
    have hn0 := (le_max_left N0 (M i+1)).trans hn
    have hnM := (le_max_right N0 (M i+1)).trans hn
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hnM
    have hn' : n=M i+s+1 := by omega
    have hN : N0≤M i+s+1 := by omega
    clear hs
    subst n
    intro rho hr
    have hfixed := LTI.PhysicalLowerAssembly.fixedSDPBound A h hp hc hcap hh ω hω hg
      k (t i) s N0 hk hN q C hC.le hrel (x i) (y i) rho hr (hinj _ (by omega))
      (hlim (M i+s+2)) lr ur hlr hur (hB i)
    have hL : 2*(M i+s+1)-2*M i=2*s+2 := by omega
    have hLc : ((2*(M i+s+1)-2*M i : ℕ) : ℝ)=(2*s+2:ℝ) := by
      rw [hL]
      push_cast <;> ring
    change localGap h ω*a i*((2*(M i+s+1)-2*M i : ℕ):ℝ) ≤
      (Real.sqrt (b i*(((2*(M i+s+1)-2*M i : ℕ):ℝ)*
        expectation rho (LTI.ExactSDP.objective h (2*(M i+s+1)))+2)) + Real.sqrt (E i))^2
    rw [hLc]
    exact hfixed
  apply LTI.PhysicalConvergence.positiveLowerOddVolumes h hp hNZ hcap (localGap h ω) hg M a b E τ
    (fun i => by dsimp [M]; omega)
    (fun i => div_pos (sq_pos_of_pos (x i).uPos) (sq_pos_of_pos (x i).lPos))
    (fun i => by
      have hd : 0<(y i).delta := (y i).deltaPos
      have hb0 : 0≤b i := div_nonneg (sq_nonneg (x i).u) (sq_nonneg (x i).l)
      have hconst : 0≤2*((t i+1:ℝ)/(y i).delta)*C :=
        mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (by positivity) hd.le)) hC.le
      exact mul_nonneg (mul_nonneg (sq_nonneg (2*(M i:ℝ)+2)) hb0) hconst)
    (fun i => by dsimp [τ]; positivity)
    ha hb tendsto_one_div_add_atTop_nhds_zero_nat hS

theorem unitBeta : ∃ beta : Pair D → ℂ, squaredMass beta=1 := by
  classical
  let j : Pair D := Classical.choice inferInstance
  refine ⟨Pi.single j 1,?_⟩
  unfold squaredMass
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [Pi.single_apply,hi]
  · simp

theorem normalizedPositiveLower (A : Tensor d D) (h : Mat (d × d) (d × d))
    (hp : h.PosSemidef) (hc : h≤1) (hcap : h*h≤h) (hNZ : h≠0)
    (hh : Annihilates h (fun z : d × d => A z.1*A z.2))
    (ω : CenteredFamily d) (hω : InfiniteFF h ω) (hu : ∀ F : CenteredFamily d, InfiniteFF h F → F=ω)
    (TL TR SL SR : Mat D D) (hL : TL*SL=1) (hSL : SL*TL=1) (hR : TR*SR=1) (hSR : SR*TR=1)
    (hW : Tendsto (fun n : ℕ => (blockMatrix (wordTensor A n)*endpointProduct TL TR).conjTranspose*
      (blockMatrix (wordTensor A n)*endpointProduct TL TR)) atTop (𝓝 (1 : Mat (Pair D) (Pair D))))
    (hlim : ∀ L, Tendsto (fun r : ℕ => LTI.PeriodicMarginal.marginal
      (wordTensor A (2*L+1)) (wordTensor A r)) atTop (𝓝 (Matrix.of (ω L))))
    (hg : 0<localGap h ω) : ∀ ε>0, ∃ N : ℕ, ∀ n≥N, localGap h ω-ε≤primalValue h n := by
  classical
  let T := endpointProduct TL TR
  let S := endpointProduct SL SR
  have hTS : T*S=1 := by
    dsimp [T,S]
    rw [LTI.Transfer.endpointProductMul,hL,hR,LTI.Transfer.endpointProductOne]
  obtain ⟨k,hk,hinj⟩ := eventuallyInjective A T S hTS hW
  obtain ⟨P,G,hP,hPP,hPG,hannih,hparent,hparentCap⟩ := LTI.CenteredMPSSupport.centeredProjectionFamily A h hh
    (fun n j hj => LTI.PhysicalLTIMoments.physicalBondPSD h hp n j hj) k (fun L hL => hinj _ (by omega))
  let q := 1-P k
  let ε := fun i : ℕ => (1:ℝ)/((i:ℝ)+2)
  have hε (i : ℕ) : 0<ε i := by dsimp [ε]; positivity
  have hε1 (i : ℕ) : ε i<1 := by
    dsimp [ε]
    apply (div_lt_iff₀ (by positivity : 0<(i:ℝ)+2)).mpr
    nlinarith [show 0≤(i:ℝ) by positivity]
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun i : ℕ => 1/((i:ℝ)+1)) atTop (𝓝 0))
    have hs : Tendsto (fun i : ℕ => i+1) atTop atTop := by
      apply tendsto_atTop.mpr
      intro n
      filter_upwards [eventually_ge_atTop n] with i hi
      omega
    simpa [ε,Function.comp_def,Nat.cast_add,add_assoc,
      show (1:ℝ)+1=2 by norm_num] using h.comp hs
  obtain ⟨t,_,ht⟩ := LTI.WhitenedMassSchedule.chooseBlockLengths
    (fun n => blockMatrix (wordTensor A n)*T) hW ε hε k
  obtain ⟨eta,c,hc',heta,hreset⟩ := LTI.SewingGauge.actualReset TL TR SL SR hL hR
  obtain ⟨beta,hbeta⟩ := unitBeta (D := D)
  have hx (i : ℕ) : ∃ x : ExteriorData A (2*k+t i), x.TL=TL ∧ x.TR=TR ∧ x.l=1-ε i ∧ x.u=1+ε i :=
    LTI.PhysicalSewingInstance.existsExteriorData A (2*k+t i) TL TR SL SR hL hR hSL hSR
      eta beta (c:ℂ) heta hbeta hreset (1-ε i) (1+ε i) (by linarith [hε1 i])
      (by linarith [hε i]) (by linarith [hε i]) (ht i _ (by omega))
  choose x hxL hxR hxl hxu using hx
  have hy (i : ℕ) : Nonempty (ParentEnd A k (t i) q) :=
    LTI.PhysicalLowerAssembly.existsParentEnd A k (t i) hk hinj (P k) (G k) (hP k) (hPP k)
      (hPG k le_rfl).1 (hPG k le_rfl).2
  let y := fun i => Classical.choice (hy i)
  obtain ⟨lr,ur,hlr,hur,hBuffer⟩ := bufferMassSequence A T hW
  have hB (i : ℕ) : ∀ᶠ r in atTop, 0≤lr r ∧ 0≤ur r ∧ ∀ v,
      lr r*squaredMass v ≤ squaredMass ((blockMatrix (wordTensor A (r+2))*endpointProduct (x i).TL (x i).TR).mulVec v) ∧
      squaredMass ((blockMatrix (wordTensor A (r+2))*endpointProduct (x i).TL (x i).TR).mulVec v)≤ur r*squaredMass v := by
    rw [hxL i,hxR i]
    exact hBuffer
  obtain ⟨N0,C,hC,hrel⟩ := LTI.PhysicalLowerAssembly.relativeFromFixedData A h hp hc hh ω hω hu hg
    k (t 0) hk hinj P hP hPP (fun L hL => (hPG L hL).2) hannih hparent hparentCap
    (x 0) (y 0) hlim lr ur hlr hur (hB 0)
  have hl : Tendsto (fun i => (x i).l) atTop (𝓝 1) := by
    simp only [hxl]
    simpa only [sub_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).sub hεlim
  have hu' : Tendsto (fun i => (x i).u) atTop (𝓝 1) := by
    simp only [hxu]
    simpa only [add_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).add hεlim
  exact positiveLowerFromData A h hp hc hcap hNZ hh ω hω hg.le k hk hinj q N0 C hC hrel
    t x y hl hu' hlim lr ur hlr hur hB
end LTI.NormalizedLowerAssembly

#print axioms LTI.NormalizedLowerAssembly.bufferMassSequence
#print axioms LTI.NormalizedLowerAssembly.ungaugeInjective
#print axioms LTI.NormalizedLowerAssembly.eventuallyInjective
#print axioms LTI.NormalizedLowerAssembly.positiveLowerFromData
#print axioms LTI.NormalizedLowerAssembly.unitBeta
#print axioms LTI.NormalizedLowerAssembly.normalizedPositiveLower
