import LTI.PerronWhitening
import LTI.Intertwine
import LTI.SewingGauge
import LTI.PhysicalSewing

/-! Uniform finite-dimensional mass control from actual whitened Gram
convergence. The endpoint length is chosen before the chain length,
and the independent buffer limit uses the same fixed whitening. -/
open Filter
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.WhitenedMassSchedule
open LTI.MPS (squaredMass)
variable {X : Type*} [Fintype X] [DecidableEq X]
abbrev Mat (I J : Type*) := Matrix I J ℂ
set_option maxHeartbeats 2000000

theorem gramMassEventually {Yn : ℕ → Type*} [∀ n, Fintype (Yn n)]
    (W : (n : ℕ) → Mat (Yn n) X)
    (hG : Tendsto (fun n => (W n).conjTranspose*W n) atTop (𝓝 (1 : Mat X X)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ v : X → ℂ,
      (1-ε)*squaredMass v ≤ squaredMass ((W n).mulVec v) ∧
      squaredMass ((W n).mulVec v) ≤ (1+ε)*squaredMass v := by
  let c : ℝ := (Fintype.card X : ℝ)^2
  let δ : ℝ := ε/(c+1)
  have hc : 0 ≤ c := sq_nonneg _
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hd : δ*c ≤ ε := by
    have h := div_mul_cancel₀ ε (show c+1≠0 by linarith)
    change δ*(c+1)=ε at h
    nlinarith only [h,hδ]
  have hentry (i j : X) : Tendsto (fun n => (((W n).conjTranspose*W n-1 : Mat X X)) i j)
      atTop (𝓝 (0 : ℂ)) := by
    have hh := hG.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : Mat X X)) atTop (𝓝 1))
    have he := ((continuous_apply_apply i j).tendsto ((1 : Mat X X)-1)).comp hh
    change Tendsto (fun n => ((W n).conjTranspose*W n-1 : Mat X X) i j)
      atTop (𝓝 (((1 : Mat X X)-1) i j)) at he
    have hz : (1 : Mat X X)-1=0 := sub_self _
    rw [hz,Matrix.zero_apply] at he
    exact he
  have hclose : ∀ᶠ n in atTop, ∀ i j : X, ‖((W n).conjTranspose*W n-1 : Mat X X) i j‖ ≤ δ := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    have h := (hentry i j).eventually (Metric.ball_mem_nhds (0 : ℂ) hδ)
    exact h.mono fun n hn => (by simpa [Metric.mem_ball,dist_zero_right] using hn : ‖((W n).conjTranspose*W n-1 : Mat X X) i j‖ < δ).le
  filter_upwards [hclose] with n hn
  intro v
  have hb := LTI.Intertwine.gramCloseMass (W n) δ hδ.le hn v
  have hv : 0 ≤ squaredMass v := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hl : 1-ε ≤ 1-δ*c := by linarith
  have hu : 1+δ*c ≤ 1+ε := by linarith
  exact ⟨(mul_le_mul_of_nonneg_right hl hv).trans hb.1,
    hb.2.trans (mul_le_mul_of_nonneg_right hu hv)⟩

theorem chooseBlockLengths {Yn : ℕ → Type*} [∀ n, Fintype (Yn n)]
    (W : (n : ℕ) → Mat (Yn n) X)
    (hG : Tendsto (fun n => (W n).conjTranspose*W n) atTop (𝓝 (1 : Mat X X)))
    (ε : ℕ → ℝ) (he : ∀ m, 0 < ε m) (k : ℕ) :
    ∃ M : ℕ → ℕ, (∀ m, k+m ≤ M m) ∧ ∀ m n, M m ≤ n → ∀ v : X → ℂ,
      (1-ε m)*squaredMass v ≤ squaredMass ((W n).mulVec v) ∧
      squaredMass ((W n).mulVec v) ≤ (1+ε m)*squaredMass v := by
  have h (m : ℕ) := eventually_atTop.mp (gramMassEventually W hG (ε m) (he m))
  choose N hN using h
  exact ⟨fun m => max (k+m) (N m),fun m => le_max_left _ _,
    fun m n hn => hN m n ((le_max_right _ _).trans hn)⟩

theorem fixedEndpointMassLimit (l u : ℝ) (hl : 0 < l) (hu : 0 < u)
    (lr ur : ℕ → ℝ) (hlr : Tendsto lr atTop (𝓝 1)) (hur : Tendsto ur atTop (𝓝 1)) :
    Tendsto (fun r => l^2*lr r/u^2) atTop (𝓝 (l^2/u^2)) ∧
    Tendsto (fun r => u^2*ur r/l^2) atTop (𝓝 (u^2/l^2)) := by
  constructor
  · simpa only [mul_one] using (hlr.const_mul (l^2)).div_const (u^2)
  · simpa only [mul_one] using (hur.const_mul (u^2)).div_const (l^2)

theorem endpointRatioLimit (l u : ℕ → ℝ)
    (hl : Tendsto l atTop (𝓝 1)) (hu : Tendsto u atTop (𝓝 1)) :
    Tendsto (fun m => l m^2/u m^2) atTop (𝓝 1) ∧
    Tendsto (fun m => u m^2/l m^2) atTop (𝓝 1) := by
  constructor
  · have h := (hl.pow 2).div (hu.pow 2) (by norm_num : (1:ℝ)^2 ≠ 0)
    change Tendsto (fun m => l m^2/u m^2) atTop (𝓝 ((1:ℝ)^2/(1:ℝ)^2)) at h
    simpa only [one_pow,div_self (one_ne_zero : (1:ℝ) ≠ 0)] using h
  · have h := (hu.pow 2).div (hl.pow 2) (by norm_num : (1:ℝ)^2 ≠ 0)
    change Tendsto (fun m => u m^2/l m^2) atTop (𝓝 ((1:ℝ)^2/(1:ℝ)^2)) at h
    simpa only [one_pow,div_self (one_ne_zero : (1:ℝ) ≠ 0)] using h

theorem actualWhitenedMassSchedule {d D : Type*} [Fintype d] [DecidableEq d]
    [Fintype D] [DecidableEq D] [Nonempty D]
    (A : d → Mat D D) (k : ℕ) (hk : 0 < k)
    (hA : Function.Injective (LTI.PerronMinorization.block (LTI.Transfer.wordTensor A k)).mulVecLin)
    (ε : ℕ → ℝ) (he : ∀ m, 0 < ε m) :
    ∃ (mu : ℝ) (TL TR SL SR : Mat D D) (M : ℕ → ℕ)
      (eta : LTI.PhysicalSewing.End D → ℂ) (c : ℝ),
      0 < mu ∧ TL*SL=1 ∧ SL*TL=1 ∧ TR*SR=1 ∧ SR*TR=1 ∧
      0 < c ∧ squaredMass eta=1 ∧
      Matrix.mulVec (LTI.MPS.tensorBlock (LTI.Transfer.endpointProduct TL TR) (LTI.Transfer.endpointProduct TL TR)) eta =
        (fun z => (c : ℂ)*LTI.MPS.outerBufferVector z) ∧
      (∀ m, k+m ≤ M m) ∧
      (let A' : d → Mat D D := fun a => ((Real.sqrt mu⁻¹ : ℝ) : ℂ) • A a
       let W := fun n => LTI.Transfer.block (LTI.Transfer.wordTensor A' n)*LTI.Transfer.endpointProduct TL TR
       ∀ m n, M m ≤ n → ∀ v : D × D → ℂ,
        (1-ε m)*squaredMass v ≤ squaredMass ((W n).mulVec v) ∧
        squaredMass ((W n).mulVec v) ≤ (1+ε m)*squaredMass v) := by
  obtain ⟨mu,TL,TR,SL,SR,hmu,hL,hSL,hR,hSR,hG⟩ :=
    LTI.PerronWhitening.injectiveWhitenedGramLimit A k hk hA
  let A' : d → Mat D D := fun a => ((Real.sqrt mu⁻¹ : ℝ) : ℂ) • A a
  let T := LTI.Transfer.endpointProduct TL TR
  let W := fun n => LTI.Transfer.block (LTI.Transfer.wordTensor A' n)*T
  have hg : Tendsto (fun n => (W n).conjTranspose*W n) atTop (𝓝 (1 : Mat (D × D) (D × D))) := by
    simpa only [W,Matrix.conjTranspose_mul,Matrix.mul_assoc] using hG
  obtain ⟨M,hM,hbound⟩ := chooseBlockLengths W hg ε he k
  obtain ⟨eta,c,hc,heta,hreset⟩ := LTI.SewingGauge.actualReset TL TR SL SR hL hR
  exact ⟨mu,TL,TR,SL,SR,M,eta,c,hmu,hL,hSL,hR,hSR,hc,heta,hreset,hM,hbound⟩
end LTI.WhitenedMassSchedule

#print axioms LTI.WhitenedMassSchedule.gramMassEventually
#print axioms LTI.WhitenedMassSchedule.chooseBlockLengths
#print axioms LTI.WhitenedMassSchedule.fixedEndpointMassLimit
#print axioms LTI.WhitenedMassSchedule.endpointRatioLimit
#print axioms LTI.WhitenedMassSchedule.actualWhitenedMassSchedule
