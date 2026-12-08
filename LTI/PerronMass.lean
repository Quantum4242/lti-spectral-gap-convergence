import LTI.PerronWhitening
import LTI.Intertwine
open scoped BigOperators ComplexOrder MatrixOrder Topology
open Filter
namespace LTI.PerronMass
open LTI.Intertwine (squaredMass gramCloseMass)
variable {X : Type*} [Fintype X] [DecidableEq X]
set_option maxHeartbeats 1000000

theorem uniformEntryError (G : ℕ → Matrix X X ℂ)
    (hG : Tendsto G atTop (𝓝 (1 : Matrix X X ℂ)))
    (delta : ℝ) (hd : 0 < delta) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ i j : X, ‖((G n - 1 : Matrix X X ℂ)) i j‖ ≤ delta := by
  have he (i j : X) : ∀ᶠ n : ℕ in atTop, ‖((G n - 1 : Matrix X X ℂ)) i j‖ ≤ delta := by
    have ht := (((continuous_apply j).comp (continuous_apply i)).tendsto
      (1 : Matrix X X ℂ)).comp hG
    have hentry : Tendsto (fun n : ℕ => G n i j) atTop
        (𝓝 ((1 : Matrix X X ℂ) i j)) := ht
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hentry delta hd
    apply eventually_atTop.mpr
    refine ⟨N, fun n hn => ?_⟩
    rw [Matrix.sub_apply, ← dist_eq_norm]
    exact (hN n hn).le
  have hall : ∀ᶠ n : ℕ in atTop, ∀ i j : X, ‖((G n - 1 : Matrix X X ℂ)) i j‖ ≤ delta :=
    eventually_all.mpr (fun i => eventually_all.mpr (fun j => he i j))
  exact eventually_atTop.mp hall

theorem gramLimitMass {Y : ℕ → Type*} [∀ n, Fintype (Y n)]
    (W : (n : ℕ) → Matrix (Y n) X ℂ)
    (hG : Tendsto (fun n => (W n).conjTranspose * W n) atTop
      (𝓝 (1 : Matrix X X ℂ))) (eps : ℝ) (heps : 0 < eps) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ v : X → ℂ,
      (1-eps) * squaredMass v ≤ squaredMass (Matrix.mulVec (W n) v) ∧
      squaredMass (Matrix.mulVec (W n) v) ≤ (1+eps) * squaredMass v := by
  let C : ℝ := (Fintype.card X : ℝ)^2
  have hC : 0 ≤ C := sq_nonneg _
  have hC1 : 0 < 1+C := by linarith
  let delta : ℝ := eps/(1+C)
  have hd : 0 < delta := div_pos heps hC1
  have herr : delta*C ≤ eps := by
    calc
      delta*C ≤ delta*(1+C) := mul_le_mul_of_nonneg_left (by linarith) hd.le
      _ = eps := div_mul_cancel₀ _ (ne_of_gt hC1)
  obtain ⟨N,hN⟩ := uniformEntryError (fun n => (W n).conjTranspose * W n) hG delta hd
  refine ⟨N, fun n hn v => ?_⟩
  have hm : 0 ≤ squaredMass v := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hb := gramCloseMass (W n) delta hd.le (hN n hn) v
  change (1-delta*C) * squaredMass v ≤ squaredMass (Matrix.mulVec (W n) v) ∧
      squaredMass (Matrix.mulVec (W n) v) ≤ (1+delta*C) * squaredMass v at hb
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith) hm).trans hb.1,
    hb.2.trans (mul_le_mul_of_nonneg_right (by linarith) hm)⟩

theorem massBoundInjective {Y : Type*} [Fintype Y] (W : Matrix Y X ℂ)
    (a : ℝ) (ha : 0 < a)
    (hb : ∀ v : X → ℂ, a * squaredMass v ≤ squaredMass (Matrix.mulVec W v)) :
    Function.Injective W.mulVecLin := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro v hv
  have hw : Matrix.mulVec W v = 0 := hv
  change v = 0
  have hz : squaredMass (Matrix.mulVec W v) = 0 := by
    rw [hw]
    simp [squaredMass]
  have hmass : 0 ≤ squaredMass v := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hle := hb v
  rw [hz] at hle
  have hzero : squaredMass v = 0 := by
    by_contra hn
    exact (not_lt_of_ge hle) (mul_pos ha (lt_of_le_of_ne hmass (Ne.symm hn)))
  ext i
  have hi : ‖v i‖^2 ≤ squaredMass v :=
    Finset.single_le_sum (f := fun j : X => ‖v j‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [hzero] at hi
  have hn : ‖v i‖ = 0 := by nlinarith [norm_nonneg (v i)]
  exact norm_eq_zero.mp hn

variable {D d : Type*} [Fintype D] [DecidableEq D] [Nonempty D] [Fintype d]

theorem injectiveWhitenedMass (A : d → Matrix D D ℂ) (k : ℕ) (hk : 0 < k)
    (hA : Function.Injective (LTI.PerronMinorization.block
      (LTI.Transfer.wordTensor A k)).mulVecLin) :
    ∃ (mu : ℝ) (TL TR SL SR : Matrix D D ℂ), 0 < mu ∧
      TL*SL=1 ∧ SL*TL=1 ∧ TR*SR=1 ∧ SR*TR=1 ∧
      (let A' : d → Matrix D D ℂ := fun w => ((Real.sqrt mu⁻¹ : ℝ) : ℂ) • A w
       let W : (n : ℕ) → Matrix (LTI.Transfer.Word d n) (D × D) ℂ := fun n =>
         LTI.Transfer.block (LTI.Transfer.wordTensor A' n) *
           LTI.Transfer.endpointProduct TL TR
       (∀ eps : ℝ, 0 < eps → ∃ N : ℕ, ∀ n ≥ N, ∀ v : D × D → ℂ,
         (1-eps) * squaredMass v ≤ squaredMass (Matrix.mulVec (W n) v) ∧
         squaredMass (Matrix.mulVec (W n) v) ≤ (1+eps) * squaredMass v) ∧
       (∃ N : ℕ, ∀ n ≥ N, Function.Injective (W n).mulVecLin)) := by
  obtain ⟨mu,TL,TR,SL,SR,hmu,hLS,hSL,hRS,hSR,hG⟩ :=
    LTI.PerronWhitening.injectiveWhitenedGramLimit A k hk hA
  let A' : d → Matrix D D ℂ := fun w => ((Real.sqrt mu⁻¹ : ℝ) : ℂ) • A w
  let W : (n : ℕ) → Matrix (LTI.Transfer.Word d n) (D × D) ℂ := fun n =>
    LTI.Transfer.block (LTI.Transfer.wordTensor A' n) *
      LTI.Transfer.endpointProduct TL TR
  have hW : Tendsto (fun n => (W n).conjTranspose * W n) atTop
      (𝓝 (1 : Matrix (D × D) (D × D) ℂ)) := by
    dsimp only [W]
    simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using hG
  refine ⟨mu,TL,TR,SL,SR,hmu,hLS,hSL,hRS,hSR,?_,?_⟩
  · intro eps heps
    exact gramLimitMass W hW eps heps
  · obtain ⟨N,hN⟩ := gramLimitMass W hW (1/2 : ℝ) (by norm_num)
    refine ⟨N,fun n hn => ?_⟩
    exact massBoundInjective (W n) (1-1/2) (by norm_num) (fun v => (hN n hn v).1)
end LTI.PerronMass

#print axioms LTI.PerronMass.uniformEntryError
#print axioms LTI.PerronMass.gramLimitMass
#print axioms LTI.PerronMass.massBoundInjective
#print axioms LTI.PerronMass.injectiveWhitenedMass
