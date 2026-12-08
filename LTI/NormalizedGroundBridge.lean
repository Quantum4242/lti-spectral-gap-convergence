import LTI.PhysicalGroundIdentification
import LTI.WhitenedMassSchedule
import LTI.PerronWhitening
import LTI.PhysicalLTIMoments

/-! One Perron normalization for both the ground family and sewing. -/
open Filter
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.NormalizedGroundBridge
open LTI.Transfer (Tensor Pair wordTensor block transfer endpointProduct)
open LTI.Chain (Op Word CenteredFamily InfiniteFF expectation)
open LTI.PerronSeries (iterate)
open LTI.PerronTransferBridge (endpointCoefficient)
open LTI.MPS (Annihilates squaredMass)
variable {d D : Type*} [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D] [Nonempty D]
abbrev Mat (X : Type*) := Matrix X X ℂ
set_option maxHeartbeats 2000000

def scaledTensor (A : Tensor d D) (s : ℂ) : Tensor d D := fun a => s • A a

theorem scaledWord (A : Tensor d D) (s : ℂ) (n : ℕ) (x : Word d n) :
    wordTensor (scaledTensor A s) n x = s^n • wordTensor A n x := by
  induction n with
  | zero => simp [wordTensor]
  | succ n ih =>
    simp only [wordTensor, scaledTensor]
    rw [ih (fun i : Fin n => x i.succ), Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_succ']

theorem scaledBlock (A : Tensor d D) (s : ℂ) (n : ℕ) :
    block (wordTensor (scaledTensor A s) n) = s^n • block (wordTensor A n) := by
  ext x ab
  simp only [block, Matrix.of_apply, scaledWord, Matrix.smul_apply]

theorem scaledInjective (A : Tensor d D) (s : ℂ) (hs : s ≠ 0) (n : ℕ)
    (hA : Function.Injective (block (wordTensor A n)).mulVecLin) :
    Function.Injective (block (wordTensor (scaledTensor A s) n)).mulVecLin := by
  intro x y hxy
  have he : (s^n : ℂ) • (block (wordTensor A n)).mulVec x =
      (s^n : ℂ) • (block (wordTensor A n)).mulVec y := by
    change (block (wordTensor (scaledTensor A s) n)).mulVec x =
      (block (wordTensor (scaledTensor A s) n)).mulVec y at hxy
    rw [scaledBlock, Matrix.smul_mulVec, Matrix.smul_mulVec] at hxy
    exact hxy
  apply hA
  funext i
  have hi := congrFun he i
  change s^n * (block (wordTensor A n)).mulVec x i =
      s^n * (block (wordTensor A n)).mulVec y i at hi
  exact mul_left_cancel₀ (pow_ne_zero n hs) hi

theorem scaledAnnihilation (A : Tensor d D) (s : ℂ) (h : Mat (d × d))
    (hh : Annihilates h (fun x : d × d => A x.1*A x.2)) :
    Annihilates h (fun x : d × d => scaledTensor A s x.1*scaledTensor A s x.2) := by
  intro p a b
  simp only [scaledTensor, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply, smul_eq_mul]
  calc
    _ = (s*s)*(∑ x : d × d, h p x*(A x.1*A x.2) a b) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = 0 := by rw [hh p a b, mul_zero]

theorem normalizedJointLimits (A : Tensor d D) (k : ℕ) (hk : 0 < k)
    (hA : Function.Injective (block (wordTensor A k)).mulVecLin) :
    ∃ (mu : ℝ) (R Q TL TR SL SR : Mat D), 0 < mu ∧
      TL*SL=1 ∧ SL*TL=1 ∧ TR*SR=1 ∧ SR*TR=1 ∧
      (let A' := scaledTensor A ((Real.sqrt mu⁻¹ : ℝ) : ℂ)
       let T := endpointProduct TL TR
       let C : Mat (Pair D) := Matrix.of fun ac bd => R ac.1 ac.2*Q bd.1 bd.2
       Tendsto (fun n : ℕ => (transfer A')^n) atTop (𝓝 C) ∧ Matrix.trace C=1 ∧
       Tendsto (fun n : ℕ => (block (wordTensor A' n)).conjTranspose*block (wordTensor A' n))
         atTop (𝓝 (endpointProduct R Q)) ∧
       Tendsto (fun n : ℕ => (block (wordTensor A' n)*T).conjTranspose*(block (wordTensor A' n)*T))
         atTop (𝓝 (1 : Mat (Pair D)))) := by
  obtain ⟨mu,r,eta,R,F,hmu,hr,heta,hR,htR,hlo,he,hlim,hF⟩ :=
    LTI.PerronAssembly.injectiveSiteLimit A k hk hA
  let Q := endpointCoefficient F
  let A' := scaledTensor A ((Real.sqrt mu⁻¹ : ℝ) : ℂ)
  have hfix : (((mu⁻¹ : ℝ) : ℂ) • LTI.PerronMinorization.cpLinear A) R=R := by
    change ((mu⁻¹ : ℝ) : ℂ) • LTI.PerronMinorization.cpLinear A R=R
    rw [he,smul_smul,← Complex.ofReal_mul,inv_mul_cancel₀ (ne_of_gt hmu),Complex.ofReal_one,one_smul]
  have hFR := LTI.PeriodicMarginal.fixedCoefficient _ R F hfix htR (hlim R)
  have htrace : Matrix.trace (Matrix.of fun (ac : Pair D) (bd : Pair D) => R ac.1 ac.2*Q bd.1 bd.2)=1 :=
    (LTI.PeriodicMarginal.rankOneTrace R F).trans hFR
  have hscale : transfer A' = ((mu⁻¹ : ℝ) : ℂ) • transfer A := by
    unfold A' scaledTensor
    rw [LTI.PerronTransferBridge.rescaleTransfer,Real.sq_sqrt (inv_nonneg.mpr hmu.le)]
  have hT := LTI.PerronTransferBridge.transferRankOneLimit A ((mu⁻¹ : ℝ) : ℂ) R F hlim
  rw [← hscale] at hT
  have hG := LTI.PerronWhitening.actualGramLimit A mu hmu R F hlim
  have hGpos : (endpointProduct R Q).PosSemidef := by
    apply Matrix.posSemidef_is_closed.mem_of_tendsto hG
    exact Eventually.of_forall fun n => Matrix.posSemidef_conjTranspose_mul_self _
  have hQ := LTI.PerronWhitening.coefficientPositive R Q r hr hlo hGpos
  obtain ⟨TL,SL,hL,hLS,hSL⟩ := LTI.PerronWhitening.whiteningExists R
    (LTI.PerronWhitening.strictCapPosDef R r hr hlo)
  obtain ⟨TR,SR,hRR,hRS,hSR⟩ := LTI.PerronWhitening.whiteningExists Q
    (LTI.PerronWhitening.coefficientStrict F eta heta hQ hF)
  have hW := LTI.PerronTransferBridge.normalizedWordGramLimit A mu hmu R TL TR F hL hRR hlim
  refine ⟨mu,R,Q,TL,TR,SL,SR,hmu,hLS,hSL,hRS,hSR,?_,htrace,?_,?_⟩
  · exact hT
  · exact hG
  · change Tendsto (fun n : ℕ =>
      (block (wordTensor (fun w => ((Real.sqrt mu⁻¹ : ℝ) : ℂ) • A w) n) *
        endpointProduct TL TR).conjTranspose *
      (block (wordTensor (fun w => ((Real.sqrt mu⁻¹ : ℝ) : ℂ) • A w) n) *
        endpointProduct TL TR)) atTop (𝓝 (1 : Mat (Pair D)))
    simpa only [Matrix.conjTranspose_mul,Matrix.mul_assoc] using hW

theorem normalizedGroundAndMass (A : Tensor d D) (k : ℕ) (hk : 0 < k)
    (hA : Function.Injective (block (wordTensor A k)).mulVecLin)
    (h : Mat (d × d)) (hp : h.PosSemidef)
    (hh : Annihilates h (fun x : d × d => A x.1*A x.2))
    (omega : CenteredFamily d) (hu : ∀ F : CenteredFamily d, InfiniteFF h F → F=omega)
    (ε : ℕ → ℝ) (he : ∀ m, 0 < ε m) :
    ∃ (mu : ℝ) (TL TR SL SR : Mat D) (M : ℕ → ℕ)
      (eta : LTI.PhysicalSewing.End D → ℂ) (c : ℝ),
      0 < mu ∧ TL*SL=1 ∧ SL*TL=1 ∧ TR*SR=1 ∧ SR*TR=1 ∧
      0 < c ∧ squaredMass eta=1 ∧
      Matrix.mulVec (LTI.MPS.tensorBlock (endpointProduct TL TR) (endpointProduct TL TR)) eta =
        (fun z => (c : ℂ)*LTI.MPS.outerBufferVector z) ∧
      (∀ m, k+m ≤ M m) ∧
      (let A' := scaledTensor A ((Real.sqrt mu⁻¹ : ℝ) : ℂ)
       let W := fun n => block (wordTensor A' n)*endpointProduct TL TR
       Annihilates h (fun x : d × d => A' x.1*A' x.2) ∧
       (∀ m, Tendsto (fun r : ℕ => LTI.PeriodicMarginal.marginal (wordTensor A' (2*m+1))
          (wordTensor A' r)) atTop (𝓝 (omega m))) ∧
       (∀ m n, M m ≤ n → ∀ v : Pair D → ℂ,
         (1-ε m)*squaredMass v ≤ squaredMass ((W n).mulVec v) ∧
         squaredMass ((W n).mulVec v) ≤ (1+ε m)*squaredMass v)) := by
  obtain ⟨mu,R,Q,TL,TR,SL,SR,hmu,hL,hSL,hR,hSR,hT,htr,hG,hW⟩ := normalizedJointLimits A k hk hA
  let A' := scaledTensor A ((Real.sqrt mu⁻¹ : ℝ) : ℂ)
  let W := fun n => block (wordTensor A' n)*endpointProduct TL TR
  have htn := (LTI.PerronCompact.traceContinuous.tendsto _).comp hT
  rw [htr] at htn
  have hff := scaledAnnihilation A ((Real.sqrt mu⁻¹ : ℝ) : ℂ) h hh
  have hground (m : ℕ) := LTI.PhysicalGroundIdentification.identifyGroundMarginal A'
    (endpointProduct R Q) hG htn h hff
    (fun l j hj => LTI.PhysicalLTIMoments.physicalBondPSD h hp l j hj) omega hu m
  obtain ⟨M,hM,hmass⟩ := LTI.WhitenedMassSchedule.chooseBlockLengths W hW ε he k
  obtain ⟨eta,c,hc,heta,hreset⟩ := LTI.SewingGauge.actualReset TL TR SL SR hL hR
  exact ⟨mu,TL,TR,SL,SR,M,eta,c,hmu,hL,hSL,hR,hSR,hc,heta,hreset,hM,hff,hground,hmass⟩
end LTI.NormalizedGroundBridge

#print axioms LTI.NormalizedGroundBridge.scaledWord
#print axioms LTI.NormalizedGroundBridge.scaledBlock
#print axioms LTI.NormalizedGroundBridge.scaledInjective
#print axioms LTI.NormalizedGroundBridge.scaledAnnihilation
#print axioms LTI.NormalizedGroundBridge.normalizedJointLimits
#print axioms LTI.NormalizedGroundBridge.normalizedGroundAndMass
