import LTI.PerronAssembly
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
open Filter
namespace LTI.PerronWhitening
open LTI.PerronCompact (Mat)
open LTI.PerronSeries (iterate)
open LTI.PerronTransferBridge (endpointCoefficient)
variable {D d : Type*} [Fintype D] [DecidableEq D] [Nonempty D] [Fintype d]
set_option maxHeartbeats 1000000

theorem strictCapPosDef (X : Mat D) (r : ℝ) (hr : 0 < r)
    (hx : (r : ℂ) • (1 : Mat D) ≤ X) : X.PosDef := by
  have hc : 0 < (r : ℂ) := by
    exact lt_of_le_of_ne (Complex.nonneg_iff.mpr ⟨by simpa using hr.le, by simp⟩)
      (by exact_mod_cast (ne_of_gt hr).symm)
  have h := (Matrix.PosDef.one.smul hc).add_posSemidef (Matrix.le_iff.mp hx)
  convert h using 1 <;> abel

def coefficientInput (y : D → ℂ) : Mat D :=
  Matrix.of fun b c => star (y b) * y c

theorem coefficientInputPositive (y : D → ℂ) : (coefficientInput y).PosSemidef := by
  let B : Matrix D Unit ℂ := Matrix.of fun b _ => star (y b)
  have h : coefficientInput y = B * B.conjTranspose := by
    ext b c
    simp [coefficientInput, B, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [h]
  exact Matrix.posSemidef_self_mul_conjTranspose B

theorem coefficientInputTrace (y : D → ℂ) :
    (Matrix.trace (coefficientInput y)).re = ∑ i : D, ‖y i‖ ^ 2 := by
  change Complex.reLm (∑ i : D, star (y i) * y i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ((starRingEnd ℂ) (y i) * y i).re = _
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

theorem coefficientQuadratic (F : Mat D →ₗ[ℂ] ℂ) (y : D → ℂ) :
    dotProduct (star y) (Matrix.mulVec (endpointCoefficient F) y) =
      F (coefficientInput y) := by
  have h : coefficientInput y = ∑ b : D, ∑ c : D,
      (star (y b) * y c) • Matrix.single b c (1 : ℂ) := by
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
    exact Matrix.matrix_eq_sum_single (coefficientInput y)
  rw [h]
  simp only [map_sum, map_smul, smul_eq_mul, dotProduct, Matrix.mulVec,
    endpointCoefficient, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem actualGramLimit (A : d → Mat D) (mu : ℝ) (hmu : 0 < mu)
    (R : Mat D) (F : Mat D →ₗ[ℂ] ℂ)
    (hlim : ∀ X, Tendsto (iterate (((mu⁻¹ : ℝ) : ℂ) • LTI.PerronMinorization.cpLinear A) X)
      atTop (𝓝 (F X • R))) :
    let A' : d → Mat D := fun w => ((Real.sqrt mu⁻¹ : ℝ) : ℂ) • A w
    Tendsto (fun n : ℕ => (LTI.Transfer.block (LTI.Transfer.wordTensor A' n)).conjTranspose *
      LTI.Transfer.block (LTI.Transfer.wordTensor A' n)) atTop
      (𝓝 (LTI.Transfer.endpointProduct R (endpointCoefficient F))) := by
  dsimp only
  let A' : d → Mat D := fun w => ((Real.sqrt mu⁻¹ : ℝ) : ℂ) • A w
  have hs : LTI.Transfer.transfer A' = ((mu⁻¹ : ℝ) : ℂ) • LTI.Transfer.transfer A := by
    change LTI.Transfer.transfer (fun w => ((Real.sqrt mu⁻¹ : ℝ) : ℂ) • A w) = _
    rw [LTI.PerronTransferBridge.rescaleTransfer, Real.sq_sqrt (inv_nonneg.mpr hmu.le)]
  have h := LTI.PerronTransferBridge.transferRankOneLimit A ((mu⁻¹ : ℝ) : ℂ) R F hlim
  rw [← hs] at h
  have hc := ((LTI.Transfer.whitenReshuffleContinuous (1 : Mat (D × D))).tendsto _).comp h
  change Tendsto (fun n : ℕ => (1 : Mat (D × D)).conjTranspose *
    LTI.Transfer.reshuffle ((LTI.Transfer.transfer A')^n) * 1) atTop
    (𝓝 ((1 : Mat (D × D)).conjTranspose *
      LTI.Transfer.reshuffle (Matrix.of fun (ac : D × D) (bd : D × D) =>
        R ac.1 ac.2 * endpointCoefficient F bd.1 bd.2) * 1)) at hc
  simpa only [Matrix.conjTranspose_one, Matrix.one_mul,
    Matrix.mul_one, LTI.Transfer.reshuffleRankOne,
    LTI.Transfer.wordGramPower] using hc

theorem coefficientPositive (R Q : Mat D) (r : ℝ) (hr : 0 < r)
    (hR : (r : ℂ) • (1 : Mat D) ≤ R)
    (hG : (LTI.Transfer.endpointProduct R Q).PosSemidef) : Q.PosSemidef := by
  let a : D := Classical.choice inferInstance
  have hdiag : 0 ≤ (R - (r : ℂ) • (1 : Mat D)) a a :=
    (Matrix.le_iff.mp hR).diag_nonneg
  have hdiag' : r ≤ (R a a).re := by
    have h := (Complex.nonneg_iff.mp hdiag).1
    simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Complex.sub_re] at h
    linarith
  have hreal : (R a a).im = 0 := by
    have h := (Complex.nonneg_iff.mp hdiag).2
    simpa [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Complex.sub_im] using h.symm
  have hpos : 0 < (R a a).re := hr.trans_le hdiag'
  have hs := hG.submatrix (fun b : D => (a,b))
  have he : (LTI.Transfer.endpointProduct R Q).submatrix
      (fun b : D => (a,b)) (fun b : D => (a,b)) = R a a • Q := by
    ext b c
    rfl
  rw [he] at hs
  have ha : R a a = ((R a a).re : ℂ) := by
    apply Complex.ext <;> simp [hreal]
  have hc : 0 ≤ (((R a a).re⁻¹ : ℝ) : ℂ) :=
    Complex.nonneg_iff.mpr ⟨by simpa using inv_nonneg.mpr hpos.le, by simp⟩
  have ht := hs.smul hc
  have hcanc : (((R a a).re⁻¹ : ℝ) : ℂ) * R a a = 1 := by
    calc
      _ = (((R a a).re⁻¹ : ℝ) : ℂ) * ((R a a).re : ℂ) :=
        congrArg (fun z : ℂ => (((R a a).re⁻¹ : ℝ) : ℂ) * z) ha
      _ = 1 := by
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hpos), Complex.ofReal_one]
  rw [smul_smul, hcanc, one_smul] at ht
  exact ht

theorem coefficientStrict (F : Mat D →ₗ[ℂ] ℂ) (eta : ℝ) (heta : 0 < eta)
    (hp : (endpointCoefficient F).PosSemidef)
    (hf : ∀ X : Mat D, X.PosSemidef →
      (F X).im = 0 ∧ eta * (Matrix.trace X).re ≤ (F X).re) :
    (endpointCoefficient F).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨hp.isHermitian, ?_⟩
  intro y hy
  rw [coefficientQuadratic]
  obtain ⟨him, hlow⟩ := hf (coefficientInput y) (coefficientInputPositive y)
  rw [coefficientInputTrace] at hlow
  have hmass : 0 < ∑ i : D, ‖y i‖ ^ 2 := by
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
      by_contra! hh
      apply hy
      ext i
      exact hh i
    have hle : ‖y i‖ ^ 2 ≤ ∑ j : D, ‖y j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j : D => ‖y j‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hn : 0 < ‖y i‖ := norm_pos_iff.mpr hi
    have hs : 0 < ‖y i‖ ^ 2 := by positivity
    exact hs.trans_le hle
  have hpos : 0 < (F (coefficientInput y)).re := (mul_pos heta hmass).trans_le hlow
  apply lt_of_le_of_ne
  · exact Complex.nonneg_iff.mpr ⟨hpos.le, him.symm⟩
  · intro hzero
    have h := congrArg Complex.re hzero
    simp at h
    linarith

theorem whiteningExists (X : Mat D) (hX : X.PosDef) :
    ∃ T S : Mat D, T.conjTranspose * X * T = 1 ∧ T * S = 1 ∧ S * T = 1 := by
  classical
  let e := hX.isHermitian.eigenvalues
  let U : Mat D := hX.isHermitian.eigenvectorUnitary
  let A : Mat D := Matrix.diagonal (fun i => (e i : ℂ))
  let B : Mat D := Matrix.diagonal (fun i => (((Real.sqrt (e i))⁻¹ : ℝ) : ℂ))
  let C : Mat D := Matrix.diagonal (fun i => (Real.sqrt (e i) : ℂ))
  have he (i : D) : 0 < e i := hX.isHermitian.posDef_iff_eigenvalues_pos.mp hX i
  have hu : U * U.conjTranspose = 1 := by
    simpa only [U, Unitary.coe_star, ← Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hX.isHermitian.eigenvectorUnitary
  have huv : U.conjTranspose * U = 1 := by
    simpa only [U, Unitary.coe_star, ← Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hX.isHermitian.eigenvectorUnitary
  have hs : X = U * A * U.conjTranspose := by
    have h := hX.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    change X = U * Matrix.diagonal (RCLike.ofReal ∘ e) * U.conjTranspose at h
    have hA : Matrix.diagonal (RCLike.ofReal ∘ e) = A := by
      apply congrArg Matrix.diagonal
      funext i
      rfl
    rw [hA] at h
    exact h
  have hB : B.conjTranspose = B := by
    ext i j
    by_cases hij : i = j <;> simp [B, Matrix.conjTranspose_apply, Matrix.diagonal_apply, hij, eq_comm]
  have hBC : B*C = 1 := by
    change Matrix.diagonal (fun i : D => (((Real.sqrt (e i))⁻¹ : ℝ) : ℂ)) *
      Matrix.diagonal (fun i : D => (Real.sqrt (e i) : ℂ)) = 1
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact_mod_cast (inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.2 (he i))) :
        (Real.sqrt (e i))⁻¹ * Real.sqrt (e i) = (1 : ℝ))
    · simp [Matrix.diagonal_apply, Matrix.one_apply, hij]
  have hCB : C*B = 1 := by
    change Matrix.diagonal (fun i : D => (Real.sqrt (e i) : ℂ)) *
      Matrix.diagonal (fun i : D => (((Real.sqrt (e i))⁻¹ : ℝ) : ℂ)) = 1
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact_mod_cast (mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.2 (he i))) :
        Real.sqrt (e i) * (Real.sqrt (e i))⁻¹ = (1 : ℝ))
    · simp [Matrix.diagonal_apply, Matrix.one_apply, hij]
  have hCC : C*C = A := by
    change Matrix.diagonal (fun i : D => (Real.sqrt (e i) : ℂ)) *
      Matrix.diagonal (fun i : D => (Real.sqrt (e i) : ℂ)) = _
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [A, Matrix.diagonal_apply_eq]
      exact_mod_cast (show Real.sqrt (e i) * Real.sqrt (e i) = e i from
        Real.mul_self_sqrt (he i).le)
    · simp [A, Matrix.diagonal_apply, hij]
  refine ⟨U*B,C*U.conjTranspose,?_,?_,?_⟩
  · rw [Matrix.conjTranspose_mul, hB, hs, ← hCC]
    calc
      _ = B * (U.conjTranspose * U) * C * C * (U.conjTranspose * U) * B := by
        noncomm_ring
      _ = 1 := by rw [huv]; simp only [Matrix.mul_one, Matrix.one_mul, hBC, hCB]
  · calc
      _ = U * (B*C) * U.conjTranspose := by noncomm_ring
      _ = 1 := by rw [hBC, Matrix.mul_one, hu]
  · calc
      _ = C * (U.conjTranspose * U) * B := by noncomm_ring
      _ = 1 := by rw [huv, Matrix.mul_one, hCB]

theorem injectiveWhitenedGramLimit (A : d → Mat D) (k : ℕ) (hk : 0 < k)
    (hA : Function.Injective (LTI.PerronMinorization.block
      (LTI.Transfer.wordTensor A k)).mulVecLin) :
    ∃ (mu : ℝ) (TL TR SL SR : Mat D), 0 < mu ∧
      TL * SL = 1 ∧ SL * TL = 1 ∧ TR * SR = 1 ∧ SR * TR = 1 ∧
      (let A' : d → Mat D := fun w => ((Real.sqrt mu⁻¹ : ℝ) : ℂ) • A w
       let T := LTI.Transfer.endpointProduct TL TR
       Tendsto (fun n : ℕ => T.conjTranspose *
         ((LTI.Transfer.block (LTI.Transfer.wordTensor A' n)).conjTranspose *
          LTI.Transfer.block (LTI.Transfer.wordTensor A' n)) * T)
         atTop (𝓝 (1 : Mat (D × D)))) := by
  obtain ⟨mu,r,eta,R,F,hmu,hr,heta,hR,htR,hlo,he,hlim,hF⟩ :=
    LTI.PerronAssembly.injectiveSiteLimit A k hk hA
  have hg := actualGramLimit A mu hmu R F hlim
  have hgp : (LTI.Transfer.endpointProduct R (endpointCoefficient F)).PosSemidef := by
    apply Matrix.posSemidef_is_closed.mem_of_tendsto hg
    exact Filter.Eventually.of_forall fun n => Matrix.posSemidef_conjTranspose_mul_self _
  have hQ := coefficientPositive R (endpointCoefficient F) r hr hlo hgp
  obtain ⟨TL,SL,hL,hLS,hSL⟩ := whiteningExists R (strictCapPosDef R r hr hlo)
  obtain ⟨TR,SR,hT,hTS,hST⟩ := whiteningExists (endpointCoefficient F)
    (coefficientStrict F eta heta hQ hF)
  exact ⟨mu,TL,TR,SL,SR,hmu,hLS,hSL,hTS,hST,
    LTI.PerronTransferBridge.normalizedWordGramLimit A mu hmu R TL TR F hL hT hlim⟩

end LTI.PerronWhitening

#print axioms LTI.PerronWhitening.strictCapPosDef
#print axioms LTI.PerronWhitening.coefficientInputPositive
#print axioms LTI.PerronWhitening.coefficientInputTrace
#print axioms LTI.PerronWhitening.coefficientQuadratic
#print axioms LTI.PerronWhitening.actualGramLimit
#print axioms LTI.PerronWhitening.coefficientPositive
#print axioms LTI.PerronWhitening.coefficientStrict
#print axioms LTI.PerronWhitening.whiteningExists
#print axioms LTI.PerronWhitening.injectiveWhitenedGramLimit
