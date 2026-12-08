import Mathlib

/-! Rank-one and Gram-factor minorization for the conjugate-first transfer.
The conversion to positive matrix order and full primitive limit are separate. -/
open scoped BigOperators
namespace LTI.PerronMinorization

variable {D W : Type*} [Fintype D] [Fintype W]

abbrev Mat (X Y : Type*) := Matrix X Y ℂ

noncomputable def mass {X : Type*} [Fintype X] (v : X → ℂ) : ℝ :=
  ∑ x : X, ‖v x‖ ^ 2

def block (A : W → Mat D D) : Mat W (D × D) :=
  Matrix.of fun w ab => A w ab.1 ab.2

def testVector (x y : D → ℂ) : D × D → ℂ :=
  fun ab => y ab.1 * star (x ab.2)

def amplitude (A : W → Mat D D) (w : W) (x y : D → ℂ) : ℂ :=
  ∑ a : D, ∑ b : D, star (y a) * star (A w a b) * x b

theorem testVectorMass (x y : D → ℂ) :
    mass (testVector x y) = mass y * mass x := by
  simp only [mass, testVector, Fintype.sum_prod_type, norm_mul, norm_star,
    mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]

theorem amplitudeBlock (A : W → Mat D D) (w : W) (x y : D → ℂ) :
    amplitude A w x y = star (Matrix.mulVec (block A) (testVector x y) w) := by
  simp only [amplitude, Matrix.mulVec, dotProduct, block, Matrix.of_apply,
    testVector, Fintype.sum_prod_type, star_sum, star_mul, star_star]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem rankOneMinorization (A : W → Mat D D) (l : ℝ)
    (hG : ∀ v, l * mass v ≤ mass (Matrix.mulVec (block A) v))
    (x y : D → ℂ) :
    l * mass x * mass y ≤ ∑ w : W, ‖amplitude A w x y‖ ^ 2 := by
  have h := hG (testVector x y)
  rw [testVectorMass] at h
  have hsum : (∑ w : W, ‖amplitude A w x y‖ ^ 2) =
      mass (Matrix.mulVec (block A) (testVector x y)) := by
    unfold mass
    simp only [amplitudeBlock, norm_star]
  rw [hsum]
  calc
    l * mass x * mass y = l * (mass y * mass x) := by ring
    _ ≤ _ := h

theorem gramMinorization {J : Type*} [Fintype J]
    (A : W → Mat D D) (l : ℝ)
    (hG : ∀ v, l * mass v ≤ mass (Matrix.mulVec (block A) v))
    (B : J → D → ℂ) (y : D → ℂ) :
    l * (∑ j : J, mass (B j)) * mass y ≤
      ∑ j : J, ∑ w : W, ‖amplitude A w (B j) y‖ ^ 2 := by
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_le_sum (fun j _ => rankOneMinorization A l hG (B j) y)

section PSDMinorization

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable [DecidableEq D]
set_option maxHeartbeats 1000000

def conjugateTensor (A : W → Mat D D) (w : W) : Mat D D :=
  Matrix.of fun i j => star (A w i j)

def cpMap (A : W → Mat D D) (X : Mat D D) : Mat D D :=
  ∑ w : W, (conjugateTensor A w * X) * (conjugateTensor A w).conjTranspose

theorem gramQuadratic {J : Type*} [Fintype J] (C : Mat D J) (y : D → ℂ) :
    dotProduct (star y) (Matrix.mulVec (C * C.conjTranspose) y) =
      ((mass (Matrix.mulVec C.conjTranspose y) : ℝ) : ℂ) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have h : (Matrix.vecMul (star y) C) = star (Matrix.mulVec C.conjTranspose y) := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  rw [h]
  simp only [dotProduct, mass, Pi.star_apply, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]
  change _ * (starRingEnd ℂ) _ = _
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem gramColumnAmplitude {J : Type*} [Fintype J]
    (A : W → Mat D D) (B : Mat D J) (w : W) (y : D → ℂ) (j : J) :
    Matrix.mulVec (conjugateTensor A w * B).conjTranspose y j =
      star (amplitude A w (fun b => B b j) y) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    Matrix.mul_apply, conjugateTensor, Matrix.of_apply, amplitude, star_sum,
    star_mul, star_star, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem gramTraceMass {J : Type*} [Fintype J] (B : Mat D J) :
    (Matrix.trace (B * B.conjTranspose)).re =
      ∑ j : J, mass (fun i => B i j) := by
  change Complex.reLm (∑ i : D, ∑ j : J, B i j * star (B i j)) = _
  simp only [map_sum]
  calc
    (∑ i : D, ∑ j : J, Complex.reLm (B i j * star (B i j))) =
        ∑ i : D, ∑ j : J, ‖B i j‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change (B i j * (starRingEnd ℂ) (B i j)).re = _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    _ = _ := Finset.sum_comm

theorem sumQuadratic {K : Type*} [Fintype K] (M : K → Mat D D) (y : D → ℂ) :
    dotProduct (star y) (Matrix.mulVec (∑ k : K, M k) y) =
      ∑ k : K, dotProduct (star y) (Matrix.mulVec (M k) y) := by
  calc
    _ = ∑ i : D, ∑ j : D, ∑ k : K, star (y i) * (M k i j * y j) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
    _ = ∑ i : D, ∑ k : K, ∑ j : D, star (y i) * (M k i j * y j) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ k : K, ∑ i : D, ∑ j : D, star (y i) * (M k i j * y j) := Finset.sum_comm
    _ = _ := by simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]

theorem cpGramQuadratic {J : Type*} [Fintype J]
    (A : W → Mat D D) (B : Mat D J) (y : D → ℂ) :
    dotProduct (star y) (Matrix.mulVec (cpMap A (B * B.conjTranspose)) y) =
      (((∑ j : J, ∑ w : W, ‖amplitude A w (fun b => B b j) y‖ ^ 2) : ℝ) : ℂ) := by
  unfold cpMap
  rw [sumQuadratic]
  have hterm (w : W) :
      (conjugateTensor A w * (B * B.conjTranspose)) * (conjugateTensor A w).conjTranspose =
        (conjugateTensor A w * B) * (conjugateTensor A w * B).conjTranspose := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simp only [hterm, gramQuadratic, mass, gramColumnAmplitude, norm_star, Complex.ofReal_sum]
  exact Finset.sum_comm

theorem cpMinorization (A : W → Mat D D) (l : ℝ) (hl : 0 ≤ l)
    (hG : ∀ v, l * mass v ≤ mass (Matrix.mulVec (block A) v))
    (X : Mat D D) (hX : X.PosSemidef) :
    (cpMap A X - ((l * (Matrix.trace X).re : ℝ) : ℂ) • (1 : Mat D D)).PosSemidef := by
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  let B : Mat D D := C.conjTranspose
  have hB : X = B * B.conjTranspose := by
    simpa [B, Matrix.star_eq_conjTranspose] using hC
  have hCP : (cpMap A X).PosSemidef := by
    unfold cpMap
    exact Matrix.posSemidef_sum _ (fun w _ => hX.mul_mul_conjTranspose_same (conjugateTensor A w))
  have ht : 0 ≤ l * (Matrix.trace X).re :=
    mul_nonneg hl (Complex.nonneg_iff.mp hX.trace_nonneg).1
  have hI : (((l * (Matrix.trace X).re : ℝ) : ℂ) • (1 : Mat D D)).PosSemidef :=
    Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨by simpa using ht, by simp⟩)
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨hCP.isHermitian.sub hI.isHermitian, ?_⟩
  intro y
  rw [Matrix.sub_mulVec, dotProduct_sub, hB, cpGramQuadratic,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
  have hy : dotProduct (star y) y = (mass y : ℂ) := by
    simp only [dotProduct, mass, Pi.star_apply, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm]
    change _ * (starRingEnd ℂ) _ = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hy, gramTraceMass, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  have hb := gramMinorization A l hG (fun j i => B i j) y
  have hr : 0 ≤ (∑ j : D, ∑ w : W, ‖amplitude A w (fun i => B i j) y‖ ^ 2) -
      l * (∑ j : D, mass (fun i => B i j)) * mass y := sub_nonneg.mpr hb
  refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
  · first
    | simpa only [Complex.ofReal_re] using hr
    | simpa only [Complex.ofReal_sub, Complex.sub_re, Complex.ofReal_sum,
        ← Complex.ofReal_pow, Complex.ofReal_re, sub_nonneg] using hb
  · first
    | simp only [Complex.ofReal_im]
    | simp only [Complex.ofReal_sub, Complex.sub_im, Complex.ofReal_sum,
        ← Complex.ofReal_pow, Complex.ofReal_im, Finset.sum_const_zero, sub_zero]

noncomputable def cpLinear (A : W → Mat D D) : Mat D D →ₗ[ℂ] Mat D D where
  toFun := cpMap A
  map_add' X Y := by
    unfold cpMap
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    unfold cpMap
    simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]

theorem cpLinearApply (A : W → Mat D D) (X : Mat D D) :
    cpLinear A X = cpMap A X := rfl

def transferEntries (A : W → Mat D D) : Mat (D × D) (D × D) :=
  Matrix.of fun ac be => ∑ w : W, star (A w ac.1 be.1) * A w ac.2 be.2

theorem cpTransferAction (A : W → Mat D D) (X : Mat D D) (a c : D) :
    cpLinear A X a c =
      Matrix.mulVec (transferEntries A) (fun be : D × D => X be.1 be.2) (a,c) := by
  rw [cpLinearApply]
  calc
    cpMap A X a c = ∑ w : W, ∑ e : D, ∑ b : D,
        (star (A w a b) * X b e) * A w c e := by
      simp only [cpMap, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        conjugateTensor, Matrix.of_apply, star_star, Finset.sum_mul]
    _ = ∑ e : D, ∑ b : D, ∑ w : W,
        (star (A w a b) * X b e) * A w c e := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      exact Finset.sum_comm
    _ = ∑ b : D, ∑ e : D, (∑ w : W, star (A w a b) * A w c e) * X b e := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro w _
      ring
    _ = _ := by
      simp only [transferEntries, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Fintype.sum_prod_type]

theorem cpLinearPositive (A : W → Mat D D) (X : Mat D D) (hX : X.PosSemidef) :
    (cpLinear A X).PosSemidef := by
  rw [cpLinearApply]
  unfold cpMap
  exact Matrix.posSemidef_sum _ (fun w _ => hX.mul_mul_conjTranspose_same (conjugateTensor A w))

theorem cpLinearMinorization (A : W → Mat D D) (l : ℝ) (hl : 0 ≤ l)
    (hG : ∀ v, l * mass v ≤ mass (Matrix.mulVec (block A) v))
    (X : Mat D D) (hX : X.PosSemidef) :
    (cpLinear A X - ((l * (Matrix.trace X).re : ℝ) : ℂ) • (1 : Mat D D)).PosSemidef := by
  rw [cpLinearApply]
  exact cpMinorization A l hl hG X hX

end PSDMinorization

end LTI.PerronMinorization

#print axioms LTI.PerronMinorization.testVectorMass
#print axioms LTI.PerronMinorization.amplitudeBlock
#print axioms LTI.PerronMinorization.rankOneMinorization
#print axioms LTI.PerronMinorization.gramMinorization

#print axioms LTI.PerronMinorization.gramQuadratic
#print axioms LTI.PerronMinorization.gramColumnAmplitude
#print axioms LTI.PerronMinorization.gramTraceMass
#print axioms LTI.PerronMinorization.sumQuadratic
#print axioms LTI.PerronMinorization.cpGramQuadratic
#print axioms LTI.PerronMinorization.cpMinorization
#print axioms LTI.PerronMinorization.cpLinearApply
#print axioms LTI.PerronMinorization.cpTransferAction
#print axioms LTI.PerronMinorization.cpLinearPositive
#print axioms LTI.PerronMinorization.cpLinearMinorization
