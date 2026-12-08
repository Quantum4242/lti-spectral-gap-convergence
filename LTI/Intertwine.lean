import LTI.PerronMinorization

/-! Rectangular exterior operations, interior locality, and the bridge
from vector mass estimates to positive matrix inequalities. -/
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.Intertwine
variable {X Y I J : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
abbrev Mat (X Y : Type*) := Matrix X Y ℂ
set_option maxHeartbeats 1000000

def exterior [DecidableEq I] (K : Mat Y X) : Mat (Y × I) (X × I) :=
  Matrix.of fun y x => if y.2 = x.2 then K y.1 x.1 else 0

def interior (X : Type*) [DecidableEq X] (H : Mat I I) : Mat (X × I) (X × I) :=
  Matrix.of fun x y => if x.1 = y.1 then H x.2 y.2 else 0

theorem interiorIntertwine [DecidableEq X] [DecidableEq Y] [DecidableEq I]
    (K : Mat Y X) (H : Mat I I) :
    (interior Y H * exterior K : Mat (Y × I) (X × I)) =
      exterior K * interior X H := by
  classical
  ext yi xi
  rcases yi with ⟨y,i⟩
  rcases xi with ⟨x,k⟩
  calc
    (interior Y H * exterior K : Mat (Y × I) (X × I)) (y,i) (x,k) =
        H i k * K y x := by
      change (∑ z : Y × I, (if y = z.1 then H i z.2 else 0) *
        (if z.2 = k then K z.1 x else 0)) = _
      rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
      · simp only [if_pos rfl]
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hj
          simp [hj]
        · simp
      · intro z _ hz
        simp [Ne.symm hz]
      · simp
    _ = K y x * H i k := mul_comm _ _
    _ = (exterior K * interior X H : Mat (Y × I) (X × I)) (y,i) (x,k) := by
      symm
      change (∑ z : X × I, (if i = z.2 then K y z.1 else 0) *
        (if z.1 = x then H z.2 k else 0)) = _
      rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · simp only [if_pos rfl]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          simp [Ne.symm hj]
        · simp
      · intro z _ hz
        simp [hz]
      · simp

def massOperator (K : J → Mat Y X) : Mat X X :=
  ∑ j : J, (K j).conjTranspose * K j

noncomputable def squaredMass {A : Type*} [Fintype A] (v : A → ℂ) : ℝ :=
  ∑ i : A, ‖v i‖ ^ 2

theorem gramQuadratic (K : Mat Y X) (v : X → ℂ) :
    (dotProduct (star v) (Matrix.mulVec (K.conjTranspose * K) v)).re =
      squaredMass (Matrix.mulVec K v) := by
  classical
  have h := congrArg Complex.re (LTI.PerronMinorization.gramQuadratic K.conjTranspose v)
  simpa only [Matrix.conjTranspose_conjTranspose, Complex.ofReal_re,
    LTI.PerronMinorization.mass, squaredMass] using h

theorem sumMulVec (K : J → Mat X X) (v : X → ℂ) :
    Matrix.mulVec (∑ j : J, K j) v = ∑ j : J, Matrix.mulVec (K j) v := by
  ext x
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]

theorem dotSum (v : X → ℂ) (w : J → X → ℂ) :
    dotProduct v (∑ j : J, w j) = ∑ j : J, dotProduct v (w j) := by
  simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem massQuadratic (K : J → Mat Y X) (v : X → ℂ) :
    (dotProduct (star v) (Matrix.mulVec (massOperator K) v)).re =
      ∑ j : J, squaredMass (Matrix.mulVec (K j) v) := by
  unfold massOperator
  rw [sumMulVec, dotSum]
  change Complex.reLm (∑ j : J, dotProduct (star v)
    (Matrix.mulVec ((K j).conjTranspose * K j) v)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl (fun j _ => gramQuadratic (K j) v)

theorem massHermitian (K : J → Mat Y X) : (massOperator K).IsHermitian := by
  unfold massOperator
  exact (Matrix.posSemidef_sum _ (fun j _ => Matrix.posSemidef_conjTranspose_mul_self (K j))).isHermitian

theorem hermitianQuadraticNonneg (A : Mat X X) (hA : A.IsHermitian)
    (h : ∀ v, 0 ≤ (dotProduct (star v) (Matrix.mulVec A v)).re) : A.PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨hA, ?_⟩
  intro v
  apply Complex.nonneg_iff.mpr
  refine ⟨h v, ?_⟩
  have he := hA.star_dotProduct_mulVec_comm v v
  have hi := congrArg Complex.im he
  simp at hi
  linarith

theorem identityQuadratic [DecidableEq X] (a : ℝ) (v : X → ℂ) :
    (dotProduct (star v) (Matrix.mulVec ((a : ℂ) • (1 : Mat X X)) v)).re =
      a * squaredMass v := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have he : dotProduct (star v) v = (squaredMass v : ℂ) := by
    have h := LTI.PerronMinorization.gramQuadratic (1 : Mat X X) v
    simpa only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_mulVec,
      LTI.PerronMinorization.mass, squaredMass] using h
  rw [he, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem subQuadratic (A B : Mat X X) (v : X → ℂ) :
    (dotProduct (star v) (Matrix.mulVec (A-B) v)).re =
      (dotProduct (star v) (Matrix.mulVec A v)).re -
        (dotProduct (star v) (Matrix.mulVec B v)).re := by
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]

theorem massOrder [DecidableEq X] (K : J → Mat Y X) (a b : ℝ)
    (h : ∀ v, a * squaredMass v ≤ ∑ j : J, squaredMass (Matrix.mulVec (K j) v) ∧
      (∑ j : J, squaredMass (Matrix.mulVec (K j) v)) ≤ b * squaredMass v) :
    (a : ℂ) • (1 : Mat X X) ≤ massOperator K ∧
      massOperator K ≤ (b : ℂ) • (1 : Mat X X) := by
  have hs (c : ℝ) : ((c : ℂ) • (1 : Mat X X)).IsHermitian := by
    change ((c : ℂ) • (1 : Mat X X)).conjTranspose = _
    simp
  constructor
  · apply Matrix.le_iff.mpr
    apply hermitianQuadraticNonneg
    · change (massOperator K - (a : ℂ) • (1 : Mat X X)).conjTranspose = _
      rw [Matrix.conjTranspose_sub, (massHermitian K).eq, (hs a).eq]
    · intro v
      rw [subQuadratic, massQuadratic, identityQuadratic]
      exact sub_nonneg.mpr (h v).1
  · apply Matrix.le_iff.mpr
    apply hermitianQuadraticNonneg
    · change ((b : ℂ) • (1 : Mat X X) - massOperator K).conjTranspose = _
      rw [Matrix.conjTranspose_sub, (massHermitian K).eq, (hs b).eq]
    · intro v
      rw [subQuadratic, massQuadratic, identityQuadratic]
      exact sub_nonneg.mpr (h v).2

theorem quadraticEntryBound (E : Mat X X) (v : X → ℂ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hE : ∀ i j, ‖E i j‖ ≤ δ) :
    ‖dotProduct (star v) (Matrix.mulVec E v)‖ ≤
      δ * (Fintype.card X : ℝ)^2 * squaredMass v := by
  classical
  have hv (i : X) : ‖v i‖ ^ 2 ≤ squaredMass v :=
    Finset.single_le_sum (f := fun j : X => ‖v j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hprod (i j : X) : ‖v i‖ * ‖v j‖ ≤ squaredMass v := by
    nlinarith [hv i, hv j, sq_nonneg (‖v i‖ - ‖v j‖)]
  have hterm (i j : X) : ‖star (v i) * E i j * v j‖ ≤ δ * squaredMass v := by
    calc
      _ = ‖E i j‖ * (‖v i‖ * ‖v j‖) := by simp only [norm_mul, norm_star]; ring
      _ ≤ δ * (‖v i‖ * ‖v j‖) :=
        mul_le_mul_of_nonneg_right (hE i j) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ _ := mul_le_mul_of_nonneg_left (hprod i j) hδ
  calc
    ‖dotProduct (star v) (Matrix.mulVec E v)‖ =
        ‖∑ i : X, ∑ j : X, star (v i) * E i j * v j‖ := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
    _ ≤ ∑ i : X, ∑ j : X, ‖star (v i) * E i j * v j‖ := by
      apply (norm_sum_le _ _).trans
      exact Finset.sum_le_sum (fun i _ => norm_sum_le _ _)
    _ ≤ ∑ i : X, ∑ j : X, δ * squaredMass v :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm i j))
    _ = δ * (Fintype.card X : ℝ)^2 * squaredMass v := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

theorem gramCloseMass [DecidableEq X] (M : Mat Y X) (δ : ℝ)
    (hδ : 0 ≤ δ) (hM : ∀ i j : X, ‖((M.conjTranspose * M - 1 : Mat X X)) i j‖ ≤ δ)
    (v : X → ℂ) :
    (1 - δ * (Fintype.card X : ℝ)^2) * squaredMass v ≤
        squaredMass (Matrix.mulVec M v) ∧
      squaredMass (Matrix.mulVec M v) ≤
        (1 + δ * (Fintype.card X : ℝ)^2) * squaredMass v := by
  have hnorm := quadraticEntryBound (M.conjTranspose * M - 1) v δ hδ hM
  have hre := (Complex.abs_re_le_norm _).trans hnorm
  have hone : (dotProduct (star v) (Matrix.mulVec (1 : Mat X X) v)).re = squaredMass v := by
    simpa using identityQuadratic 1 v
  rw [subQuadratic, gramQuadratic, hone] at hre
  obtain ⟨hl, hu⟩ := abs_le.mp hre
  constructor <;> nlinarith only [hl, hu]
end LTI.Intertwine

#print axioms LTI.Intertwine.interiorIntertwine
#print axioms LTI.Intertwine.gramQuadratic
#print axioms LTI.Intertwine.sumMulVec
#print axioms LTI.Intertwine.dotSum
#print axioms LTI.Intertwine.massQuadratic
#print axioms LTI.Intertwine.massHermitian
#print axioms LTI.Intertwine.hermitianQuadraticNonneg
#print axioms LTI.Intertwine.identityQuadratic
#print axioms LTI.Intertwine.subQuadratic
#print axioms LTI.Intertwine.massOrder
#print axioms LTI.Intertwine.quadraticEntryBound
#print axioms LTI.Intertwine.gramCloseMass
