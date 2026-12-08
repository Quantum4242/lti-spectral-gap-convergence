import LTI.PeriodicGroundLimit
import LTI.MPS
import LTI.Intertwine
import LTI.FiniteParentGap

/-! Finite Rayleigh bound above the entire ground space. The diagonal
bound is imposed on all ground vectors, not one chosen ground vector. -/
open Filter
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.PeriodicRayleigh
open LTI.MPS (squaredMass)
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Mat (I : Type*) := Matrix I I ℂ
set_option maxHeartbeats 1000000

def sesq (A : Mat I) (x y : I → ℂ) : ℂ := dotProduct (star x) (A.mulVec y)

theorem sesqAddLeft (A : Mat I) (x y z : I → ℂ) :
    sesq A (x+y) z = sesq A x z + sesq A y z := by
  simp only [sesq, star_add, add_dotProduct]

theorem sesqSubLeft (A : Mat I) (x y z : I → ℂ) :
    sesq A (x-y) z = sesq A x z - sesq A y z := by
  simp only [sesq, star_sub, sub_dotProduct]

theorem sesqAddRight (A : Mat I) (x y z : I → ℂ) :
    sesq A x (y+z) = sesq A x y + sesq A x z := by
  simp only [sesq, Matrix.mulVec_add, dotProduct_add]

theorem sesqSubRight (A : Mat I) (x y z : I → ℂ) :
    sesq A x (y-z) = sesq A x y - sesq A x z := by
  simp only [sesq, Matrix.mulVec_sub, dotProduct_sub]

theorem sesqScaleLeft (A : Mat I) (c : ℂ) (x y : I → ℂ) :
    sesq A (c • x) y = star c * sesq A x y := by
  have h : star (c • x) = star c • star x := by
    funext i
    simp [Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [sesq, h, smul_dotProduct, smul_eq_mul]
  rfl

theorem sesqScaleRight (A : Mat I) (c : ℂ) (x y : I → ℂ) :
    sesq A x (c • y) = c * sesq A x y := by
  simp only [sesq, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- Complex polarization, valid without assuming that A is Hermitian. -/
theorem polarization (A : Mat I) (x y : I → ℂ) :
    4 * sesq A x y = sesq A (x+y) (x+y) - sesq A (x-y) (x-y) -
      Complex.I * sesq A (x+Complex.I • y) (x+Complex.I • y) +
      Complex.I * sesq A (x-Complex.I • y) (x-Complex.I • y) := by
  have hi : star Complex.I = -Complex.I := by simp
  simp only [sesqAddLeft, sesqAddRight, sesqSubLeft, sesqSubRight,
    sesqScaleLeft, sesqScaleRight, hi]
  ring_nf
  <;> simp only [Complex.I_sq]
  <;> ring

theorem massPair (v : I → ℂ) : dotProduct (star v) v = (squaredMass v : ℂ) := by
  have h := LTI.PerronMinorization.gramQuadratic (1 : Mat I) v
  simpa only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_mulVec,
    LTI.PerronMinorization.mass, squaredMass] using h

theorem massNonneg (v : I → ℂ) : 0 ≤ squaredMass v :=
  Finset.sum_nonneg fun i _ => sq_nonneg _

theorem massScale (c : ℂ) (v : I → ℂ) :
    squaredMass (c • v) = ‖c‖^2 * squaredMass v := by
  simp only [squaredMass, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

theorem massParallelogram (x y : I → ℂ) :
    squaredMass (x+y)+squaredMass (x-y)=2*(squaredMass x+squaredMass y) := by
  unfold squaredMass
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply, Pi.sub_apply, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

theorem groundPolarizationBound (P A : Mat I) (ε : ℝ)
    (x y : I → ℂ) (hx : P.mulVec x=x) (hy : P.mulVec y=y)
    (hε : 0 ≤ ε)
    (hdiag : ∀ w : I → ℂ, P.mulVec w=w →
      ‖sesq A w w‖ ≤ ε*squaredMass w) :
    ‖sesq A x y‖ ≤ ε*(squaredMass x+squaredMass y) := by
  have hxy : P.mulVec (x+y)=x+y := by rw [Matrix.mulVec_add,hx,hy]
  have hxy' : P.mulVec (x-y)=x-y := by rw [Matrix.mulVec_sub,hx,hy]
  have hi : P.mulVec (Complex.I • y)=Complex.I • y := by rw [Matrix.mulVec_smul,hy]
  have hxi : P.mulVec (x+Complex.I • y)=x+Complex.I • y := by rw [Matrix.mulVec_add,hx,hi]
  have hxi' : P.mulVec (x-Complex.I • y)=x-Complex.I • y := by rw [Matrix.mulVec_sub,hx,hi]
  let a := sesq A (x+y) (x+y)
  let b := sesq A (x-y) (x-y)
  let c := sesq A (x+Complex.I • y) (x+Complex.I • y)
  let e := sesq A (x-Complex.I • y) (x-Complex.I • y)
  have hp : 4*sesq A x y=a-b-Complex.I*c+Complex.I*e := polarization A x y
  have hn : (4 : ℝ)*‖sesq A x y‖ ≤ ‖a‖+‖b‖+‖c‖+‖e‖ := by
    calc
      _ = ‖4*sesq A x y‖ := by rw [norm_mul]; norm_num
      _ = ‖a-b-Complex.I*c+Complex.I*e‖ := by rw [hp]
      _ ≤ ‖a-b-Complex.I*c‖+‖Complex.I*e‖ := norm_add_le _ _
      _ ≤ (‖a-b‖+‖Complex.I*c‖)+‖Complex.I*e‖ :=
        by linarith only [norm_sub_le (a-b) (Complex.I*c)]
      _ ≤ _ := by
        simp only [norm_mul,Complex.norm_I,one_mul]
        linarith only [norm_sub_le a b]
  have hd : ‖a‖+‖b‖+‖c‖+‖e‖ ≤ ε*squaredMass (x+y)+ε*squaredMass (x-y)+
      ε*squaredMass (x+Complex.I • y)+ε*squaredMass (x-Complex.I • y) :=
    add_le_add (add_le_add (add_le_add (hdiag _ hxy) (hdiag _ hxy')) (hdiag _ hxi)) (hdiag _ hxi')
  have hmass : squaredMass (x+y)+squaredMass (x-y)+
      squaredMass (x+Complex.I • y)+squaredMass (x-Complex.I • y)=
      4*(squaredMass x+squaredMass y) := by
    have h1 := massParallelogram x y
    have h2 := massParallelogram x (Complex.I • y)
    rw [massScale,Complex.norm_I,one_pow,one_mul] at h2
    linarith
  have h := hn.trans hd
  have hr : ε*squaredMass (x+y)+ε*squaredMass (x-y)+
      ε*squaredMass (x+Complex.I • y)+ε*squaredMass (x-Complex.I • y)=
      4*(ε*(squaredMass x+squaredMass y)) := by
    calc
      _ = ε*(squaredMass (x+y)+squaredMass (x-y)+
        squaredMass (x+Complex.I • y)+squaredMass (x-Complex.I • y)) := by ring
      _ = _ := by rw [hmass]; ring
  rw [hr] at h
  linarith

theorem groundProjectionLoss (P A : Mat I) (ψ : I → ℂ)
    (hP : P.IsHermitian) (hPP : P*P=P) (hψ : P.mulVec ψ=ψ)
    (ε : ℝ) (hε : 0 ≤ ε) (hεsmall : ε ≤ 1/2)
    (hdiag : ∀ w : I → ℂ, P.mulVec w=w → ‖sesq A w w‖ ≤ ε*squaredMass w) :
    squaredMass (P.mulVec (A.mulVec ψ)) ≤ 2*ε*squaredMass ψ := by
  let x := P.mulVec (A.mulVec ψ)
  have hx : P.mulVec x=x := by
    dsimp [x]
    rw [Matrix.mulVec_mulVec,hPP]
  have he : sesq A x ψ=dotProduct (star x) x := by
    unfold sesq
    calc
      _ = dotProduct (star (P.mulVec x)) (A.mulVec ψ) := by rw [hx]
      _ = dotProduct (star x) (P.mulVec (A.mulVec ψ)) := by
        rw [Matrix.star_mulVec,hP.eq,← Matrix.dotProduct_mulVec]
      _ = _ := rfl
  have h := groundPolarizationBound P A ε x ψ hx hψ hε hdiag
  rw [he,massPair,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (massNonneg x)] at h
  have hp := mul_le_mul_of_nonneg_right hεsmall (massNonneg x)
  change squaredMass x ≤ 2*ε*squaredMass ψ
  nlinarith only [h,hp]

theorem projectionQuadratic (P : Mat I) (hP : P.IsHermitian) (hid : P*P=P)
    (v : I → ℂ) : sesq P v v = dotProduct (star (P.mulVec v)) (P.mulVec v) := by
  unfold sesq
  rw [Matrix.star_mulVec, hP.eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hid]

theorem groundRayleigh (H P A : Mat I) (ψ : I → ℂ) (Δ : ℝ)
    (hP : P.IsHermitian) (hPP : P*P=P)
    (hgap : (Δ : ℂ) • (1-P) ≤ H) :
    Δ * (squaredMass (A.mulVec ψ)-squaredMass (P.mulVec (A.mulVec ψ))) ≤
      (sesq H (A.mulVec ψ) (A.mulVec ψ)).re := by
  let v := A.mulVec ψ
  have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp hgap)).2 v
  obtain ⟨hQ,hQQ⟩ := LTI.FiniteParentGap.complementProjection P hP hPP
  have hpr : (sesq (1-P) v v).re = squaredMass ((1-P).mulVec v) := by
    rw [projectionQuadratic (1-P) hQ hQQ,massPair,Complex.ofReal_re]
  have he : 0 ≤ (sesq H v v).re - Δ * (sesq (1-P) v v).re := by
    have hh := (Complex.nonneg_iff.mp hq).1
    simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, sesq] using hh
  have hs := LTI.MPS.projectionMassSplit P hP hPP v
  rw [hpr] at he
  have hv : squaredMass v-squaredMass (P.mulVec v)=squaredMass ((1-P).mulVec v) := by linarith
  change Δ * (squaredMass v-squaredMass (P.mulVec v)) ≤ (sesq H v v).re
  rw [hv]
  exact sub_nonneg.mp he

theorem centeredExcitation (P A : Mat I) (ψ : I → ℂ) (c : ℂ)
    (hψ : P.mulVec ψ=ψ) :
    (1-P).mulVec ((A-c • (1 : Mat I)).mulVec ψ) = (1-P).mulVec (A.mulVec ψ) := by
  have hz : (1-P).mulVec ψ=0 := by rw [Matrix.sub_mulVec,Matrix.one_mulVec,hψ,sub_self]
  have hc : (A-c • (1 : Mat I)).mulVec ψ = A.mulVec ψ-c • ψ := by
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
  rw [hc,Matrix.mulVec_sub,Matrix.mulVec_smul,hz,smul_zero,sub_zero]

theorem projectedVarianceLimit (mass lost : ℕ → ℝ) (v : ℝ)
    (hm : Tendsto mass atTop (𝓝 v))
    (hl : Tendsto lost atTop (𝓝 0)) :
    Tendsto (fun n => mass n-lost n) atTop (𝓝 v) := by
  simpa only [sub_zero] using hm.sub hl

/-- A dimension-independent bound is sufficient; the finite ground
projection may have rank increasing with volume. -/
theorem projectionLossLimit {In : ℕ → Type*} [∀ n, Fintype (In n)] [∀ n, DecidableEq (In n)]
    (P A : (n : ℕ) → Mat (In n)) (ψ : (n : ℕ) → In n → ℂ)
    (ε : ℕ → ℝ) (he : Tendsto ε atTop (𝓝 0))
    (hP : ∀ n, (P n).IsHermitian) (hPP : ∀ n, P n*P n=P n)
    (hψ : ∀ n, (P n).mulVec (ψ n)=ψ n)
    (hn : ∀ n, squaredMass (ψ n)=1)
    (hε : ∀ n, 0 ≤ ε n)
    (hdiag : ∀ n (w : In n → ℂ), (P n).mulVec w=w →
      ‖sesq (A n) w w‖ ≤ ε n*squaredMass w) :
    Tendsto (fun n => squaredMass ((P n).mulVec ((A n).mulVec (ψ n)))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hsmall : ∀ᶠ n in atTop, ε n < min (1/2 : ℝ) (δ/2) :=
    he.eventually (gt_mem_nhds (lt_min (by norm_num) (by positivity)))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hsmall
  refine ⟨N,?_⟩
  intro n hn'
  have hs := hN n hn'
  have h1 : ε n ≤ 1/2 := (hs.trans_le (min_le_left _ _)).le
  have h2 : ε n < δ/2 := hs.trans_le (min_le_right _ _)
  have h := groundProjectionLoss (P n) (A n) (ψ n) (hP n) (hPP n) (hψ n)
    (ε n) (hε n) h1 (hdiag n)
  rw [hn n,mul_one] at h
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (massNonneg _)]
  linarith

theorem periodicRayleighUpper {In : ℕ → Type*} [∀ n, Fintype (In n)] [∀ n, DecidableEq (In n)]
    (H P A : (n : ℕ) → Mat (In n)) (ψ : (n : ℕ) → In n → ℂ)
    (Δ ε : ℕ → ℝ) (e v : ℝ) (hv : 0 < v)
    (hP : ∀ n, (P n).IsHermitian) (hPP : ∀ n, P n*P n=P n)
    (hψ : ∀ n, (P n).mulVec (ψ n)=ψ n) (hn : ∀ n, squaredMass (ψ n)=1)
    (hε : ∀ n, 0 ≤ ε n) (heps : Tendsto ε atTop (𝓝 0))
    (hdiag : ∀ n (w : In n → ℂ), (P n).mulVec w=w →
      ‖sesq (A n) w w‖ ≤ ε n*squaredMass w)
    (hgap : ∀ᶠ n in atTop, (Δ n : ℂ) • (1-P n) ≤ H n)
    (hm : Tendsto (fun n => squaredMass ((A n).mulVec (ψ n))) atTop (𝓝 v))
    (he : Tendsto (fun n => (sesq (H n) ((A n).mulVec (ψ n)) ((A n).mulVec (ψ n))).re) atTop (𝓝 e)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, Δ n ≤ e/v+δ := by
  have hl := projectionLossLimit P A ψ ε heps hP hPP hψ hn hε hdiag
  have hden := projectedVarianceLimit _ _ v hm hl
  apply LTI.PeriodicGroundLimit.rayleighLimit _ _ _ e v hv he hden
  filter_upwards [hgap] with n hg
  exact groundRayleigh (H n) (P n) (A n) (ψ n) (Δ n) (hP n) (hPP n) hg
end LTI.PeriodicRayleigh

#print axioms LTI.PeriodicRayleigh.sesqAddLeft
#print axioms LTI.PeriodicRayleigh.sesqSubLeft
#print axioms LTI.PeriodicRayleigh.sesqAddRight
#print axioms LTI.PeriodicRayleigh.sesqSubRight
#print axioms LTI.PeriodicRayleigh.sesqScaleLeft
#print axioms LTI.PeriodicRayleigh.sesqScaleRight
#print axioms LTI.PeriodicRayleigh.polarization
#print axioms LTI.PeriodicRayleigh.massPair
#print axioms LTI.PeriodicRayleigh.massNonneg
#print axioms LTI.PeriodicRayleigh.massScale
#print axioms LTI.PeriodicRayleigh.massParallelogram
#print axioms LTI.PeriodicRayleigh.groundPolarizationBound
#print axioms LTI.PeriodicRayleigh.groundProjectionLoss
#print axioms LTI.PeriodicRayleigh.projectionQuadratic
#print axioms LTI.PeriodicRayleigh.groundRayleigh
#print axioms LTI.PeriodicRayleigh.centeredExcitation
#print axioms LTI.PeriodicRayleigh.projectedVarianceLimit
#print axioms LTI.PeriodicRayleigh.projectionLossLimit
#print axioms LTI.PeriodicRayleigh.periodicRayleighUpper
