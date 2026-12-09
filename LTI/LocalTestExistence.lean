import LTI.LocalGapLower
import LTI.ActualSDP

/-! Nonemptiness of the centered local variational test set. -/
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.LocalTestExistence
open LTI.Kraus (energy)
open LTI.Chain (Op Word CenteredFamily InfiniteFF expectation)
open LTI.PhysicalRayleighUpper (LocalTest testMass)
variable {X : Type*} [Fintype X] [DecidableEq X]
abbrev Mat (X : Type*) := Matrix X X ℂ
set_option maxHeartbeats 3000000

theorem zeroObservable (R B : Mat X) (hR : R.PosSemidef)
    (hz : energy R (B.conjTranspose*B)=0) : B*R=0 := by
  have h := (LTI.LocalGapLower.psdZeroPair R (B.conjTranspose*B) hR
    (Matrix.posSemidef_conjTranspose_mul_self B) hz).1
  ext i j
  let v : X → ℂ := fun x => R x j
  have hv : (B.conjTranspose*B).mulVec v=0 := by
    funext k
    exact congrArg (fun M : Mat X => M k j) h
  have hm := LTI.Intertwine.gramQuadratic B v
  rw [hv,dotProduct_zero,Complex.zero_re] at hm
  have hv' : B.mulVec v=0 := by
    by_contra hn
    exact (ne_of_gt (LTI.BlockProjection.positiveMass _ hn)) hm.symm
  exact congrFun hv' i

theorem nonzeroDiagonal (R : Mat X) (htr : Matrix.trace R=1) :
    ∃ p : X, R p p≠0 := by
  by_contra! h
  have hz : Matrix.trace R=0 := by
    unfold Matrix.trace
    exact Finset.sum_eq_zero (fun i _ => h i)
  rw [htr] at hz
  exact one_ne_zero hz

theorem singletonDensity (R : Mat X) (htr : Matrix.trace R=1)
    (p : X) (hs : ∀ q : X, q=p) : R=1 := by
  classical
  have hdiag : Matrix.trace R=R p p := by
    unfold Matrix.trace
    apply Finset.sum_eq_single p
    · intro q _ hq
      exact (hq (hs q)).elim
    · intro hp
      exact (hp (Finset.mem_univ p)).elim
  rw [htr] at hdiag
  ext i j
  rw [hs i,hs j,Matrix.one_apply_eq]
  exact hdiag.symm

theorem distinctIndex (R H : Mat X) (htr : Matrix.trace R=1)
    (hH : H≠0) (hz : H*R=0) (p : X) : ∃ q : X, q≠p := by
  by_contra! hs
  have hr := singletonDensity R htr p hs
  rw [hr,Matrix.mul_one] at hz
  exact hH hz

theorem centeredMatrixUnitPositive (R : Mat X) (hR : R.PosSemidef)
    (htr : Matrix.trace R=1) (p q : X) (hp : R p p≠0) (hq : q≠p) :
    ∃ B : Mat X, Matrix.trace (R*B)=0 ∧ 0<energy R (B.conjTranspose*B) := by
  classical
  let A : Mat X := Matrix.of fun i j => if i=q ∧ j=p then 1 else 0
  let c : ℂ := Matrix.trace (R*A)
  let B : Mat X := A-c • (1 : Mat X)
  have hc : Matrix.trace (R*B)=0 := by
    dsimp only [B]
    rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_sub,Matrix.trace_smul,htr]
    change c-c*1=0
    ring
  refine ⟨B,hc,?_⟩
  have hn := LTI.Kraus.energyNonneg R (B.conjTranspose*B) hR
    (Matrix.posSemidef_conjTranspose_mul_self B)
  by_contra! hbad
  have hz := zeroObservable R B hR (le_antisymm hbad hn)
  have ha (i j : X) : (A*R) i j = if i=q then R p j else 0 := by
    classical
    by_cases hi : i=q
    · subst i
      rw [if_pos rfl]
      change (∑ k : X, (if q=q ∧ k=p then (1 : ℂ) else 0)*R k j)=R p j
      rw [Finset.sum_eq_single p]
      · simp
      · intro k _ hk
        simp [hk]
      · simp
    · rw [if_neg hi]
      change (∑ k : X, (if i=q ∧ k=p then (1 : ℂ) else 0)*R k j)=0
      simp [hi]
  have hb : B*R=A*R-c • R := by
    dsimp only [B]
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul]
  rw [hb] at hz
  have hpp := congrArg (fun M : Mat X => M p p) hz
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply,ha,
    if_neg hq.symm,zero_sub,neg_eq_zero] at hpp
  have hc0 : c=0 := (mul_eq_zero.mp hpp).resolve_right hp
  have hqp := congrArg (fun M : Mat X => M q p) hz
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply,ha,
    if_pos rfl,hc0,zero_mul,sub_zero] at hqp
  exact hp hqp

section Physical
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

theorem physicalTestExists (h : Matrix (d × d) (d × d) ℂ)
    (hp : h.PosSemidef) (hh : h≠0) (ω : CenteredFamily d) (hω : InfiniteFF h ω) :
    ∃ t : LocalTest ω, 0<testMass ω t := by
  let R : Op d 3 := Matrix.of (ω 1)
  let H : Op d 3 := LTI.Chain.bond h 3 0
  have hR : R.PosSemidef := (LTI.Chain.positiveIffPSD _).mp (hω.1.1 1).1
  have htr : Matrix.trace R=1 := (hω.1.1 1).2
  have hH : H.PosSemidef := LTI.PhysicalLTIMoments.physicalBondPSD h hp 3 0 (by omega)
  have hH' : H≠0 := LTI.ActualSDP.bondNonzero h hh 3 0 (by omega)
  have hzero : energy R H=0 := hω.2 1 0 (by omega)
  have hz := (LTI.LocalGapLower.psdZeroPair R H hR hH hzero).1
  obtain ⟨p,hp'⟩ := nonzeroDiagonal R htr
  obtain ⟨q,hq⟩ := distinctIndex R H htr hH' hz p
  obtain ⟨B,hB,hmass⟩ := centeredMatrixUnitPositive R hR htr p q hp' hq
  let t : LocalTest ω := ⟨1,⟨B,hB⟩⟩
  exact ⟨t,hmass⟩
end Physical
end LTI.LocalTestExistence

#print axioms LTI.LocalTestExistence.zeroObservable
#print axioms LTI.LocalTestExistence.nonzeroDiagonal
#print axioms LTI.LocalTestExistence.singletonDensity
#print axioms LTI.LocalTestExistence.distinctIndex
#print axioms LTI.LocalTestExistence.centeredMatrixUnitPositive
#print axioms LTI.LocalTestExistence.physicalTestExists
