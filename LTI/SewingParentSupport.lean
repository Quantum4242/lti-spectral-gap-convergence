import LTI.WindowSupport
import LTI.SewingGauge
import LTI.SewingEnergyAssembly
import LTI.PhysicalPeriodicBond
import LTI.FiniteParentGap

/-! Product support and the fixed-end-window energy comparison. -/
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.SewingParentSupport
open LTI.MPS (tensorBlock Tensor blockMatrix)
open LTI.PhysicalSewing (Mat Pair)
open LTI.SewingGauge (tensorBlockMul tensorBlockOne)
open LTI.PhysicalPeriodicBond (tensorAdjoint tensorPositive)
open LTI.WindowSupport (goodBlock GoodIndex GoodRows inputWindowOrder leftWindow rightWindow)
open LTI.SewnBoundary (Input)
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
set_option maxHeartbeats 1000000

theorem tensorSubLeft (A B : Mat X X) (C : Mat Y Y) :
    tensorBlock (A-B) C=tensorBlock A C-tensorBlock B C := by
  ext x y
  simp only [tensorBlock,Matrix.of_apply,Matrix.sub_apply,sub_mul]

theorem tensorSubRight (A : Mat X X) (B C : Mat Y Y) :
    tensorBlock A (B-C)=tensorBlock A B-tensorBlock A C := by
  ext x y
  simp only [tensorBlock,Matrix.of_apply,Matrix.sub_apply,mul_sub]

theorem tensorScaleLeft (c : ℂ) (A : Mat X X) (B : Mat Y Y) :
    tensorBlock (c • A) B=c • tensorBlock A B := by
  ext x y
  simp only [tensorBlock,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc]

theorem tensorScaleRight (c : ℂ) (A : Mat X X) (B : Mat Y Y) :
    tensorBlock A (c • B)=c • tensorBlock A B := by
  ext x y
  simp only [tensorBlock,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem tensorAddLeft (A B : Mat X X) (C : Mat Y Y) :
    tensorBlock (A+B) C=tensorBlock A C+tensorBlock B C := by
  ext x y
  simp only [tensorBlock,Matrix.of_apply,Matrix.add_apply,add_mul]

theorem tensorMonoLeft (A B : Mat X X) (C : Mat Y Y) (hAB : A ≤ B)
    (hC : C.PosSemidef) : tensorBlock A C ≤ tensorBlock B C := by
  rw [Matrix.le_iff,← tensorSubLeft]
  exact tensorPositive _ _ (Matrix.le_iff.mp hAB) hC

theorem tensorMonoRight (A : Mat X X) (B C : Mat Y Y) (hA : A.PosSemidef)
    (hBC : B ≤ C) : tensorBlock A B ≤ tensorBlock A C := by
  rw [Matrix.le_iff,← tensorSubRight]
  exact tensorPositive _ _ hA (Matrix.le_iff.mp hBC)

theorem projectionPositive (P : Mat X X) (hP : P.IsHermitian) (hPP : P*P=P) :
    P.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self P
  rwa [hP.eq,hPP] at h

theorem complementPositive (P : Mat X X) (hP : P.IsHermitian) (hPP : P*P=P) :
    (1-P).PosSemidef := by
  obtain ⟨hQ,hQQ⟩ := LTI.FiniteParentGap.complementProjection P hP hPP
  exact projectionPositive _ hQ hQQ

theorem tensorComplementLe (P : Mat X X) (Q : Mat Y Y)
    (hP : P.IsHermitian) (hPP : P*P=P) (hQ : Q.IsHermitian) (hQQ : Q*Q=Q) :
    1-tensorBlock P Q ≤ tensorBlock (1-P) (1 : Mat Y Y) + tensorBlock (1 : Mat X X) (1-Q) := by
  apply Matrix.le_iff.mpr
  have h := tensorPositive (1-P) (1-Q) (complementPositive P hP hPP) (complementPositive Q hQ hQQ)
  have he : tensorBlock (1-P) (1 : Mat Y Y) + tensorBlock (1 : Mat X X) (1-Q) -
      (1-tensorBlock P Q) = tensorBlock (1-P) (1-Q) := by
    rw [tensorSubLeft,tensorSubRight,tensorSubLeft,tensorSubRight,tensorSubRight,tensorBlockOne]
    abel
  rw [he]
  exact h

theorem tensorParentGap (P H : Mat X X) (Q K : Mat Y Y) (g : ℝ)
    (hg : 0 ≤ g) (hP : P.IsHermitian) (hPP : P*P=P)
    (hQ : Q.IsHermitian) (hQQ : Q*Q=Q)
    (hH : (g : ℂ) • (1-P) ≤ H) (hK : (g : ℂ) • (1-Q) ≤ K) :
    (g : ℂ) • (1-tensorBlock P Q) ≤ tensorBlock H (1 : Mat Y Y)+tensorBlock (1 : Mat X X) K := by
  have hc := tensorComplementLe P Q hP hPP hQ hQQ
  have hs : (g : ℂ) • (1-tensorBlock P Q) ≤
      (g : ℂ) • (tensorBlock (1-P) (1 : Mat Y Y)+tensorBlock (1 : Mat X X) (1-Q)) := by
    rw [Matrix.le_iff] at hc ⊢
    rw [← smul_sub]
    exact hc.smul (Complex.nonneg_iff.mpr ⟨by simpa using hg,by simp⟩)
  rw [smul_add,← tensorScaleLeft,← tensorScaleRight] at hs
  exact hs.trans (add_le_add (tensorMonoLeft _ _ _ hH Matrix.PosSemidef.one)
    (tensorMonoRight _ _ _ Matrix.PosSemidef.one hK))

theorem reindexOrder {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (A B : Mat W W) (h : A ≤ B) : A.submatrix e e ≤ B.submatrix e e := by
  rw [Matrix.le_iff] at h ⊢
  have he : B.submatrix e e-A.submatrix e e = (B-A).submatrix e e := rfl
  rw [he]
  exact h.submatrix e

section Good
variable {D P U I : Type*} [Fintype D] [Fintype P] [Fintype U] [Fintype I]
  [DecidableEq D] [DecidableEq P] [DecidableEq U] [DecidableEq I]

noncomputable def goodInverse (JL : Mat (Pair D) (P × U)) (JR : Mat (Pair D) (U × P)) :
    Mat (GoodIndex D I) (Input P U I) :=
  (tensorBlock (tensorBlock JL JR) (1 : Mat I I)).submatrix id inputWindowOrder

noncomputable def goodProjection (PL : Mat (P × U) (P × U)) (PR : Mat (U × P) (U × P)) :
    Mat (Input P U I) (Input P U I) :=
  (tensorBlock (tensorBlock PL PR) (1 : Mat I I)).submatrix inputWindowOrder inputWindowOrder

theorem goodProductFactor (T : Tensor P D) (A : Tensor U D)
    (JL : Mat (Pair D) (P × U)) (JR : Mat (Pair D) (U × P))
    (PL : Mat (P × U) (P × U)) (PR : Mat (U × P) (U × P))
    (hL : blockMatrix (leftWindow T A)*JL=PL)
    (hR : blockMatrix (rightWindow T A)*JR=PR) :
    goodBlock (I := I) T A * goodInverse JL JR = goodProjection PL PR := by
  classical
  change ((tensorBlock (tensorBlock (blockMatrix (leftWindow T A)) (blockMatrix (rightWindow T A)))
    (1 : Mat I I)).submatrix inputWindowOrder (Equiv.refl (GoodIndex D I))) *
    ((tensorBlock (tensorBlock JL JR) (1 : Mat I I)).submatrix (Equiv.refl (GoodIndex D I)) inputWindowOrder) = _
  rw [Matrix.submatrix_mul_equiv,← tensorBlockMul,← tensorBlockMul,hL,hR,Matrix.one_mul]
  rfl

theorem goodProjectionHermitian (PL : Mat (P × U) (P × U)) (PR : Mat (U × P) (U × P))
    (hL : PL.IsHermitian) (hR : PR.IsHermitian) : (goodProjection (I := I) PL PR).IsHermitian := by
  have h : (tensorBlock (tensorBlock PL PR) (1 : Mat I I)).IsHermitian := by
    change (tensorBlock (tensorBlock PL PR) (1 : Mat I I)).conjTranspose = _
    rw [tensorAdjoint,tensorAdjoint,hL.eq,hR.eq,Matrix.conjTranspose_one]
  exact h.submatrix inputWindowOrder

theorem goodProjectionIdempotent (PL : Mat (P × U) (P × U)) (PR : Mat (U × P) (U × P))
    (hL : PL*PL=PL) (hR : PR*PR=PR) :
    goodProjection (I := I) PL PR*goodProjection PL PR=goodProjection PL PR := by
  classical
  unfold goodProjection
  rw [Matrix.submatrix_mul_equiv,← tensorBlockMul,← tensorBlockMul,hL,hR,Matrix.one_mul]

theorem goodProjectionParentGap (PL HL : Mat (P × U) (P × U)) (PR HR : Mat (U × P) (U × P))
    (g : ℝ) (hg : 0 ≤ g) (hL : PL.IsHermitian) (hLL : PL*PL=PL)
    (hR : PR.IsHermitian) (hRR : PR*PR=PR)
    (hGL : (g : ℂ) • (1-PL) ≤ HL) (hGR : (g : ℂ) • (1-PR) ≤ HR) :
    (g : ℂ) • (1-goodProjection (I := I) PL PR) ≤
      goodProjection (I := I) HL (1 : Mat (U × P) (U × P)) +
        goodProjection (I := I) (1 : Mat (P × U) (P × U)) HR := by
  classical
  have h := tensorParentGap PL HL PR HR g hg hL hLL hR hRR hGL hGR
  have h' := tensorMonoLeft _ _ (1 : Mat I I) h Matrix.PosSemidef.one
  rw [tensorScaleLeft,tensorSubLeft,tensorBlockOne,tensorAddLeft] at h'
  have h'' := reindexOrder (inputWindowOrder (P := P) (U := U) (I := I)) _ _ h'
  simpa [goodProjection,Matrix.submatrix_sub,Matrix.submatrix_add,Matrix.submatrix_smul] using h''

theorem endDefectExpectation (rho : Mat (Input P U I) (Input P U I))
    (PL HL : Mat (P × U) (P × U)) (PR HR : Mat (U × P) (U × P))
    (g L R : ℝ) (hg : 0 < g) (hρ : rho.PosSemidef)
    (hL : PL.IsHermitian) (hLL : PL*PL=PL) (hR : PR.IsHermitian) (hRR : PR*PR=PR)
    (hGL : (g : ℂ) • (1-PL) ≤ HL) (hGR : (g : ℂ) • (1-PR) ≤ HR)
    (hEL : LTI.Kraus.energy rho (goodProjection (I := I) HL (1 : Mat (U × P) (U × P))) ≤ L)
    (hER : LTI.Kraus.energy rho (goodProjection (I := I) (1 : Mat (P × U) (P × U)) HR) ≤ R) :
    LTI.Kraus.energy rho (1-goodProjection (I := I) PL PR) ≤ (L+R)/g := by
  have h := LTI.Kraus.energyMono _ _ _ hρ (goodProjectionParentGap (I := I) PL HL PR HR g hg.le hL hLL hR hRR hGL hGR)
  rw [LTI.Kraus.energyScale,LTI.SewingEnergyAssembly.energyAdd] at h
  apply (le_div_iff₀ hg).mpr
  nlinarith only [h,hEL,hER]
end Good
end LTI.SewingParentSupport

#print axioms LTI.SewingParentSupport.tensorSubLeft
#print axioms LTI.SewingParentSupport.tensorSubRight
#print axioms LTI.SewingParentSupport.tensorScaleLeft
#print axioms LTI.SewingParentSupport.tensorScaleRight
#print axioms LTI.SewingParentSupport.tensorAddLeft
#print axioms LTI.SewingParentSupport.tensorMonoLeft
#print axioms LTI.SewingParentSupport.tensorMonoRight
#print axioms LTI.SewingParentSupport.projectionPositive
#print axioms LTI.SewingParentSupport.complementPositive
#print axioms LTI.SewingParentSupport.tensorComplementLe
#print axioms LTI.SewingParentSupport.tensorParentGap
#print axioms LTI.SewingParentSupport.reindexOrder
#print axioms LTI.SewingParentSupport.goodProductFactor
#print axioms LTI.SewingParentSupport.goodProjectionHermitian
#print axioms LTI.SewingParentSupport.goodProjectionIdempotent
#print axioms LTI.SewingParentSupport.goodProjectionParentGap
#print axioms LTI.SewingParentSupport.endDefectExpectation
