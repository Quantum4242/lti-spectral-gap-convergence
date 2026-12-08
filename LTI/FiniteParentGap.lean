import LTI.InjectiveGram
import LTI.Intertwine
import LTI.BlockProjection
import LTI.Kraus

/-! A fixed finite parent window needs a positive gap only above its exact
support, not a gap estimate uniform in the length of the window. -/
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.FiniteParentGap
variable {X : Type*} [Fintype X] [DecidableEq X]
abbrev Mat := Matrix X X ℂ
set_option maxHeartbeats 1000000

theorem complementProjection (P : Mat (X := X))
    (hP : P.IsHermitian) (hPP : P*P=P) :
    (1-P).IsHermitian ∧ (1-P)*(1-P)=1-P := by
  constructor
  · change (1-P).conjTranspose = 1-P
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.eq]
  · calc
      (1-P)*(1-P) = 1-P-P+P*P := by noncomm_ring
      _ = 1-P := by rw [hPP]; abel

theorem addKernelProjectionInjective (H P : Mat (X := X))
    (hPH : P*H=0) (hPP : P*P=P)
    (hker : ∀ v : X → ℂ, H.mulVec v=0 → P.mulVec v=v) :
    Function.Injective (H+P).mulVecLin := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro v hv
  change v=0
  have hz : (H+P).mulVec v=0 := hv
  have hprod : P*(H+P)=P := by rw [Matrix.mul_add,hPH,hPP,zero_add]
  have hp : P.mulVec v=0 := by
    rw [← hprod, ← Matrix.mulVec_mulVec,hz,Matrix.mulVec_zero]
  have hh : H.mulVec v=0 := by
    rw [Matrix.add_mulVec,hp,add_zero] at hz
    exact hz
  exact (hker v hh).symm.trans hp

theorem positiveInjectiveLower (H : Mat (X := X)) (hH : H.PosSemidef)
    (hinj : Function.Injective H.mulVecLin) :
    ∃ g : ℝ, 0 < g ∧ (g : ℂ) • (1 : Mat (X := X)) ≤ H := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hH.nonneg
  rw [Matrix.star_eq_conjTranspose] at hB
  have hb : Function.Injective B.mulVecLin := by
    intro v w he
    apply hinj
    change H.mulVec v=H.mulVec w
    rw [hB, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact congrArg (fun z : X → ℂ => B.conjTranspose.mulVec z) he
  obtain ⟨g,hg,hlo⟩ := LTI.InjectiveGram.injectiveMassLower B hb
  refine ⟨g,hg,?_⟩
  apply Matrix.le_iff.mpr
  apply LTI.Intertwine.hermitianQuadraticNonneg
  · have hs : ((g : ℂ) • (1 : Mat (X := X))).IsHermitian := by
      change ((g : ℂ) • (1 : Mat (X := X))).conjTranspose = _
      simp
    exact hH.isHermitian.sub hs
  · intro v
    rw [LTI.Intertwine.subQuadratic, LTI.Intertwine.identityQuadratic g, hB,
      LTI.Intertwine.gramQuadratic]
    exact sub_nonneg.mpr (hlo v)

theorem finiteParentGap (H P : Mat (X := X)) (hH : H.PosSemidef)
    (hP : P.IsHermitian) (hPP : P*P=P) (hHP : H*P=0) (hPH : P*H=0)
    (hker : ∀ v : X → ℂ, H.mulVec v=0 → P.mulVec v=v) :
    ∃ g : ℝ, 0 < g ∧ (g : ℂ) • (1-P) ≤ H := by
  have hPpos : P.PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self P
    rwa [hP.eq,hPP] at h
  obtain ⟨g,hg,hlo⟩ := positiveInjectiveLower (H+P) (hH.add hPpos)
    (addKernelProjectionInjective H P hPH hPP hker)
  obtain ⟨hq,hqq⟩ := complementProjection P hP hPP
  have hh := LTI.Kraus.sandwichMono _ _ hlo (1-P)
  have hleft : (1-P)*((g : ℂ) • (1 : Mat (X := X)))*(1-P) = (g : ℂ) • (1-P) := by
    rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hqq]
  have hright : (1-P)*(H+P)*(1-P)=H := by
    have hqH : (1-P)*H=H := by rw [Matrix.sub_mul,Matrix.one_mul,hPH,sub_zero]
    have hqP : (1-P)*P=0 := by rw [Matrix.sub_mul,Matrix.one_mul,hPP,sub_self]
    rw [Matrix.mul_add,hqH,hqP,add_zero,Matrix.mul_sub,Matrix.mul_one,hHP,sub_zero]
  rw [hq.eq,hleft,hright] at hh
  exact ⟨g,hg,hh⟩
end LTI.FiniteParentGap

#print axioms LTI.FiniteParentGap.complementProjection
#print axioms LTI.FiniteParentGap.addKernelProjectionInjective
#print axioms LTI.FiniteParentGap.positiveInjectiveLower
#print axioms LTI.FiniteParentGap.finiteParentGap
