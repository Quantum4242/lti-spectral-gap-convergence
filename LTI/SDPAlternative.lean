import LTI.SDPTraceDual

/-! Finite dimensional normalized matrix alternative, independent of the chain. -/
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.SDPAlternative
open LTI.Kraus (energy energyNonneg)
open LTI.SDPCone (conePlus tr realScalePositive)
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Mat (I : Type*) := Matrix I I ℂ
set_option maxHeartbeats 1000000

theorem pairingAddLeft (R T H : Mat I) : energy (R+T) H=energy R H+energy T H := by
  simp only [energy,Matrix.add_mul,Matrix.trace_add,Complex.add_re]

theorem pairingScaleLeft (t : ℝ) (R H : Mat I) : energy (t • R) H=t*energy R H := by
  change energy ((t : ℂ) • R) H = _
  simp [energy,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Complex.mul_re]

theorem pairingSubRight (R A B : Mat I) : energy R (A-B)=energy R A-energy R B := by
  simp only [energy,Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re]

/-- If the separating ray has zero H-energy, add it to a fixed
normalized feasible point before using it to contradict the bound. -/
theorem normalizedSeparator (S : Submodule ℝ (Mat I)) (H B R R₀ : Mat I)
    (hH : H.PosSemidef) (hR : R.PosSemidef) (hR₀ : R₀.PosSemidef)
    (ha : ∀ A ∈ S, energy R A=0) (ha₀ : ∀ A ∈ S, energy R₀ A=0)
    (h₀ : energy R₀ H=1) (hbad : energy R B < 0) :
    ∃ T : Mat I, T.PosSemidef ∧ (∀ A ∈ S, energy T A=0) ∧ energy T H=1 ∧ energy T B < 0 := by
  have he : 0 ≤ energy R H := energyNonneg R H hR hH
  by_cases hz : energy R H=0
  · let t : ℝ := (|energy R₀ B|+1)/(-energy R B)
    have ht : 0 < t := div_pos (by positivity) (by linarith)
    have hmul : t*energy R B = -(|energy R₀ B|+1) := by
      dsimp [t]
      field_simp [ne_of_lt hbad] <;> ring
    refine ⟨R₀+t • R,hR₀.add (realScalePositive t ht.le R hR),?_,?_,?_⟩
    · intro A hA
      rw [pairingAddLeft,pairingScaleLeft,ha₀ A hA,ha A hA,mul_zero,add_zero]
    · rw [pairingAddLeft,pairingScaleLeft,h₀,hz,mul_zero,add_zero]
    · rw [pairingAddLeft,pairingScaleLeft,hmul]
      linarith [le_abs_self (energy R₀ B)]
  · have hp : 0 < energy R H := lt_of_le_of_ne he (Ne.symm hz)
    let t := (energy R H)⁻¹
    have ht : 0 < t := inv_pos.mpr hp
    refine ⟨t • R,realScalePositive t ht.le R hR,?_,?_,?_⟩
    · intro A hA
      rw [pairingScaleLeft,ha A hA,mul_zero]
    · rw [pairingScaleLeft]
      exact inv_mul_cancel₀ hz
    · rw [pairingScaleLeft]
      exact mul_neg_of_pos_of_neg ht hbad

theorem lowerBoundInCone (S : Submodule ℝ (Mat I))
    (ht : ∀ A∈S, tr A=0) (hs : ∀ A∈S, A.IsHermitian)
    (H B R₀ : Mat I) (hH : H.PosSemidef) (hB : B.IsHermitian)
    (hR₀ : R₀.PosSemidef) (ha₀ : ∀ A∈S, energy R₀ A=0) (hn₀ : energy R₀ H=1)
    (hlow : ∀ R : Mat I, R.PosSemidef → (∀ A∈S, energy R A=0) → energy R H=1 → 0 ≤ energy R B) :
    B ∈ conePlus S := by
  by_contra hb
  obtain ⟨R,hR,hbad,ha⟩ := LTI.SDPTraceDual.positiveMatrixSeparator S ht hs B hB hb
  obtain ⟨T,hT,hTa,hn,hneg⟩ := normalizedSeparator S H B R R₀ hH hR hR₀ ha ha₀ hn₀ hbad
  exact (not_lt_of_ge (hlow T hT hTa hn)) hneg
end LTI.SDPAlternative

#print axioms LTI.SDPAlternative.pairingAddLeft
#print axioms LTI.SDPAlternative.pairingScaleLeft
#print axioms LTI.SDPAlternative.pairingSubRight
#print axioms LTI.SDPAlternative.normalizedSeparator
#print axioms LTI.SDPAlternative.lowerBoundInCone
