import LTI
import LTI.Kraus

/-! Finite positive-functional Rayleigh inequalities. -/
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.LocalMoment
open LTI.Kraus (energy energyNonneg energyMono energyScale)
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Mat (I : Type*) := Matrix I I ℂ
set_option maxHeartbeats 1000000

def pairing (ρ A B : Mat I) : ℝ := energy ρ (A.conjTranspose * B)

theorem pairingNonneg (ρ A : Mat I) (hρ : ρ.PosSemidef) :
    0 ≤ pairing ρ A A := energyNonneg _ _ hρ (Matrix.posSemidef_conjTranspose_mul_self A)

theorem pairingSymm (ρ A B : Mat I) (hρ : ρ.IsHermitian) :
    pairing ρ A B = pairing ρ B A := by
  unfold pairing energy
  have h : Matrix.trace (ρ * (A.conjTranspose * B)) =
      star (Matrix.trace (ρ * (B.conjTranspose * A))) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hρ.eq]
    exact Matrix.trace_mul_comm ρ (A.conjTranspose * B)
  rw [h]
  simp

theorem pairingAddRight (ρ A B C : Mat I) :
    pairing ρ A (B+C) = pairing ρ A B + pairing ρ A C := by
  simp only [pairing, energy, Matrix.mul_add, Matrix.trace_add, Complex.add_re]

theorem pairingScaleRight (ρ A B : Mat I) (t : ℝ) :
    pairing ρ A ((t : ℂ) • B) = t * pairing ρ A B := by
  unfold pairing
  rw [Matrix.mul_smul, energyScale]

theorem pairingAddLeft (ρ A B C : Mat I) (hρ : ρ.IsHermitian) :
    pairing ρ (A+B) C = pairing ρ A C + pairing ρ B C := by
  rw [pairingSymm ρ (A+B) C hρ, pairingAddRight,
    pairingSymm ρ C A hρ, pairingSymm ρ C B hρ]

theorem pairingScaleLeft (ρ A B : Mat I) (hρ : ρ.IsHermitian) (t : ℝ) :
    pairing ρ ((t : ℂ) • A) B = t * pairing ρ A B := by
  rw [pairingSymm ρ _ B hρ, pairingScaleRight, pairingSymm ρ B A hρ]

theorem quadraticDiscriminant (u w v : ℝ) (hu : 0 ≤ u)
    (h : ∀ t : ℝ, 0 ≤ t^2*u + 2*t*w + v) : w^2 ≤ u*v := by
  by_cases hz : u=0
  · have hw : w=0 := by
      by_contra hn
      have hh := h (-(v+1)/(2*w))
      rw [hz, mul_zero, zero_add] at hh
      have he : 2 * (-(v+1)/(2*w)) * w = -(v+1) := by field_simp [hn] <;> ring
      rw [he] at hh
      linarith
    simp [hz,hw]
  · have hp : 0 < u := lt_of_le_of_ne hu (Ne.symm hz)
    have hh := h (-w/u)
    have he : (-w/u)^2*u + 2*(-w/u)*w + v = (u*v-w^2)/u := by
      field_simp [hz] <;> ring
    rw [he] at hh
    have hsub := (le_div_iff₀ hp).mp hh
    rw [zero_mul] at hsub
    exact sub_nonneg.mp hsub

theorem pairingCS (ρ A B : Mat I) (hρ : ρ.PosSemidef) :
    (pairing ρ A B)^2 ≤ pairing ρ A A * pairing ρ B B := by
  apply quadraticDiscriminant _ _ _ (pairingNonneg ρ A hρ)
  intro t
  have h := pairingNonneg ρ ((t : ℂ) • A+B) hρ
  simp only [pairingAddLeft ρ _ _ _ hρ.isHermitian, pairingAddRight,
    pairingScaleLeft ρ _ _ hρ.isHermitian, pairingScaleRight] at h
  rw [pairingSymm ρ B A hρ.isHermitian] at h
  nlinarith only [h]

theorem localEnergyMoment (ρ A H C : Mat I) (hρ : ρ.PosSemidef)
    (hH : H.PosSemidef) (d : ℝ) (hd : 0 ≤ d)
    (hcenter : pairing ρ C (H*A) = energy ρ (A.conjTranspose*H*A))
    (hgap : d * pairing ρ C C ≤ energy ρ (A.conjTranspose*H*A)) :
    d * energy ρ (A.conjTranspose*H*A) ≤
      energy ρ ((H*A).conjTranspose*(H*A)) := by
  have he : 0 ≤ energy ρ (A.conjTranspose*H*A) :=
    energyNonneg _ _ hρ (hH.conjTranspose_mul_mul_same A)
  have hs := pairingCS ρ C (H*A) hρ
  rw [hcenter] at hs
  exact LTI.localMoment d _ _ _ he (pairingNonneg ρ C hρ)
    (pairingNonneg ρ (H*A) hρ) hd hgap hs

theorem centeredObservable (ρ A X : Mat I) (c : ℂ)
    (hz : X*ρ=0) (hz' : ρ*X=0) :
    energy ρ ((A-c • (1 : Mat I)).conjTranspose*X*(A-c • (1 : Mat I))) =
      energy ρ (A.conjTranspose*X*A) := by
  unfold energy
  apply congrArg Complex.re
  have h1 : Matrix.trace (ρ*(A.conjTranspose*X)) = 0 := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (ρ*A.conjTranspose) X,
      ← Matrix.mul_assoc, hz, Matrix.zero_mul, Matrix.trace_zero]
  have h2 : Matrix.trace (ρ*(X*A)) = 0 := by
    rw [← Matrix.mul_assoc, hz', Matrix.zero_mul, Matrix.trace_zero]
  have h3 : Matrix.trace (ρ*X) = 0 := by rw [hz', Matrix.trace_zero]
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_assoc, Matrix.trace_sub, Matrix.trace_smul,
    h1, h2, h3, smul_zero, sub_zero, zero_sub, neg_zero]

theorem centeredContraction (ρ A X : Mat I) (c : ℂ)
    (hρ : ρ.PosSemidef) (hX : X ≤ 1) (hz : X*ρ=0) (hz' : ρ*X=0) :
    energy ρ (A.conjTranspose*X*A) ≤
      pairing ρ (A-c • (1 : Mat I)) (A-c • (1 : Mat I)) := by
  let C := A-c • (1 : Mat I)
  have h := LTI.Kraus.sandwichMono X (1 : Mat I) hX C
  have h' : C.conjTranspose*X*C ≤ C.conjTranspose*C := by
    simpa only [Matrix.mul_one] using h
  have he := energyMono ρ _ _ hρ h'
  change energy ρ (C.conjTranspose*X*C) ≤ pairing ρ C C at he
  rw [show energy ρ (C.conjTranspose*X*C) = energy ρ (A.conjTranspose*X*A) from
    centeredObservable ρ A X c hz hz'] at he
  exact he

theorem centeredEnergyCross (ρ A H : Mat I) (c : ℂ) (hz : ρ*H=0) :
    pairing ρ (A-c • (1 : Mat I)) (H*A) = energy ρ (A.conjTranspose*H*A) := by
  unfold pairing energy
  apply congrArg Complex.re
  have h : Matrix.trace (ρ*(H*A)) = 0 := by
    rw [← Matrix.mul_assoc, hz, Matrix.zero_mul, Matrix.trace_zero]
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_assoc, Matrix.trace_sub, Matrix.trace_smul, h, smul_zero, sub_zero]

theorem localRayleighBoth (ρ A H X : Mat I) (c : ℂ) (d : ℝ) (hd : 0 ≤ d)
    (hρ : ρ.PosSemidef) (hH : H.PosSemidef) (hX : X ≤ 1)
    (hzH : ρ*H=0) (hzX : X*ρ=0) (hzX' : ρ*X=0)
    (hgap : d * pairing ρ (A-c • (1 : Mat I)) (A-c • (1 : Mat I)) ≤
      energy ρ (A.conjTranspose*H*A)) :
    d * energy ρ (A.conjTranspose*X*A) ≤ energy ρ (A.conjTranspose*H*A) ∧
    d * energy ρ (A.conjTranspose*H*A) ≤ energy ρ ((H*A).conjTranspose*(H*A)) := by
  exact ⟨(mul_le_mul_of_nonneg_left (centeredContraction ρ A X c hρ hX hzX hzX') hd).trans hgap,
    localEnergyMoment ρ A H (A-c • (1 : Mat I)) hρ hH d hd
      (centeredEnergyCross ρ A H c hzH) hgap⟩

theorem expectationAdjoint (ρ A : Mat I) (hρ : ρ.IsHermitian) :
    Matrix.trace (ρ*A.conjTranspose) = star (Matrix.trace (ρ*A)) := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ.eq]
  exact Matrix.trace_mul_comm _ _

theorem centeredVariance (ρ A : Mat I) (hρ : ρ.IsHermitian)
    (ht : Matrix.trace ρ=1) :
    pairing ρ (A-Matrix.trace (ρ*A) • (1 : Mat I))
      (A-Matrix.trace (ρ*A) • (1 : Mat I)) =
      energy ρ (A.conjTranspose*A) - ‖Matrix.trace (ρ*A)‖^2 := by
  let c := Matrix.trace (ρ*A)
  change pairing ρ (A-c • (1 : Mat I)) (A-c • (1 : Mat I)) = _ - ‖c‖^2
  have hA : Matrix.trace (ρ*A.conjTranspose) = star c := expectationAdjoint ρ A hρ
  have hC : Matrix.trace (ρ*A) = c := rfl
  have hcc : c * star c = (‖c‖^2 : ℝ) := by
    change c * (starRingEnd ℂ) c = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hcc' : star c * c = (‖c‖^2 : ℝ) := by rw [mul_comm, hcc]
  unfold pairing energy
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_assoc, Matrix.trace_sub, Matrix.trace_smul,
    hA, hC, ht, smul_eq_mul, mul_one, hcc, hcc', Complex.sub_re, Complex.ofReal_re, Complex.zero_re]
  <;> simp <;> ring

theorem localVarianceRayleigh (ρ A H X : Mat I) (d : ℝ) (hd : 0 ≤ d)
    (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ=1) (hH : H.PosSemidef) (hX : X ≤ 1)
    (hzH : ρ*H=0) (hzX : X*ρ=0) (hzX' : ρ*X=0)
    (hgap : d * (energy ρ (A.conjTranspose*A) - ‖Matrix.trace (ρ*A)‖^2) ≤
      energy ρ (A.conjTranspose*H*A)) :
    d * energy ρ (A.conjTranspose*X*A) ≤ energy ρ (A.conjTranspose*H*A) ∧
    d * energy ρ (A.conjTranspose*H*A) ≤ energy ρ ((H*A).conjTranspose*(H*A)) := by
  apply localRayleighBoth ρ A H X (Matrix.trace (ρ*A)) d hd hρ hH hX hzH hzX hzX'
  rwa [centeredVariance ρ A hρ.isHermitian ht]
end LTI.LocalMoment

#print axioms LTI.LocalMoment.pairingNonneg
#print axioms LTI.LocalMoment.pairingSymm
#print axioms LTI.LocalMoment.pairingAddRight
#print axioms LTI.LocalMoment.pairingScaleRight
#print axioms LTI.LocalMoment.pairingAddLeft
#print axioms LTI.LocalMoment.pairingScaleLeft
#print axioms LTI.LocalMoment.quadraticDiscriminant
#print axioms LTI.LocalMoment.pairingCS
#print axioms LTI.LocalMoment.localEnergyMoment
#print axioms LTI.LocalMoment.centeredObservable
#print axioms LTI.LocalMoment.centeredContraction
#print axioms LTI.LocalMoment.centeredEnergyCross
#print axioms LTI.LocalMoment.localRayleighBoth
#print axioms LTI.LocalMoment.expectationAdjoint
#print axioms LTI.LocalMoment.centeredVariance
#print axioms LTI.LocalMoment.localVarianceRayleigh
