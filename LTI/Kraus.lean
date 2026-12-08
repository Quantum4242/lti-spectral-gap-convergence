import Mathlib

/-! First audited part of the finite Kraus channel module.
Mass order and interior intertwining remain explicit hypotheses until the
full MPS construction supplies them. -/

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.Kraus

variable {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]
  [DecidableEq X] [DecidableEq Y]

set_option maxHeartbeats 1000000

abbrev Mat (X Y : Type*) := Matrix X Y ℂ

def channel (K : J → Mat Y X) (ρ : Mat X X) : Mat Y Y :=
  ∑ j : J, (K j * ρ : Mat Y X) * (K j).conjTranspose

def pullback (K : J → Mat Y X) (H : Mat Y Y) : Mat X X :=
  ∑ j : J, ((K j).conjTranspose * H : Mat X Y) * K j

def energy {I : Type*} [Fintype I] (ρ H : Mat I I) : ℝ :=
  (Matrix.trace (ρ * H)).re

theorem channelTrace (K : J → Mat Y X) (ρ : Mat X X) (H : Mat Y Y) :
    Matrix.trace (channel K ρ * H) = Matrix.trace (ρ * pullback K H) := by
  unfold channel pullback
  rw [Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro j _
  calc
    Matrix.trace (((K j * ρ : Mat Y X) * (K j).conjTranspose : Mat Y Y) * H) =
        Matrix.trace (K j * (ρ * ((K j).conjTranspose * H : Mat X Y) : Mat X Y) : Mat Y Y) := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((ρ * ((K j).conjTranspose * H : Mat X Y) : Mat X Y) * K j) :=
      Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

theorem channelEnergy (K : J → Mat Y X) (ρ : Mat X X) (H : Mat Y Y) :
    energy (channel K ρ) H = energy ρ (pullback K H) :=
  congrArg Complex.re (channelTrace K ρ H)

theorem channelPSD (K : J → Mat Y X) (ρ : Mat X X) (hρ : ρ.PosSemidef) :
    (channel K ρ).PosSemidef := by
  unfold channel
  exact Matrix.posSemidef_sum _ (fun j _ => hρ.mul_mul_conjTranspose_same (K j))

theorem pullbackPSD (K : J → Mat Y X) (H : Mat Y Y) (hH : H.PosSemidef) :
    (pullback K H).PosSemidef := by
  unfold pullback
  exact Matrix.posSemidef_sum _ (fun j _ => hH.conjTranspose_mul_mul_same (K j))

theorem sandwichMono {I L : Type*} [Fintype I] [Fintype L]
    (A B : Mat I I) (h : A ≤ B) (C : Mat I L) :
    (C.conjTranspose * A : Mat L I) * C ≤ (C.conjTranspose * B : Mat L I) * C := by
  rw [Matrix.le_iff] at h ⊢
  have hh := h.conjTranspose_mul_mul_same C
  simpa only [Matrix.mul_sub, Matrix.sub_mul] using hh

theorem pullbackMono (K : J → Mat Y X) (A B : Mat Y Y) (h : A ≤ B) :
    pullback K A ≤ pullback K B := by
  unfold pullback
  exact Finset.sum_le_sum (fun j _ => sandwichMono A B h (K j))

theorem energyNonneg {I : Type*} [Fintype I] [DecidableEq I]
    (ρ H : Mat I I) (hρ : ρ.PosSemidef) (hH : H.PosSemidef) :
    0 ≤ energy ρ H := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  rw [energy, hB, Matrix.star_eq_conjTranspose, Matrix.mul_assoc,
    Matrix.trace_mul_comm B.conjTranspose]
  exact (Complex.nonneg_iff.mp (hH.mul_mul_conjTranspose_same B).trace_nonneg).1

theorem energyMono {I : Type*} [Fintype I] [DecidableEq I]
    (ρ A B : Mat I I) (hρ : ρ.PosSemidef) (h : A ≤ B) :
    energy ρ A ≤ energy ρ B := by
  have hP : (B-A).PosSemidef := Matrix.le_iff.mp h
  have hE := energyNonneg ρ (B-A) hρ hP
  unfold energy at hE ⊢
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hE
  linarith

theorem energyScale {I : Type*} [Fintype I] (ρ H : Mat I I) (c : ℝ) :
    energy ρ ((c : ℂ) • H) = c * energy ρ H := by
  unfold energy
  rw [Matrix.mul_smul, Matrix.trace_smul]
  simp [smul_eq_mul, Complex.mul_re]

theorem pullbackSquare (K : J → Mat Y X) (A : Mat X X) (B : Mat Y Y)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hK : ∀ j, (B * K j : Mat Y X) = K j * A) :
    pullback K (B*B) = A * pullback K 1 * A := by
  have hstar (j : J) : ((K j).conjTranspose * B : Mat X Y) = A * (K j).conjTranspose := by
    have e := congrArg (fun C : Mat Y X => C.conjTranspose) (hK j)
    simpa only [Matrix.conjTranspose_mul, hA.eq, hB.eq] using e
  unfold pullback
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  calc
    ((K j).conjTranspose * (B*B) : Mat X Y) * K j =
        ((K j).conjTranspose * B : Mat X Y) * (B * K j : Mat Y X) := by
      simp only [Matrix.mul_assoc]
    _ = (A * (K j).conjTranspose : Mat X Y) * (K j * A : Mat Y X) := by rw [hstar j, hK j]
    _ = _ := by simp only [Matrix.mul_one, Matrix.mul_assoc]

theorem interiorSquareUpper (K : J → Mat Y X) (ρ A : Mat X X) (B : Mat Y Y)
    (hρ : ρ.PosSemidef) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hK : ∀ j, (B*K j : Mat Y X) = K j*A) (b : ℝ)
    (hmass : pullback K 1 ≤ (b : ℂ) • (1 : Mat X X)) :
    energy (channel K ρ) (B*B) ≤ b * energy ρ (A*A) := by
  rw [channelEnergy, pullbackSquare K A B hA hB hK, ← energyScale ρ (A*A) b]
  apply energyMono _ _ _ hρ
  have h := sandwichMono _ _ hmass A
  rw [hA.eq] at h
  simpa only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] using h

theorem interiorSquareLower (K : J → Mat Y X) (ρ A : Mat X X) (B : Mat Y Y)
    (hρ : ρ.PosSemidef) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hK : ∀ j, (B*K j : Mat Y X) = K j*A) (a : ℝ)
    (hmass : (a : ℂ) • (1 : Mat X X) ≤ pullback K 1) :
    a * energy ρ (A*A) ≤ energy (channel K ρ) (B*B) := by
  rw [channelEnergy, pullbackSquare K A B hA hB hK, ← energyScale ρ (A*A) a]
  apply energyMono _ _ _ hρ
  have h := sandwichMono _ _ hmass A
  rw [hA.eq] at h
  simpa only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] using h

theorem pullbackOne (K : J → Mat Y X) :
    pullback K (1 : Mat Y Y) = ∑ j : J, (K j).conjTranspose * K j := by
  unfold pullback
  simp only [Matrix.mul_one]

end LTI.Kraus

#print axioms LTI.Kraus.channelTrace
#print axioms LTI.Kraus.channelEnergy
#print axioms LTI.Kraus.channelPSD
#print axioms LTI.Kraus.pullbackPSD
#print axioms LTI.Kraus.sandwichMono
#print axioms LTI.Kraus.pullbackMono
#print axioms LTI.Kraus.energyNonneg
#print axioms LTI.Kraus.energyMono
#print axioms LTI.Kraus.energyScale
#print axioms LTI.Kraus.pullbackSquare
#print axioms LTI.Kraus.interiorSquareUpper
#print axioms LTI.Kraus.interiorSquareLower
#print axioms LTI.Kraus.pullbackOne
