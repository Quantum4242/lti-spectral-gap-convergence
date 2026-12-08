import Mathlib

/-! Scalar and finite-sum components of the candidate LTI convergence proof.
The physical MPS hypotheses are not established by this module. -/

open scoped BigOperators Topology
open Filter

namespace LTI

theorem localMoment (d E v E2 : ℝ) (hE : 0 ≤ E) (hv : 0 ≤ v)
    (hE2 : 0 ≤ E2) (_hd : 0 ≤ d)
    (hgap : d * v ≤ E) (hcs : E ^ 2 ≤ v * E2) :
    d * E ≤ E2 := by
  by_cases hz : v = 0
  · have he : E = 0 := by rw [hz] at hcs; nlinarith
    simpa [he] using hE2
  · have hp : 0 < v := lt_of_le_of_ne hv (Ne.symm hz)
    have hmul := mul_le_mul_of_nonneg_right hgap hE
    by_contra! h
    have hc := mul_pos hp (sub_pos.mpr h)
    nlinarith only [hmul, hcs, hc]

theorem interiorMoment (L e0 e1 : ℝ) (s : Finset ℕ) (w e : ℕ → ℝ)
    (he1 : -2 ≤ e1)
    (hw : ∀ i ∈ s, w i ≤ L)
    (he : ∀ i ∈ s, 0 ≤ e i) :
    L * e0 + (L - 1) * e1 + (∑ i ∈ s, w i * e i) ≤
      L * (e0 + e1 + ∑ i ∈ s, e i) + 2 := by
  have ht : (∑ i ∈ s, w i * e i) ≤ L * (∑ i ∈ s, e i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hw i hi) (he i hi))
  nlinarith only [ht, he1]

theorem telescope (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (f i - f (i + 1))) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring

theorem weightedComparison (n : ℕ) (C z : ℝ) (p q f : ℕ → ℝ)
    (hC : 0 ≤ C)
    (hlocal : ∀ i < n, q i ≤ C * p i + (f i - f (i + 1)))
    (hleft : f 0 ≤ z) (hright : -z ≤ f n)
    (hsum : (∑ i ∈ Finset.range n, p i) ≤ 1) :
    (∑ i ∈ Finset.range n, q i) ≤ C + 2*z := by
  have h := Finset.sum_le_sum (s := Finset.range n)
    (fun i hi => hlocal i (Finset.mem_range.mp hi))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, telescope] at h
  have hh := mul_le_mul_of_nonneg_left hsum hC
  linarith

theorem linearError (d a b L F K : ℝ) (hb : 0 < b) (hL : 0 < L)
    (h : d*a*L ≤ b*(L*F+2)+K) :
    a / b * d - 2 / L - K / (b*L) ≤ F := by
  have hp : 0 < b * L := mul_pos hb hL
  have hh : (a*d*L-2*b-K)/(b*L) ≤ F :=
    (div_le_iff₀ hp).mpr (by nlinarith only [h])
  calc
    a / b * d - 2 / L - K / (b*L) =
        (a*d*L-2*b-K)/(b*L) := by field_simp [ne_of_gt hb, ne_of_gt hL]
    _ ≤ F := hh

theorem convergenceFromBounds (γ : ℕ → ℝ) (d : ℝ)
    (hu : ∀ n, γ n ≤ d)
    (hl : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, d-ε ≤ γ n) :
    Tendsto γ atTop (𝓝 d) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hl (ε/2) (by positivity)
  refine ⟨N, ?_⟩
  intro n hn
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hu n))]
  linarith [hN n hn]

section Sewing

variable {P Q A B : Type} [Fintype P] [Fintype Q] [Fintype A] [Fintype B]

/-- Resetting a pair of outer indices and summing the squared amplitudes
over the reset outcomes preserves total mass if the inserted vector
has unit squared norm. -/
theorem resetMass (ω : A → ℝ) (x : A → B → ℝ)
    (hω : ∑ a : A, (ω a)^2 = 1) :
    (∑ j : A, ∑ a : A, ∑ b : B, (ω a * x j b)^2) =
      ∑ j : A, ∑ b : B, (x j b)^2 := by
  apply Finset.sum_congr rfl
  intro j _
  calc
    (∑ a : A, ∑ b : B, (ω a * x j b)^2) =
        ∑ a : A, (ω a)^2 * (∑ b : B, (x j b)^2) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          ring
    _ = _ := by rw [← Finset.sum_mul, hω, one_mul]

/-- A Gram comparison transfers ideal reset mass estimates to physical
coordinates. All inequalities relating the Gram form to the reference
norm must be proved separately for an MPS. -/
theorem gramMassLower (l u physIn refIn physOut refOut : ℝ)
    (hu : 0 < u) (hl : 0 ≤ l)
    (hin : physIn ≤ u * refIn)
    (hout : l * refOut ≤ physOut) (hmass : refOut = refIn) :
    l / u * physIn ≤ physOut := by
  have h := mul_le_mul_of_nonneg_left hin hl
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hu).mpr
  rw [hmass] at hout
  nlinarith [mul_le_mul_of_nonneg_right hout (le_of_lt hu)]

theorem gramMassUpper (l u physIn refIn physOut refOut : ℝ)
    (hl : 0 < l) (hu : 0 ≤ u)
    (hin : l * refIn ≤ physIn)
    (hout : physOut ≤ u * refOut) (hmass : refOut = refIn) :
    physOut ≤ u / l * physIn := by
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hl).mpr
  rw [hmass] at hout
  nlinarith [mul_le_mul_of_nonneg_right hout (le_of_lt hl),
    mul_le_mul_of_nonneg_left hin hu]

end Sewing

end LTI

#print axioms LTI.localMoment
#print axioms LTI.interiorMoment
#print axioms LTI.telescope
#print axioms LTI.weightedComparison
#print axioms LTI.linearError
#print axioms LTI.convergenceFromBounds

#print axioms LTI.resetMass
#print axioms LTI.gramMassLower
#print axioms LTI.gramMassUpper
