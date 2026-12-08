import Mathlib

/-! Depolarizing-minorization expansion. Positivity is used separately to bound the remainder. -/
open scoped BigOperators Topology
open Filter
namespace LTI.PerronSeries

variable {D : Type*} [Fintype D] [DecidableEq D]
abbrev Mat (D : Type*) := Matrix D D ℂ

def iterate (T : Mat D →ₗ[ℂ] Mat D) (X : Mat D) : ℕ → Mat D
  | 0 => X
  | n+1 => T (iterate T X n)

theorem iterateScalar (T : Mat D →ₗ[ℂ] Mat D) (hT : T 1 = 1)
    (c : ℂ) (n : ℕ) : iterate T (c • (1 : Mat D)) n = c • 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterate, ih, map_smul, hT]

theorem iterateExpansion (U V : Mat D →ₗ[ℂ] Mat D) (q : ℂ)
    (f : Mat D → ℂ) (hU : U 1 = 1)
    (hdec : ∀ Z, U Z = q • V Z + f Z • (1 : Mat D))
    (X : Mat D) (n : ℕ) :
    iterate U X n = q^n • iterate V X n +
      (∑ j ∈ Finset.range n, q^j * f (iterate V X j)) • (1 : Mat D) := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
      change U (iterate U X n) = _
      rw [ih, map_add, map_smul, map_smul, hU, hdec (iterate V X n),
        smul_add, smul_smul, smul_smul, pow_succ, Finset.sum_range_succ, add_smul]
      change (q^n*q) • iterate V X (n+1) +
        (q^n*f (iterate V X n)) • (1 : Mat D) +
        (∑ j ∈ Finset.range n, q^j*f (iterate V X j)) • (1 : Mat D) = _
      abel

theorem iterateLimit (U V : Mat D →ₗ[ℂ] Mat D) (q : ℂ)
    (f : Mat D → ℂ) (hU : U 1 = 1)
    (hdec : ∀ Z, U Z = q • V Z + f Z • (1 : Mat D))
    (X : Mat D) (s : ℂ)
    (hs : HasSum (fun j : ℕ => q^j * f (iterate V X j)) s)
    (hr : Tendsto (fun n : ℕ => q^n • iterate V X n) atTop (𝓝 0)) :
    Tendsto (iterate U X) atTop (𝓝 (s • (1 : Mat D))) := by
  have ht := hs.tendsto_sum_nat
  have hsc : Tendsto (fun n : ℕ =>
      (∑ j ∈ Finset.range n, q^j * f (iterate V X j)) • (1 : Mat D))
      atTop (𝓝 (s • (1 : Mat D))) := ht.smul tendsto_const_nhds
  have h := hr.add hsc
  simpa only [zero_add, ← iterateExpansion U V q f hU hdec X] using h

end LTI.PerronSeries

#print axioms LTI.PerronSeries.iterateScalar
#print axioms LTI.PerronSeries.iterateExpansion
#print axioms LTI.PerronSeries.iterateLimit
