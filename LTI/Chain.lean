import Mathlib

open scoped BigOperators
namespace LTI.Chain

abbrev Word (d : Type*) (n : ℕ) := Fin n → d
abbrev Op (d : Type*) (n : ℕ) := Matrix (Word d n) (Word d n) ℂ

variable {d : Type*} [Fintype d] {n : ℕ}

/-- Partial traces, using the physical ordering of a chain. -/
def traceFirst (ρ : Op d (n+1)) : Op d n :=
  fun x y => ∑ a : d, ρ (Fin.cons a x) (Fin.cons a y)

def traceLast (ρ : Op d (n+1)) : Op d n :=
  fun x y => ∑ a : d, ρ (Fin.snoc x a) (Fin.snoc y a)

def LocallyTI (ρ : Op d (n+1)) : Prop :=
  traceFirst ρ = traceLast ρ

/-- Unnormalized positivity: no trace-one constraint. -/
def Positive (ρ : Op d n) : Prop :=
  (∀ x y, ρ y x = star (ρ x y)) ∧
  ∀ v : Word d n → ℂ,
    0 ≤ (∑ x : Word d n, ∑ y : Word d n, star (v x) * ρ x y * v y).re

def expectation (ρ H : Op d n) : ℝ :=
  (∑ x : Word d n, ∑ y : Word d n, ρ x y * H y x).re

/-- Embed a nearest-neighbor interaction at bond j, zero outside range. -/
noncomputable def bond (h : Matrix (d × d) (d × d) ℂ) (n j : ℕ) : Op d n := by
  classical
  exact if hj : j+1 < n then
    fun x y => if ∀ i : Fin n, i.val ≠ j → i.val ≠ j+1 → x i = y i then
      h (x ⟨j, by omega⟩, x ⟨j+1, hj⟩) (y ⟨j, by omega⟩, y ⟨j+1, hj⟩)
    else 0
  else 0

noncomputable def openHamiltonian (h : Matrix (d × d) (d × d) ℂ)
    (n : ℕ) : Op d n := by
  classical
  exact ∑ j ∈ Finset.range (n-1), bond h n j

noncomputable def dualObjective (h : Matrix (d × d) (d × d) ℂ)
    (ρ : Op d n) : ℝ := by
  classical
  let H := bond h n 0
  exact expectation ρ (H * H) +
    ∑ r ∈ Finset.Icc 1 (n-3), expectation ρ
      (H * bond h n r + bond h n r * H)

/-- Actual unnormalized finite LTI dual feasibility. -/
noncomputable def Feasible (h : Matrix (d × d) (d × d) ℂ)
    (ρ : Op d (n+1)) : Prop :=
  Positive ρ ∧ LocallyTI ρ ∧ expectation ρ (bond h (n+1) 0) = 1

section PartialTrace
variable {A B : Type*} [Fintype A] [Fintype B]

def partialTraceLeft (ρ : Matrix (A × B) (A × B) ℂ) : Matrix B B ℂ :=
  fun b c => ∑ a : A, ρ (a,b) (a,c)

/-- Trace pairing identity with the identity on the left tensor factor. -/
theorem partialTraceLeftPairing (ρ : Matrix (A × B) (A × B) ℂ)
    (H : Matrix B B ℂ) :
    (∑ a : A, ∑ b : B, ∑ c : B, ρ (a,b) (a,c) * H c b) =
      ∑ b : B, ∑ c : B, partialTraceLeft ρ b c * H c b := by
  simp only [partialTraceLeft, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]

end PartialTrace
end LTI.Chain

#print axioms LTI.Chain.partialTraceLeftPairing
