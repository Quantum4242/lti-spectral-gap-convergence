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

/-- The other partial trace, over the right tensor factor. -/
def partialTraceRight (ρ : Matrix (A × B) (A × B) ℂ) : Matrix A A ℂ :=
  Matrix.of fun a c => ∑ b : B, ρ (a,b) (c,b)

/-- Trace pairing for a local operator on the left tensor factor. -/
theorem partialTraceRightPairing (ρ : Matrix (A × B) (A × B) ℂ)
    (H : Matrix A A ℂ) :
    (∑ a : A, ∑ b : B, ∑ c : A, ρ (a,b) (c,b) * H c a) =
      ∑ a : A, ∑ c : A, partialTraceRight ρ a c * H c a := by
  simp only [partialTraceRight, Matrix.of_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]

/-- Compression against a Hermitian projection's complement preserves
the energy pairing if the projection annihilates the operator on both
sides. This is the algebraic identity used in the compactness argument. -/
theorem complementCompression {X : Type*} [Fintype X] [DecidableEq X]
    (P H : Matrix X X ℂ) (hL : P * H = 0) (hR : H * P = 0) :
    (1 - P) * H * (1 - P) = H := by
  rw [sub_mul, one_mul, hL, sub_zero, mul_sub, mul_one, hR, sub_zero]

end PartialTrace
section CenteredLimit

open Filter
open scoped Topology

/-- Matrix entries of the marginals on all centered odd intervals.
The dependent function type carries the countable product topology. -/
abbrev CenteredFamily (d : Type*) :=
  (m : ℕ) → Word d (2*m+1) → Word d (2*m+1) → ℂ

/-- Discard the two outermost sites of a centered odd interval. -/
def centerTrace (m : ℕ) (ρ : Op d (2*(m+1)+1)) : Op d (2*m+1) :=
  Matrix.of fun x y =>
    ∑ a : d, ∑ b : d, ρ (Fin.cons a (Fin.snoc x b)) (Fin.cons a (Fin.snoc y b))

/-- Entrywise compactness for a sequence of uniformly bounded centered
marginal arrays. Values outside the available finite volume may be padded
with zero. -/
theorem centeredCompact (ρ : ℕ → CenteredFamily d)
    (hbound : ∀ n m x y, ‖ρ n m x y‖ ≤ 1) :
    ∃ F : CenteredFamily d, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (ρ ∘ φ) atTop (𝓝 F) := by
  classical
  let S : Set (CenteredFamily d) :=
    Set.pi Set.univ (fun m => Set.pi Set.univ (fun _ : Word d (2*m+1) =>
      Set.pi Set.univ (fun _ : Word d (2*m+1) => Metric.closedBall (0 : ℂ) 1)))
  have hc : IsCompact S := by
    exact isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ =>
      isCompact_univ_pi (fun _ => isCompact_closedBall _ _)))
  have hm : ∀ n, ρ n ∈ S := by
    intro n
    simpa [S, Set.mem_pi, Metric.mem_closedBall, dist_zero_right] using hbound n
  obtain ⟨F, _, φ, hφ, ht⟩ := hc.tendsto_subseq hm
  exact ⟨F, φ, hφ, ht⟩

/-- The same subsequence limit preserves every eventually valid closed
condition, including conditions involving more than one marginal. -/
theorem limitClosedConstraint (ρ : ℕ → CenteredFamily d)
    (F : CenteredFamily d) (φ : ℕ → ℕ)
    (hφ : StrictMono φ) (ht : Tendsto (ρ ∘ φ) atTop (𝓝 F))
    (S : Set (CenteredFamily d)) (hS : IsClosed S)
    (he : ∀ᶠ n in atTop, ρ n ∈ S) : F ∈ S := by
  exact hS.mem_of_tendsto ht (hφ.tendsto_atTop.eventually he)

/-- Limit of bounded, eventually normalized positive and consistent
marginals is an infinite centered density family. The entry bound for
the finite approximants is an explicit input here. -/
theorem centeredLimitState (ρ : ℕ → CenteredFamily d)
    (hbound : ∀ n m x y, ‖ρ n m x y‖ ≤ 1)
    (hstate : ∀ m, ∀ᶠ n in atTop, Positive (ρ n m) ∧ Matrix.trace (ρ n m) = 1)
    (hcons : ∀ m, ∀ᶠ n in atTop, centerTrace m (ρ n (m+1)) = ρ n m) :
    ∃ F : CenteredFamily d, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (ρ ∘ φ) atTop (𝓝 F) ∧
      (∀ m, Positive (F m) ∧ Matrix.trace (F m) = 1) ∧
      (∀ m, centerTrace m (F (m+1)) = F m) := by
  classical
  obtain ⟨F, φ, hφ, ht⟩ := centeredCompact ρ hbound
  have hc (S : Set (CenteredFamily d)) (hS : IsClosed S)
      (he : ∀ᶠ n in atTop, ρ n ∈ S) : F ∈ S :=
    limitClosedConstraint ρ F φ hφ ht S hS he
  refine ⟨F, φ, hφ, ht, ?_, ?_⟩
  · intro m
    constructor
    · constructor
      · intro x y
        have hS : IsClosed {G : CenteredFamily d | G m y x = star (G m x y)} :=
          isClosed_eq (by fun_prop) (by fun_prop)
        exact hc _ hS ((hstate m).mono fun _ hn => hn.1.1 x y)
      · intro v
        have hS : IsClosed {G : CenteredFamily d |
            0 ≤ (∑ x : Word d (2*m+1), ∑ y : Word d (2*m+1),
              star (v x) * G m x y * v y).re} :=
          isClosed_le continuous_const (by fun_prop)
        exact hc _ hS ((hstate m).mono fun _ hn => hn.1.2 v)
    · have hS : IsClosed {G : CenteredFamily d | Matrix.trace (G m) = 1} :=
        isClosed_eq (by unfold Matrix.trace; fun_prop) continuous_const
      exact hc _ hS ((hstate m).mono fun _ hn => hn.2)
  · intro m
    ext x y
    have hS : IsClosed {G : CenteredFamily d |
        centerTrace m (G (m+1)) x y = G m x y} :=
      isClosed_eq (by unfold centerTrace; simp only [Matrix.of_apply]; fun_prop) (by fun_prop)
    exact hc _ hS ((hcons m).mono fun _ hn => congrArg (fun M : Op d (2*m+1) => M x y) hn)

/-- Expectation of any fixed local operator is continuous in the
centered-marginal product topology. -/
theorem centeredExpectationContinuous (m : ℕ) (H : Op d (2*m+1)) :
    Continuous (fun G : CenteredFamily d => expectation (G m) H) := by
  unfold expectation
  fun_prop

/-- A local expectation tending to zero passes to the same centered
subsequence limit. -/
theorem centeredExpectationZero (ρ : ℕ → CenteredFamily d)
    (F : CenteredFamily d) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (ht : Tendsto (ρ ∘ φ) atTop (𝓝 F))
    (m : ℕ) (H : Op d (2*m+1))
    (hz : Tendsto (fun n => expectation (ρ n m) H) atTop (𝓝 0)) :
    expectation (F m) H = 0 := by
  have ha := (centeredExpectationContinuous m H).tendsto F
  exact tendsto_nhds_unique (ha.comp ht) (hz.comp hφ.tendsto_atTop)

/-- A positive lower bound for a fixed local expectation also passes to
the centered limit. -/
theorem centeredExpectationLower (ρ : ℕ → CenteredFamily d)
    (F : CenteredFamily d) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (ht : Tendsto (ρ ∘ φ) atTop (𝓝 F))
    (m : ℕ) (H : Op d (2*m+1)) (ε : ℝ)
    (he : ∀ᶠ n in atTop, ε ≤ expectation (ρ n m) H) :
    ε ≤ expectation (F m) H := by
  have hS : IsClosed {G : CenteredFamily d | ε ≤ expectation (G m) H} :=
    isClosed_le continuous_const (centeredExpectationContinuous m H)
  exact limitClosedConstraint ρ F φ hφ ht _ hS he

end CenteredLimit

section GramEntry
variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Normalized Gram factors give the uniform entry bound required by
centeredCompact. Conversion of an arbitrary positive density matrix
to such a factor is a separate spectral-theory step. -/
theorem normalizedGramEntry (B : Matrix X Y ℂ)
    (h : (∑ i : X, ∑ j : Y, ‖B i j‖ ^ 2) = 1) (x y : X) :
    ‖(B * B.conjTranspose) x y‖ ≤ 1 := by
  classical
  have row (i : X) : (∑ j : Y, ‖B i j‖ ^ 2) ≤ 1 := by
    rw [← h]
    exact Finset.single_le_sum (f := fun k : X => ∑ j : Y, ‖B k j‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  calc
    ‖(B * B.conjTranspose) x y‖ ≤ ∑ j : Y, ‖B x j * star (B y j)‖ := by
      rw [Matrix.mul_apply]
      exact norm_sum_le _ _
    _ = ∑ j : Y, ‖B x j‖ * ‖B y j‖ := by simp
    _ ≤ ∑ j : Y, (‖B x j‖ ^ 2 + ‖B y j‖ ^ 2) / 2 := by
      apply Finset.sum_le_sum
      intro j _
      nlinarith [sq_nonneg (‖B x j‖ - ‖B y j‖)]
    _ = ((∑ j : Y, ‖B x j‖ ^ 2) + ∑ j : Y, ‖B y j‖ ^ 2) / 2 := by
      simp only [div_eq_mul_inv, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ 1 := by linarith [row x, row y]

end GramEntry

section UniqueGroundState

open Filter
open scoped Topology

/-- A compatible density-matrix family on the cofinal centered intervals.
No translation invariance is imposed. -/
def InfiniteDensityFamily (F : CenteredFamily d) : Prop :=
  (∀ m, Positive (F m) ∧ Matrix.trace (F m) = 1) ∧
  (∀ m, centerTrace m (F (m+1)) = F m)

/-- Frustration freeness on every bond of every centered interval.
Thus non-translation-invariant zero-energy states are included. -/
noncomputable def InfiniteFF (h : Matrix (d × d) (d × d) ℂ)
    (F : CenteredFamily d) : Prop :=
  InfiniteDensityFamily F ∧
  ∀ m j, j+1 < 2*m+1 → expectation (F m) (bond h (2*m+1) j) = 0

/-- Compactness step of the relative-energy proof: a sequence of
normalized compressed marginals with vanishing original energy but a
uniformly positive parent observable contradicts uniqueness of the FF
density family. Constructing the compressed marginals and proving these
bounds from LTI and sewing is a separate task. -/
theorem noAnomalousMarginals
    (h : Matrix (d × d) (d × d) ℂ)
    (ω : CenteredFamily d)
    (hunique : ∀ F : CenteredFamily d, InfiniteFF h F → F = ω)
    (m₀ : ℕ) (q : Op d (2*m₀+1))
    (hq : expectation (ω m₀) q = 0)
    (ρ : ℕ → CenteredFamily d)
    (hbound : ∀ n m x y, ‖ρ n m x y‖ ≤ 1)
    (hstate : ∀ m, ∀ᶠ n in atTop, Positive (ρ n m) ∧ Matrix.trace (ρ n m) = 1)
    (hcons : ∀ m, ∀ᶠ n in atTop, centerTrace m (ρ n (m+1)) = ρ n m)
    (henergy : ∀ m j, j+1 < 2*m+1 →
      Tendsto (fun n => expectation (ρ n m) (bond h (2*m+1) j)) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε)
    (hlower : ∀ᶠ n in atTop, ε ≤ expectation (ρ n m₀) q) : False := by
  obtain ⟨F, φ, hφ, ht, hs, hc⟩ := centeredLimitState ρ hbound hstate hcons
  have hFF : InfiniteFF h F := by
    refine ⟨⟨hs, hc⟩, ?_⟩
    intro m j hj
    exact centeredExpectationZero ρ F φ hφ ht m _ (henergy m j hj)
  have heq : F = ω := hunique F hFF
  have hl := centeredExpectationLower ρ F φ hφ ht m₀ q ε hlower
  rw [heq, hq] at hl
  exact (not_le_of_gt hε) hl

/-- Uniqueness also forces the local observable of any asymptotically
FF sequence to converge to the ground-state expectation. This is the
compactness argument used for the periodic ground-space compression. -/
theorem noGroundObservableDeviation
    (h : Matrix (d × d) (d × d) ℂ)
    (ω : CenteredFamily d)
    (hunique : ∀ F : CenteredFamily d, InfiniteFF h F → F = ω)
    (m₀ : ℕ) (A : Op d (2*m₀+1))
    (ρ : ℕ → CenteredFamily d)
    (hbound : ∀ n m x y, ‖ρ n m x y‖ ≤ 1)
    (hstate : ∀ m, ∀ᶠ n in atTop, Positive (ρ n m) ∧ Matrix.trace (ρ n m) = 1)
    (hcons : ∀ m, ∀ᶠ n in atTop, centerTrace m (ρ n (m+1)) = ρ n m)
    (henergy : ∀ m j, j+1 < 2*m+1 →
      Tendsto (fun n => expectation (ρ n m) (bond h (2*m+1) j)) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε)
    (hdev : ∀ᶠ n in atTop,
      ε ≤ |expectation (ρ n m₀) A - expectation (ω m₀) A|) : False := by
  obtain ⟨F, φ, hφ, ht, hs, hc⟩ := centeredLimitState ρ hbound hstate hcons
  have hFF : InfiniteFF h F := by
    refine ⟨⟨hs, hc⟩, ?_⟩
    intro m j hj
    exact centeredExpectationZero ρ F φ hφ ht m _ (henergy m j hj)
  have heq : F = ω := hunique F hFF
  let S : Set (CenteredFamily d) :=
    {G | ε ≤ |expectation (G m₀) A - expectation (ω m₀) A|}
  have hS : IsClosed S := isClosed_le continuous_const
    (((centeredExpectationContinuous m₀ A).sub continuous_const).abs)
  have hl : F ∈ S := limitClosedConstraint ρ F φ hφ ht S hS hdev
  change ε ≤ |expectation (F m₀) A - expectation (ω m₀) A| at hl
  rw [heq, sub_self, abs_zero] at hl
  exact (not_le_of_gt hε) hl

end UniqueGroundState

end LTI.Chain

#print axioms LTI.Chain.partialTraceLeftPairing

#print axioms LTI.Chain.partialTraceRightPairing
#print axioms LTI.Chain.complementCompression

#print axioms LTI.Chain.centeredCompact
#print axioms LTI.Chain.limitClosedConstraint
#print axioms LTI.Chain.centeredLimitState
#print axioms LTI.Chain.centeredExpectationContinuous
#print axioms LTI.Chain.centeredExpectationZero
#print axioms LTI.Chain.centeredExpectationLower
#print axioms LTI.Chain.normalizedGramEntry

#print axioms LTI.Chain.noAnomalousMarginals
#print axioms LTI.Chain.noGroundObservableDeviation
