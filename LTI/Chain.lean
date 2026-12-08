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
  exact fun x y => if hj : j+1 < n then
    if ∀ i : Fin n, i.val ≠ j → i.val ≠ j+1 → x i = y i then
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

section MatrixBridge

set_option maxHeartbeats 1000000

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable [DecidableEq d]

/-- The concrete positivity used by finite LTI feasibility agrees with
Mathlib's positive semidefinite predicate. -/
theorem positiveIffPSD (ρ : Op d n) : Positive ρ ↔ ρ.PosSemidef := by
  classical
  constructor
  · intro h
    have hh : ρ.IsHermitian := by
      ext x y
      simp only [Matrix.conjTranspose_apply]
      exact (h.1 y x).symm
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    refine ⟨hh, ?_⟩
    intro v
    apply Complex.nonneg_iff.mpr
    constructor
    · simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using h.2 v
    · have he := hh.star_dotProduct_mulVec_comm v v
      have hi := congrArg Complex.im he
      simp at hi
      linarith
  · intro h
    refine ⟨?_, ?_⟩
    · intro x y
      exact (h.isHermitian.apply y x).symm
    · intro v
      simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using h.re_dotProduct_nonneg v

/-- Pairing in the actual LTI definition is the real trace pairing. -/
theorem expectationTrace (ρ H : Op d n) :
    expectation ρ H = (Matrix.trace (ρ * H)).re := by
  rfl

/-- Positive pairing of unnormalized density and positive observable,
obtained from a Gram factor and cyclicity of the trace. -/
theorem expectationPSDNonneg (ρ H : Op d n)
    (hρ : ρ.PosSemidef) (hH : H.PosSemidef) :
    0 ≤ expectation ρ H := by
  obtain ⟨B, hB⟩ :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  rw [expectationTrace, hB, Matrix.star_eq_conjTranspose, Matrix.mul_assoc,
    Matrix.trace_mul_comm B.conjTranspose]
  exact (Complex.nonneg_iff.mp (hH.mul_mul_conjTranspose_same B).trace_nonneg).1

/-- Compress by the complement of a Hermitian support projection. -/
theorem compressedPositive (ρ P : Op d n) (hρ : Positive ρ)
    (hP : P.IsHermitian) :
    Positive ((1-P) * ρ * (1-P)) := by
  apply (positiveIffPSD _).mpr
  have hX : (1-P).conjTranspose = 1-P := by
    simp [Matrix.conjTranspose_sub, hP.eq]
  have hh := ((positiveIffPSD ρ).mp hρ).mul_mul_conjTranspose_same (1-P)
  rwa [hX] at hh

/-- The projected density has exactly the original energy expectation
for every local operator annihilating the MPS support on both sides. -/
theorem compressedExpectation (ρ P H : Op d n)
    (hL : P * H = 0) (hR : H * P = 0) :
    expectation ((1-P) * ρ * (1-P)) H = expectation ρ H := by
  rw [expectationTrace, expectationTrace]
  apply congrArg Complex.re
  calc
    Matrix.trace ((1-P) * ρ * (1-P) * H) =
        Matrix.trace ((1-P) * (ρ * ((1-P) * H))) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((ρ * ((1-P) * H)) * (1-P)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (ρ * ((1-P) * H * (1-P))) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (ρ * H) := by rw [complementCompression P H hL hR]

/-- An arbitrary normalized positive matrix admits a normalized Gram
factor, so its entries satisfy the bound used in compact extraction. -/
theorem normalizedPositiveEntry (ρ : Op d n)
    (hρ : Positive ρ) (ht : Matrix.trace ρ = 1)
    (x y : Word d n) : ‖ρ x y‖ ≤ 1 := by
  have hp := (positiveIffPSD ρ).mp hρ
  obtain ⟨A, ha⟩ :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  let B := A.conjTranspose
  have hB : ρ = B * B.conjTranspose := by
    simpa [B, Matrix.star_eq_conjTranspose] using ha
  have htr : (∑ i : Word d n, ∑ j : Word d n, ‖B i j‖ ^ 2) = 1 := by
    have hre := congrArg Complex.re ht
    rw [hB] at hre
    simpa [Matrix.trace, Matrix.mul_apply, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow] using hre
  rw [hB]
  exact normalizedGramEntry B htr x y

/-- Discarding the first site preserves positivity, by summing positive
principal submatrices. -/
theorem traceFirstPositive (ρ : Op d (n+1)) (hρ : Positive ρ) :
    Positive (traceFirst ρ) := by
  apply (positiveIffPSD _).mpr
  have h : ρ.PosSemidef := (positiveIffPSD _).mp hρ
  have he : traceFirst ρ = ∑ a : d, ρ.submatrix (Fin.cons a) (Fin.cons a) := by
    ext x y
    simp [traceFirst, Matrix.sum_apply, Matrix.submatrix_apply]
  rw [he]
  exact Matrix.posSemidef_sum _ (fun a _ => h.submatrix (Fin.cons a))

/-- Discarding the last site preserves positivity. -/
theorem traceLastPositive (ρ : Op d (n+1)) (hρ : Positive ρ) :
    Positive (traceLast ρ) := by
  apply (positiveIffPSD _).mpr
  have h : ρ.PosSemidef := (positiveIffPSD _).mp hρ
  have he : traceLast ρ = ∑ a : d, ρ.submatrix (fun x => Fin.snoc x a) (fun x => Fin.snoc x a) := by
    ext x y
    simp [traceLast, Matrix.sum_apply, Matrix.submatrix_apply]
  rw [he]
  exact Matrix.posSemidef_sum _ (fun a _ => h.submatrix (fun x => Fin.snoc x a))

/-- Partial trace over the two outer sites of an odd interval preserves
positivity. The proof does not assume translation invariance. -/
theorem centerTracePositive (m : ℕ) (ρ : Op d (2*(m+1)+1)) (hρ : Positive ρ) :
    Positive (centerTrace m ρ) := by
  apply (positiveIffPSD _).mpr
  have h : ρ.PosSemidef := (positiveIffPSD _).mp hρ
  have he : centerTrace m ρ =
      ∑ a : d, ∑ b : d,
        ρ.submatrix (fun x : Word d (2*m+1) => Fin.cons a (Fin.snoc x b))
          (fun x : Word d (2*m+1) => Fin.cons a (Fin.snoc x b)) := by
    ext x y
    simp [centerTrace, Matrix.sum_apply, Matrix.submatrix_apply]
  rw [he]
  exact Matrix.posSemidef_sum _ (fun a _ =>
    Matrix.posSemidef_sum _ (fun b _ => h.submatrix
      (fun x : Word d (2*m+1) => Fin.cons a (Fin.snoc x b))))

/-- Trace preservation under one-site partial trace. -/
theorem traceFirstTrace (ρ : Op d (n+1)) :
    Matrix.trace (traceFirst ρ) = Matrix.trace ρ := by
  classical
  change (∑ x : Word d n, ∑ a : d, ρ (Fin.cons a x) (Fin.cons a x)) = _
  rw [Finset.sum_comm]
  let e : d × Word d n ≃ Word d (n+1) := Fin.consEquiv (fun _ => d)
  calc
    (∑ a : d, ∑ x : Word d n, ρ (Fin.cons a x) (Fin.cons a x)) =
        ∑ p : d × Word d n, ρ (e p) (e p) := by
          rw [Fintype.sum_prod_type]
          rfl
    _ = Matrix.trace ρ := e.sum_comp (fun x => ρ x x)

/-- Trace preservation under the other one-site partial trace. -/
theorem traceLastTrace (ρ : Op d (n+1)) :
    Matrix.trace (traceLast ρ) = Matrix.trace ρ := by
  classical
  change (∑ x : Word d n, ∑ a : d, ρ (Fin.snoc x a) (Fin.snoc x a)) = _
  rw [Finset.sum_comm]
  let e : d × Word d n ≃ Word d (n+1) := Fin.snocEquiv (fun _ => d)
  calc
    (∑ a : d, ∑ x : Word d n, ρ (Fin.snoc x a) (Fin.snoc x a)) =
        ∑ p : d × Word d n, ρ (e p) (e p) := by
          rw [Fintype.sum_prod_type]
          rfl
    _ = Matrix.trace ρ := e.sum_comp (fun x => ρ x x)

/-- Centered restriction preserves the trace; both outer-site sums
are ordinary one-site partial traces. -/
theorem centerTraceTrace (m : ℕ) (ρ : Op d (2*(m+1)+1)) :
    Matrix.trace (centerTrace m ρ) = Matrix.trace ρ := by
  classical
  have he : centerTrace m ρ = traceLast (traceFirst ρ) := by
    ext x y
    change (∑ a : d, ∑ b : d, ρ (Fin.cons a (Fin.snoc x b))
      (Fin.cons a (Fin.snoc y b))) =
      ∑ b : d, ∑ a : d, ρ (Fin.cons a (Fin.snoc x b))
        (Fin.cons a (Fin.snoc y b))
    rw [Finset.sum_comm]
  rw [he, traceLastTrace, traceFirstTrace]

/-- Every normalized positive centered restriction has the entry bound
needed for the compactness theorem. -/
theorem centerTraceEntry (m : ℕ) (ρ : Op d (2*(m+1)+1))
    (hp : Positive ρ) (ht : Matrix.trace ρ = 1)
    (x y : Word d (2*m+1)) :
    ‖centerTrace m ρ x y‖ ≤ 1 := by
  apply normalizedPositiveEntry
  · exact centerTracePositive m ρ hp
  · rw [centerTraceTrace, ht]

end MatrixBridge

section FiniteMarginalConstruction

open Filter
open scoped Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable [DecidableEq d]

set_option maxHeartbeats 1000000

/-- All centered restrictions of a single finite-volume matrix.
Unavailable larger volumes are padded by zero, not by arbitrary states. -/
def centeredRestriction : (N : ℕ) → Op d (2*N+1) → (m : ℕ) → Op d (2*m+1)
  | 0, ρ => fun m =>
      if hm : m = 0 then cast (congrArg (fun k : ℕ => Op d (2*k+1)) hm.symm) ρ else 0
  | N+1, ρ => fun m =>
      if hm : m = N+1 then cast (congrArg (fun k : ℕ => Op d (2*k+1)) hm.symm) ρ
      else centeredRestriction N (centerTrace N ρ) m

theorem centeredRestrictionTop (N : ℕ) (ρ : Op d (2*N+1)) :
    centeredRestriction N ρ N = ρ := by
  cases N <;> simp [centeredRestriction] <;> rfl

theorem centeredRestrictionBelow (N m : ℕ) (ρ : Op d (2*(N+1)+1))
    (hm : m ≤ N) :
    centeredRestriction (N+1) ρ m = centeredRestriction N (centerTrace N ρ) m := by
  simp only [centeredRestriction, dite_eq_right (show m ≠ N+1 by omega)]

theorem centeredRestrictionAbove (N m : ℕ) (ρ : Op d (2*N+1))
    (hm : N < m) : centeredRestriction N ρ m = 0 := by
  induction N generalizing m with
  | zero =>
      simp [centeredRestriction, show m ≠ 0 by omega]
  | succ N ih =>
      simp only [centeredRestriction, dite_eq_right (show m ≠ N+1 by omega)]
      exact ih m (centerTrace N ρ) (by omega)

/-- Every available marginal has the same trace as the original
finite-volume matrix and remains positive. -/
theorem centeredRestrictionState (N m : ℕ) (ρ : Op d (2*N+1))
    (hp : Positive ρ) (hm : m ≤ N) :
    Positive (centeredRestriction N ρ m) ∧
      Matrix.trace (centeredRestriction N ρ m) = Matrix.trace ρ := by
  induction N generalizing m with
  | zero =>
      have he : m = 0 := by omega
      subst m
      rw [centeredRestrictionTop]
      exact ⟨hp, rfl⟩
  | succ N ih =>
      by_cases he : m = N+1
      · subst m
        rw [centeredRestrictionTop]
        exact ⟨hp, rfl⟩
      · rw [centeredRestrictionBelow N m ρ (by omega)]
        obtain ⟨hpos, htr⟩ := ih m (centerTrace N ρ) (centerTracePositive N ρ hp) (by omega)
        exact ⟨hpos, htr.trans (centerTraceTrace N ρ)⟩

/-- Exact finite-volume consistency at every available pair of
consecutive centered intervals. -/
theorem centeredRestrictionCons (N m : ℕ) (ρ : Op d (2*N+1))
    (hm : m < N) :
    centerTrace m (centeredRestriction N ρ (m+1)) =
      centeredRestriction N ρ m := by
  induction N generalizing m with
  | zero => omega
  | succ N ih =>
      by_cases he : m = N
      · subst m
        rw [centeredRestrictionTop, centeredRestrictionBelow N N ρ (le_refl N),
          centeredRestrictionTop]
      · rw [centeredRestrictionBelow N (m+1) ρ (by omega),
          centeredRestrictionBelow N m ρ (by omega)]
        exact ih m (centerTrace N ρ) (by omega)

/-- Real nonnegative scaling of the explicit finite density matrix. -/
theorem positiveRealScale (ρ : Op d n) (hp : Positive ρ)
    (a : ℝ) (ha : 0 ≤ a) : Positive ((a : ℂ) • ρ) := by
  apply (positiveIffPSD _).mpr
  apply ((positiveIffPSD ρ).mp hp).smul
  exact Complex.nonneg_iff.mpr ⟨by simpa using ha, by simp⟩

theorem expectationRealScale (ρ H : Op d n) (a : ℝ) :
    expectation ((a : ℂ) • ρ) H = a * expectation ρ H := by
  rw [expectationTrace, expectationTrace, Matrix.smul_mul, Matrix.trace_smul]
  simp [smul_eq_mul, Complex.mul_re]

theorem centerTraceScale (m : ℕ) (ρ : Op d (2*(m+1)+1)) (a : ℂ) :
    centerTrace m (a • ρ) = a • centerTrace m ρ := by
  ext x y
  simp [centerTrace, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- Normalize the finite-volume marginals by their common real trace.
The trace is a parameter so the exact original trace equation can be
retained as a separate hypothesis. -/
noncomputable def normalizedRestriction (N : ℕ) (ρ : Op d (2*N+1))
    (t : ℝ) : (m : ℕ) → Op d (2*m+1) :=
  fun m => ((t⁻¹ : ℝ) : ℂ) • (centeredRestriction N ρ m : Op d (2*m+1))

theorem normalizedRestrictionState (N m : ℕ) (ρ : Op d (2*N+1))
    (t : ℝ) (ht : 0 < t) (hp : Positive ρ) (htr : Matrix.trace ρ = (t : ℂ))
    (hm : m ≤ N) :
    Positive (normalizedRestriction N ρ t m) ∧
      Matrix.trace (normalizedRestriction N ρ t m) = 1 := by
  obtain ⟨hpos, htrace⟩ := centeredRestrictionState N m ρ hp hm
  constructor
  · exact positiveRealScale _ hpos _ (inv_nonneg.mpr ht.le)
  · have htC : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
    unfold normalizedRestriction
    rw [Matrix.trace_smul, htrace, htr]
    simp [smul_eq_mul, htC]

theorem normalizedRestrictionCons (N m : ℕ) (ρ : Op d (2*N+1))
    (t : ℝ) (hm : m < N) :
    centerTrace m (normalizedRestriction N ρ t (m+1)) =
      normalizedRestriction N ρ t m := by
  unfold normalizedRestriction
  rw [centerTraceScale, centeredRestrictionCons N m ρ hm]

theorem normalizedRestrictionEntry (N m : ℕ) (ρ : Op d (2*N+1))
    (t : ℝ) (ht : 0 < t) (hp : Positive ρ) (htr : Matrix.trace ρ = (t : ℂ))
    (x y : Word d (2*m+1)) : ‖normalizedRestriction N ρ t m x y‖ ≤ 1 := by
  by_cases hm : m ≤ N
  · obtain ⟨hpos, htrace⟩ := normalizedRestrictionState N m ρ t ht hp htr hm
    exact normalizedPositiveEntry _ hpos htrace x y
  · have hz := centeredRestrictionAbove N m ρ (by omega)
    simp [normalizedRestriction, hz]

/-- The compactness contradiction applied to a sequence of ACTUAL
finite-volume matrices of bounded, nonzero mass. Compatibility,
normalization and entry bounds are now conclusions of the explicit
restriction construction, not independent hypotheses.

The remaining physical input is to construct these matrices from
positive LTI counterexamples by support compression and prove the
trace bound and local-observable conditions below. -/
theorem noFiniteAnomalousSequence
    (h : Matrix (d × d) (d × d) ℂ) (ω : CenteredFamily d)
    (hunique : ∀ F : CenteredFamily d, InfiniteFF h F → F = ω)
    (m₀ : ℕ) (q : Op d (2*m₀+1)) (hq : expectation (ω m₀) q = 0)
    (τ : (N : ℕ) → Op d (2*N+1)) (t : ℕ → ℝ) (M : ℝ)
    (hM : 0 < M)
    (hp : ∀ N, Positive (τ N))
    (htr : ∀ N, Matrix.trace (τ N) = (t N : ℂ))
    (hmass : ∀ N, 1 ≤ t N ∧ t N ≤ M)
    (henergy : ∀ m j, j+1 < 2*m+1 →
      Tendsto (fun N => expectation (centeredRestriction N (τ N) m)
        (bond h (2*m+1) j)) atTop (𝓝 0))
    (hparent : ∀ᶠ N in atTop, expectation (centeredRestriction N (τ N) m₀) q = 1) :
    False := by
  let ρ : ℕ → CenteredFamily d := fun N => normalizedRestriction N (τ N) (t N)
  have ht (N : ℕ) : 0 < t N := lt_of_lt_of_le (by norm_num) (hmass N).1
  have hi (N : ℕ) : 0 ≤ (t N)⁻¹ := inv_nonneg.mpr (ht N).le
  have hi1 (N : ℕ) : (t N)⁻¹ ≤ 1 := by
    calc
      (t N)⁻¹ = (t N)⁻¹ * 1 := by ring
      _ ≤ (t N)⁻¹ * t N := mul_le_mul_of_nonneg_left (hmass N).1 (hi N)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt (ht N))
  have hbound (N m : ℕ) (x y : Word d (2*m+1)) : ‖ρ N m x y‖ ≤ 1 :=
    normalizedRestrictionEntry N m (τ N) (t N) (ht N) (hp N) (htr N) x y
  have hstate (m : ℕ) : ∀ᶠ N in atTop, Positive (ρ N m) ∧ Matrix.trace (ρ N m) = 1 := by
    filter_upwards [eventually_ge_atTop m] with N hm
    exact normalizedRestrictionState N m (τ N) (t N) (ht N) (hp N) (htr N) hm
  have hcons (m : ℕ) : ∀ᶠ N in atTop, centerTrace m (ρ N (m+1)) = ρ N m := by
    filter_upwards [eventually_ge_atTop (m+1)] with N hm
    exact normalizedRestrictionCons N m (τ N) (t N) (by omega)
  have he (m j : ℕ) (hj : j+1 < 2*m+1) :
      Tendsto (fun N => expectation (ρ N m) (bond h (2*m+1) j)) atTop (𝓝 0) := by
    have H := henergy m j hj
    rw [Metric.tendsto_atTop] at H ⊢
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := H ε hε
    refine ⟨N₀, fun N hN => ?_⟩
    have hh := hN₀ N hN
    rw [Real.dist_eq, sub_zero] at hh ⊢
    change |expectation ((((t N)⁻¹ : ℝ) : ℂ) • (centeredRestriction N (τ N) m : Op d (2*m+1)))
      (bond h (2*m+1) j)| < ε
    rw [expectationRealScale, abs_mul, abs_of_nonneg (hi N)]
    calc
      _ ≤ 1 * |expectation (centeredRestriction N (τ N) m)
          (bond h (2*m+1) j)| :=
        mul_le_mul_of_nonneg_right (hi1 N) (abs_nonneg _)
      _ < ε := by simpa using hh
  have hl : ∀ᶠ N in atTop, 1/M ≤ expectation (ρ N m₀) q := by
    filter_upwards [hparent] with N hN
    change 1/M ≤ expectation ((((t N)⁻¹ : ℝ) : ℂ) • (centeredRestriction N (τ N) m₀ : Op d (2*m₀+1))) q
    rw [expectationRealScale, hN, mul_one]
    apply (div_le_iff₀ hM).mpr
    calc
      1 = (t N)⁻¹ * t N := (inv_mul_cancel₀ (ne_of_gt (ht N))).symm
      _ ≤ (t N)⁻¹ * M := mul_le_mul_of_nonneg_left (hmass N).2 (hi N)
  exact noAnomalousMarginals h ω hunique m₀ q hq ρ hbound hstate hcons he
    (1/M) (div_pos (by norm_num) hM) hl

end FiniteMarginalConstruction

section ObservableRestriction

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable [DecidableEq d]
set_option maxHeartbeats 1000000

section GeneralLift
variable {A B X : Type*} [Fintype A] [Fintype B] [Fintype X] [DecidableEq A]

/-- Local observable tensored with identity on the environment, in
arbitrary physical coordinates specified by a bijection. -/
def liftAlong (e : A × B ≃ X) (H : Matrix B B ℂ) : Matrix X X ℂ :=
  Matrix.of fun x y =>
    if (e.symm x).1 = (e.symm y).1 then H (e.symm x).2 (e.symm y).2 else 0

def reduceAlong (e : A × B ≃ X) (ρ : Matrix X X ℂ) : Matrix B B ℂ :=
  Matrix.of fun b c => ∑ a : A, ρ (e (a,b)) (e (a,c))

/-- Exact trace duality of a partial trace and the local embedding.
The bijection is arbitrary; this is valid also for nonnormalized matrices. -/
theorem liftAlongTrace (e : A × B ≃ X) (ρ : Matrix X X ℂ)
    (H : Matrix B B ℂ) :
    Matrix.trace (ρ * liftAlong e H) = Matrix.trace (reduceAlong e ρ * H) := by
  classical
  simp only [Matrix.trace, Matrix.mul_apply]
  calc
    (∑ x : X, ∑ y : X, ρ x y * liftAlong e H y x) =
        ∑ p : A × B, ∑ q : A × B, ρ (e p) (e q) * liftAlong e H (e q) (e p) := by
          rw [← e.sum_comp (fun x => ∑ y : X, ρ x y * liftAlong e H y x)]
          apply Finset.sum_congr rfl
          intro p _
          exact (e.sum_comp (fun y => ρ (e p) y * liftAlong e H y (e p))).symm
    _ = ∑ a : A, ∑ b : B, ∑ c : B, ρ (e (a,b)) (e (a,c)) * H c b := by
          simp only [Fintype.sum_prod_type, liftAlong, Matrix.of_apply,
            Equiv.symm_apply_apply, mul_ite, mul_zero]
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.sum_comm]
          simp
    _ = ∑ b : B, ∑ c : B, reduceAlong e ρ b c * H c b := by
          simp only [reduceAlong, Matrix.of_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.sum_comm]

end GeneralLift

/-- The two outer physical sites and the centered inner word uniquely
specify an enlarged centered word. -/
def centerEquiv (m : ℕ) : (d × d) × Word d (2*m+1) ≃ Word d (2*(m+1)+1) :=
  (Equiv.prodAssoc d d (Word d (2*m+1))).trans
    ((Equiv.prodCongr (Equiv.refl d) (Fin.snocEquiv (fun _ => d))).trans
      (Fin.consEquiv (fun _ => d)))

theorem centerEquivApply (m : ℕ) (a b : d) (x : Word d (2*m+1)) :
    centerEquiv m ((a,b),x) = Fin.cons a (Fin.snoc x b) := rfl

def centerLift (m : ℕ) (H : Op d (2*m+1)) : Op d (2*(m+1)+1) :=
  liftAlong (centerEquiv m) H

theorem centerTraceReduce (m : ℕ) (ρ : Op d (2*(m+1)+1)) :
    centerTrace m ρ = reduceAlong (centerEquiv m) ρ := by
  ext x y
  simp [centerTrace, reduceAlong, Fintype.sum_prod_type, centerEquivApply]

/-- Physical centered restriction preserves local expectations exactly. -/
theorem centerTraceExpectation (m : ℕ) (ρ : Op d (2*(m+1)+1))
    (H : Op d (2*m+1)) :
    expectation (centerTrace m ρ) H = expectation ρ (centerLift m H) := by
  rw [expectationTrace, expectationTrace, centerTraceReduce]
  exact congrArg Complex.re (liftAlongTrace (centerEquiv m) ρ H).symm

/-- Iterated lifting to the full physical volume. The zero branch is
never used for available intervals. -/
def centeredLift (m : ℕ) (H : Op d (2*m+1)) : (N : ℕ) → Op d (2*N+1)
  | 0 => if hm : 0 = m then cast (congrArg (fun k : ℕ => Op d (2*k+1)) hm.symm) H else 0
  | N+1 => if hm : N+1 = m then cast (congrArg (fun k : ℕ => Op d (2*k+1)) hm.symm) H
      else centerLift N (centeredLift m H N)

theorem centeredLiftTop (m : ℕ) (H : Op d (2*m+1)) :
    centeredLift m H m = H := by
  cases m <;> simp [centeredLift] <;> rfl

theorem centeredRestrictionExpectation (N m : ℕ) (ρ : Op d (2*N+1))
    (H : Op d (2*m+1)) (hm : m ≤ N) :
    expectation (centeredRestriction N ρ m) H =
      expectation ρ (centeredLift m H N) := by
  induction N generalizing m with
  | zero =>
      have he : m = 0 := by omega
      subst m
      rw [centeredRestrictionTop, centeredLiftTop]
  | succ N ih =>
      by_cases he : m = N+1
      · subst m
        rw [centeredRestrictionTop, centeredLiftTop]
      · rw [centeredRestrictionBelow N m ρ (by omega)]
        rw [ih m (centerTrace N ρ) H (by omega), centerTraceExpectation]
        simp only [centeredLift, dite_eq_right (show N+1 ≠ m by omega)]

/-- For an orthogonal support projection the trace of its complement
compression equals the expectation of the complementary projection. -/
theorem compressedMass (ρ P : Op d n) (hP : P * P = P) :
    (Matrix.trace ((1-P) * ρ * (1-P))).re = expectation ρ (1-P) := by
  rw [expectationTrace]
  apply congrArg Complex.re
  have hX : (1-P) * (1-P) = 1-P := by
    calc
      (1-P) * (1-P) = (1-P) - (P - P*P) := by
        simp only [sub_mul, mul_sub, one_mul, mul_one]
      _ = 1-P := by rw [hP, sub_self, sub_zero]
  calc
    Matrix.trace ((1-P) * ρ * (1-P)) =
        Matrix.trace (ρ * (1-P) * (1-P)) := by
          rw [Matrix.mul_assoc (1-P) ρ (1-P), Matrix.trace_mul_comm (1-P)]
    _ = Matrix.trace (ρ * (1-P)) := by rw [Matrix.mul_assoc, hX]

/-- Compression does not lose the unit parent-observable expectation.
Its trace is at least one whenever the observable is a positive
contraction annihilating the removed support. -/
theorem compressedMassLower (ρ P Q : Op d n) (hp : Positive ρ)
    (hP : P.IsHermitian) (hL : P * Q = 0) (hR : Q * P = 0)
    (hQ : (1-Q).PosSemidef) (hn : expectation ρ Q = 1) :
    1 ≤ (Matrix.trace ((1-P) * ρ * (1-P))).re := by
  let τ := (1-P) * ρ * (1-P)
  have hτ : Positive τ := compressedPositive ρ P hp hP
  have he : expectation τ Q = 1 := (compressedExpectation ρ P Q hL hR).trans hn
  have h := expectationPSDNonneg τ (1-Q) ((positiveIffPSD τ).mp hτ) hQ
  rw [expectationTrace, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re] at h
  rw [expectationTrace] at he
  change 1 ≤ (Matrix.trace τ).re
  linarith

end ObservableRestriction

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

#print axioms LTI.Chain.positiveIffPSD
#print axioms LTI.Chain.expectationTrace
#print axioms LTI.Chain.expectationPSDNonneg
#print axioms LTI.Chain.compressedPositive
#print axioms LTI.Chain.compressedExpectation
#print axioms LTI.Chain.normalizedPositiveEntry

#print axioms LTI.Chain.traceFirstPositive
#print axioms LTI.Chain.traceLastPositive
#print axioms LTI.Chain.centerTracePositive
#print axioms LTI.Chain.traceFirstTrace
#print axioms LTI.Chain.traceLastTrace
#print axioms LTI.Chain.centerTraceTrace
#print axioms LTI.Chain.centerTraceEntry

#print axioms LTI.Chain.centeredRestrictionTop
#print axioms LTI.Chain.centeredRestrictionBelow
#print axioms LTI.Chain.centeredRestrictionAbove
#print axioms LTI.Chain.centeredRestrictionState
#print axioms LTI.Chain.centeredRestrictionCons
#print axioms LTI.Chain.positiveRealScale
#print axioms LTI.Chain.expectationRealScale
#print axioms LTI.Chain.centerTraceScale
#print axioms LTI.Chain.normalizedRestrictionState
#print axioms LTI.Chain.normalizedRestrictionCons
#print axioms LTI.Chain.normalizedRestrictionEntry
#print axioms LTI.Chain.noFiniteAnomalousSequence

#print axioms LTI.Chain.liftAlongTrace
#print axioms LTI.Chain.centerEquivApply
#print axioms LTI.Chain.centerTraceReduce
#print axioms LTI.Chain.centerTraceExpectation
#print axioms LTI.Chain.centeredLiftTop
#print axioms LTI.Chain.centeredRestrictionExpectation
#print axioms LTI.Chain.compressedMass
#print axioms LTI.Chain.compressedMassLower
