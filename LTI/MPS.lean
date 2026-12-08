import Mathlib

open scoped BigOperators
namespace LTI.MPS

variable {D P Q O J V : Type*} [Fintype D] [Fintype P] [Fintype Q]
  [Fintype O] [Fintype J] [Fintype V]

/-- Physical coefficients of an MPS tensor with two virtual indices. -/
abbrev Tensor (P D : Type*) := P → Matrix D D ℂ

/-- Coefficients for concatenation of two physical blocks. -/
def join (U : Tensor P D) (W : Tensor Q D) : Tensor (P × Q) D :=
  fun pq => U pq.1 * W pq.2

/-- Contraction of the reset outer indices through the buffer tensor.
This is the unwhitened coefficient identity at the heart of sewing. -/
theorem sewingContraction (R B L : Matrix D D ℂ) (a c : D) :
    (∑ x : D, ∑ y : D, R a y * B y x * L x c) =
      ((R * B) * L) a c := by
  simp only [Matrix.mul_apply, Finset.sum_mul]

/-- A local interaction annihilates all boundary vectors of a tensor. -/
def Annihilates (h : Matrix P P ℂ) (T : Tensor P D) : Prop :=
  ∀ p : P, ∀ a b : D, (∑ i : P, h p i * T i a b) = 0

/-- Annihilation survives arbitrary virtual contractions on either side.
The surrounding matrices may depend on the exterior physical indices. -/
theorem contextAnnihilation (h : Matrix P P ℂ) (T : Tensor P D)
    (hz : Annihilates h T) (L R : Matrix D D ℂ) (p : P) (a b : D) :
    (∑ i : P, h p i * ((L * T i) * R) a b) = 0 := by
  calc
    (∑ i : P, h p i * ((L * T i) * R) a b) =
        ∑ y : D, ∑ x : D, L a x * (∑ i : P, h p i * T i x y) * R y b := by
      simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by simp [hz p]

/-- Complex virtual reset, including output space larger than the input
outer space (an appended buffer), preserves total squared mass. -/
theorem complexResetMass (ω : V → ℂ) (x : O → J → ℂ)
    (hω : (∑ a : V, ‖ω a‖ ^ 2) = 1) :
    (∑ j : O, ∑ a : V, ∑ b : J, ‖ω a * x j b‖ ^ 2) =
      ∑ j : O, ∑ b : J, ‖x j b‖ ^ 2 := by
  apply Finset.sum_congr rfl
  intro j _
  calc
    (∑ a : V, ∑ b : J, ‖ω a * x j b‖ ^ 2) =
        ∑ a : V, ‖ω a‖ ^ 2 * (∑ b : J, ‖x j b‖ ^ 2) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [norm_mul]
      ring
    _ = _ := by rw [← Finset.sum_mul, hω, one_mul]

section Excitation

/-- Boundary map of a physical block, with two virtual endpoints. -/
def blockMatrix (T : Tensor P D) : Matrix P (D × D) ℂ :=
  Matrix.of fun p ab => T p ab.1 ab.2

/-- Coefficients of the buffer with virtual indices in reversed order,
as required by the periodic trace contraction. -/
def bufferColumn (B : Tensor Q D) (q : Q) : D × D → ℂ :=
  fun ab => B q ab.2 ab.1

/-- The unnormalised periodic MPS is the contraction of the block map
with the reversed buffer coefficients. -/
theorem periodicTraceCoefficient (T : Tensor P D) (B : Tensor Q D)
    (p : P) (q : Q) :
    (Matrix.mulVec (blockMatrix T) (bufferColumn B q)) p = Matrix.trace (T p * B q) := by
  simp [blockMatrix, bufferColumn, Matrix.mulVec, dotProduct, Matrix.trace,
    Matrix.mul_apply, Fintype.sum_prod_type]

/-- Injectivity of the physical block map suffices for a local operator
that replaces all its virtual columns by any prescribed family.
The same operator works for every buffer vector. -/
theorem fixedLocalExcitation
    (T : Tensor P D) (F : Matrix P (D × D) ℂ)
    (hT : Function.Injective (blockMatrix T).mulVecLin) :
    ∃ A : (P → ℂ) →ₗ[ℂ] (P → ℂ),
      ∀ x : D × D → ℂ, A ((blockMatrix T).mulVecLin x) = F.mulVecLin x := by
  let V := (blockMatrix T).mulVecLin
  have hv : LinearMap.ker V = ⊥ := LinearMap.ker_eq_bot.mpr hT
  obtain ⟨G, hG⟩ := V.exists_leftInverse_of_injective hv
  refine ⟨F.mulVecLin.comp G, ?_⟩
  intro x
  have hgx : G (V x) = x := by
    change (G.comp V) x = x
    rw [hG]
    rfl
  change F.mulVecLin (G (V x)) = F.mulVecLin x
  rw [hgx]

/-- A single local excitation realizes the entire family of prescribed
coefficients for every finite buffer space and every buffer tensor. -/
theorem bufferedLocalExcitation
    (T : Tensor P D) (F : Matrix P (D × D) ℂ)
    (hT : Function.Injective (blockMatrix T).mulVecLin) :
    ∃ A : (P → ℂ) →ₗ[ℂ] (P → ℂ),
      ∀ (Q' : Type) [Fintype Q'] (B : Tensor Q' D) (q : Q'),
        A (fun p => Matrix.trace (T p * B q)) =
          F.mulVecLin (bufferColumn B q) := by
  obtain ⟨A, hA⟩ := fixedLocalExcitation T F hT
  refine ⟨A, ?_⟩
  intro Q' _ B q
  have h : (fun p => Matrix.trace (T p * B q)) =
      (blockMatrix T).mulVecLin (bufferColumn B q) := by
    funext p
    exact (periodicTraceCoefficient T B p q).symm
  rw [h]
  exact hA (bufferColumn B q)

end Excitation

section PhysicalReset

/-- Rectangular Kraus matrix implementing reset of the outer virtual
index while retaining the inner virtual index. -/
noncomputable def resetMatrix (η : V → ℂ) (j : O) : Matrix (V × J) (O × J) ℂ := by
  classical
  exact Matrix.of fun z x =>
    if x.1 = j then (if x.2 = z.2 then η z.1 else 0) else 0

theorem resetMatrixApply (η : V → ℂ) (j : O) (x : O × J → ℂ)
    (z : V × J) :
    Matrix.mulVec (resetMatrix η j) x z = η z.1 * x (j,z.2) := by
  classical
  simp [resetMatrix, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul]

/-- The actual rectangular reset matrices preserve the total mass,
when summed over the input outer-index outcomes. -/
theorem rectangularResetMass (η : V → ℂ) (x : O × J → ℂ)
    (hη : (∑ v : V, ‖η v‖ ^ 2) = 1) :
    (∑ j : O, ∑ z : V × J, ‖Matrix.mulVec (resetMatrix η j) x z‖ ^ 2) =
      ∑ z : O × J, ‖x z‖ ^ 2 := by
  simp only [resetMatrixApply, Fintype.sum_prod_type]
  exact complexResetMass η (fun j k => x (j,k)) hη

abbrev Pair (D : Type*) := D × D

/-- Unnormalized outer/buffer contraction vector.  The buffer receives
the reversed pair of outer virtual endpoints. -/
noncomputable def outerBufferVector : Pair D × Pair D → ℂ := by
  classical
  exact fun oz => if oz.2 = (oz.1.2,oz.1.1) then 1 else 0

/-- The coefficients obtained by extracting the virtual indices from a
product of left and right MPS windows with fixed old endpoints. -/
noncomputable def windowVirtual (A C : Matrix D D ℂ) (a b u v : D) :
    Pair D × Pair D → ℂ := by
  classical
  exact fun x => if x.1 = (a,b) then A x.2.1 v * C u x.2.2 else 0

/-- Physical coefficient after insertion of the raw buffer reset. -/
def sewnPhysical (L R B : Matrix D D ℂ)
    (x : (Pair D × Pair D) × Pair D → ℂ) : ℂ :=
  ∑ o : Pair D, ∑ k : Pair D, ∑ z : Pair D,
    L o.1 k.1 * R k.2 o.2 * B z.1 z.2 * x ((o,z),k)

def sewnAmplitude (L R B : Matrix D D ℂ) (x : Pair D × Pair D → ℂ)
    (j : Pair D) : ℂ :=
  ∑ a : D, ∑ b : D, ∑ k : D, ∑ l : D,
    L a k * R l b * B b a * x (j,(k,l))

/-- Exact contraction of the concrete reset matrix with the three
physical blocks. No approximate tensor-network identity is used. -/
theorem physicalResetIdentity (L R B : Matrix D D ℂ)
    (x : Pair D × Pair D → ℂ) (j : Pair D) :
    sewnPhysical L R B (Matrix.mulVec (resetMatrix outerBufferVector j) x) =
      sewnAmplitude L R B x j := by
  classical
  unfold sewnPhysical sewnAmplitude
  simp only [resetMatrixApply, outerBufferVector, ite_mul, mul_ite, one_mul, zero_mul,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fintype.sum_prod_type]

/-- After resetting the outer indices, the product of the two
boundary windows becomes the single MPS window C R B L A in cyclic
order, multiplied by the coefficient selecting the original endpoints. -/
theorem sewnWindowIdentity [DecidableEq D] (L R B A C : Matrix D D ℂ)
    (a b u v : D) (j : Pair D) :
    sewnAmplitude L R B (windowVirtual A C a b u v) j =
      if j = (a,b) then (((C * R) * B) * (L * A)) u v else 0 := by
  classical
  by_cases hj : j = (a,b)
  · simp only [sewnAmplitude, windowVirtual, hj, ite_true, Matrix.mul_apply,
      Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro k _
    ring
  · simp [sewnAmplitude, windowVirtual, hj]

end PhysicalReset

section BoundaryBound

variable {X Y K : Type*} [Fintype X] [Fintype Y] [Fintype K]

noncomputable def squaredMass {I : Type*} [Fintype I] (v : I → ℂ) : ℝ :=
  ∑ i : I, ‖v i‖ ^ 2

/-- Boundary-square estimate on actual complex vector spaces. The
hypotheses are the Kraus mass bound, an operator norm bound for the
boundary Hamiltonian, and exact annihilation of the good subspace.
This theorem does not assume a normalized input vector. -/
theorem boundarySquareBound
    (Kraus : K → ((X → ℂ) →ₗ[ℂ] (Y → ℂ)))
    (H : (Y → ℂ) →ₗ[ℂ] (Y → ℂ))
    (Pgood : (X → ℂ) →ₗ[ℂ] (X → ℂ)) (b M : ℝ)
    (hH : ∀ v, squaredMass (H v) ≤ M^2 * squaredMass v)
    (hK : ∀ v, (∑ j : K, squaredMass (Kraus j v)) ≤ b * squaredMass v)
    (hzero : ∀ j v, H (Kraus j (Pgood v)) = 0) (v : X → ℂ) :
    (∑ j : K, squaredMass (H (Kraus j v))) ≤
      M^2 * b * squaredMass (v - Pgood v) := by
  have heq (j : K) : H (Kraus j v) = H (Kraus j (v - Pgood v)) := by
    simp [map_sub, hzero]
  calc
    (∑ j : K, squaredMass (H (Kraus j v))) =
        ∑ j : K, squaredMass (H (Kraus j (v - Pgood v))) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [heq j]
    _ ≤ ∑ j : K, M^2 * squaredMass (Kraus j (v - Pgood v)) :=
      Finset.sum_le_sum (fun j _ => hH (Kraus j (v - Pgood v)))
    _ = M^2 * (∑ j : K, squaredMass (Kraus j (v - Pgood v))) := by
      rw [Finset.mul_sum]
    _ ≤ M^2 * (b * squaredMass (v - Pgood v)) :=
      mul_le_mul_of_nonneg_left (hK _) (sq_nonneg M)
    _ = _ := by ring

end BoundaryBound

end LTI.MPS

#print axioms LTI.MPS.sewingContraction
#print axioms LTI.MPS.contextAnnihilation
#print axioms LTI.MPS.complexResetMass

#print axioms LTI.MPS.periodicTraceCoefficient
#print axioms LTI.MPS.fixedLocalExcitation
#print axioms LTI.MPS.bufferedLocalExcitation

#print axioms LTI.MPS.resetMatrixApply
#print axioms LTI.MPS.rectangularResetMass
#print axioms LTI.MPS.physicalResetIdentity
#print axioms LTI.MPS.sewnWindowIdentity
#print axioms LTI.MPS.boundarySquareBound
