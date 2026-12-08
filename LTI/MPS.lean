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
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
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

section PhysicalMass

open Matrix
set_option maxHeartbeats 1000000

variable {X Y U W Z Bf : Type*}
  [Fintype X] [Fintype Y] [Fintype U] [Fintype W] [Fintype Z] [Fintype Bf]

/-- Product block map in physical and virtual product coordinates. -/
def tensorBlock (A : Matrix X U ℂ) (B : Matrix Y W ℂ) :
    Matrix (X × Y) (U × W) ℂ :=
  Matrix.of fun xy uw => A xy.1 uw.1 * B xy.2 uw.2

/-- Acting with the tensor product is equivalent to applying its two
factors successively on slices, including for entangled input vectors. -/
theorem tensorBlockApply (A : Matrix X U ℂ) (B : Matrix Y W ℂ)
    (v : U × W → ℂ) (xy : X × Y) :
    Matrix.mulVec (tensorBlock A B) v xy =
      Matrix.mulVec A (fun u => Matrix.mulVec B (fun w => v (u,w)) xy.2) xy.1 := by
  simp only [tensorBlock, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro w _
  ring

/-- Sum over the physical slices of a product block. -/
theorem tensorBlockMass (A : Matrix X U ℂ) (B : Matrix Y W ℂ)
    (v : U × W → ℂ) :
    squaredMass (Matrix.mulVec (tensorBlock A B) v) =
      ∑ y : Y, squaredMass (Matrix.mulVec A (fun u =>
        Matrix.mulVec B (fun w => v (u,w)) y)) := by
  simp only [squaredMass, tensorBlockApply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

/-- Product of lower Gram bounds, without a separability assumption
on the vector. -/
theorem tensorBlockLower (A : Matrix X U ℂ) (B : Matrix Y W ℂ)
    (lA lB : ℝ) (hlA : 0 ≤ lA)
    (hA : ∀ v, lA * squaredMass v ≤ squaredMass (Matrix.mulVec A v))
    (hB : ∀ v, lB * squaredMass v ≤ squaredMass (Matrix.mulVec B v))
    (v : U × W → ℂ) :
    (lA*lB) * squaredMass v ≤ squaredMass (Matrix.mulVec (tensorBlock A B) v) := by
  have hslice :
      lB * squaredMass v ≤
        ∑ y : Y, squaredMass (fun u : U => Matrix.mulVec B (fun w => v (u,w)) y) := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset U))
      (fun u _ => hB (fun w => v (u,w)))
    rw [← Finset.mul_sum] at h
    simp only [squaredMass, Fintype.sum_prod_type] at h ⊢
    rw [Finset.sum_comm (s := (Finset.univ : Finset Y))]
    exact h
  calc
    (lA*lB) * squaredMass v =
        lA * (lB * squaredMass v) := by ring
    _ ≤ lA * (∑ y : Y, squaredMass (fun u : U =>
        Matrix.mulVec B (fun w => v (u,w)) y)) := mul_le_mul_of_nonneg_left hslice hlA
    _ ≤ ∑ y : Y, squaredMass (Matrix.mulVec A (fun u =>
        Matrix.mulVec B (fun w => v (u,w)) y)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun y _ => hA _)
    _ = squaredMass (Matrix.mulVec (tensorBlock A B) v) := (tensorBlockMass A B v).symm

/-- Product of upper Gram bounds, on arbitrary vectors. -/
theorem tensorBlockUpper (A : Matrix X U ℂ) (B : Matrix Y W ℂ)
    (uA uB : ℝ) (huA : 0 ≤ uA)
    (hA : ∀ v, squaredMass (Matrix.mulVec A v) ≤ uA * squaredMass v)
    (hB : ∀ v, squaredMass (Matrix.mulVec B v) ≤ uB * squaredMass v)
    (v : U × W → ℂ) :
    squaredMass (Matrix.mulVec (tensorBlock A B) v) ≤ (uA*uB) * squaredMass v := by
  have hslice :
      (∑ y : Y, squaredMass (fun u : U => Matrix.mulVec B (fun w => v (u,w)) y)) ≤
        uB * squaredMass v := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset U))
      (fun u _ => hB (fun w => v (u,w)))
    rw [← Finset.mul_sum] at h
    simp only [squaredMass, Fintype.sum_prod_type] at h ⊢
    rw [Finset.sum_comm (s := (Finset.univ : Finset Y))]
    exact h
  calc
    squaredMass (Matrix.mulVec (tensorBlock A B) v) =
      ∑ y : Y, squaredMass (Matrix.mulVec A (fun u =>
        Matrix.mulVec B (fun w => v (u,w)) y)) := tensorBlockMass A B v
    _ ≤ ∑ y : Y, uA * squaredMass (fun u : U =>
        Matrix.mulVec B (fun w => v (u,w)) y) :=
      Finset.sum_le_sum (fun y _ => hA _)
    _ = uA * (∑ y : Y, squaredMass (fun u : U =>
        Matrix.mulVec B (fun w => v (u,w)) y)) := by rw [Finset.mul_sum]
    _ ≤ uA * (uB * squaredMass v) := mul_le_mul_of_nonneg_left hslice huA
    _ = (uA*uB) * squaredMass v := by ring

/-- Orthogonal finite complex vectors have additive squared mass. -/
theorem squaredMassOrthogonal (v w : X → ℂ)
    (h : (∑ i : X, star (v i) * w i) = 0) :
    squaredMass (v+w) = squaredMass v + squaredMass w := by
  have he (i : X) :
      ‖v i + w i‖ ^ 2 = ‖v i‖ ^ 2 + ‖w i‖ ^ 2 +
        2 * (star (v i) * w i).re := by
    simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re,
      Complex.add_re, Complex.add_im] <;> ring
  have hr : (∑ i : X, (star (v i) * w i).re) = 0 := by
    change (∑ i : X, Complex.reLm (star (v i) * w i)) = Complex.reLm 0
    rw [← map_sum, h]
  simp only [squaredMass, Pi.add_apply, he, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hr]
  ring

/-- Squared mass splits exactly at a Hermitian idempotent; the
complement branch cannot be discarded when rho is unnormalized. -/
theorem projectionMassSplit [DecidableEq X] (P : Matrix X X ℂ)
    (hp : P.IsHermitian) (hid : P*P=P) (v : X → ℂ) :
    squaredMass (Matrix.mulVec P v) +
      squaredMass (Matrix.mulVec (1-P) v) = squaredMass v := by
  let u := Matrix.mulVec P v
  let w := Matrix.mulVec (1-P) v
  have hz : Matrix.mulVec P w = 0 := by
    have hprod : P*(1-P)=0 := by rw [Matrix.mul_sub, Matrix.mul_one, hid, sub_self]
    dsimp [w]
    rw [Matrix.mulVec_mulVec, hprod]
    simp
  have horth : (∑ i : X, star (u i) * w i) = 0 := by
    change dotProduct (star (Matrix.mulVec P v)) w = 0
    rw [Matrix.star_mulVec, hp.eq, ← Matrix.dotProduct_mulVec, hz]
    simp
  have hsum : u+w=v := by
    dsimp [u,w]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  calc
    squaredMass u + squaredMass w = squaredMass (u+w) :=
      (squaredMassOrthogonal u w horth).symm
    _ = squaredMass v := by rw [hsum]

/-- Appending a fixed buffer vector and permuting the physical sites. -/
def appendVector (e : X × Bf ≃ Y) (b : Bf → ℂ) (v : X → ℂ) : Y → ℂ :=
  fun y => v (e.symm y).1 * b (e.symm y).2

theorem appendVectorMass (e : X × Bf ≃ Y) (b : Bf → ℂ) (v : X → ℂ) :
    squaredMass (appendVector e b v) = squaredMass v * squaredMass b := by
  unfold squaredMass appendVector
  rw [← e.sum_comp (fun y => ‖v (e.symm y).1 * b (e.symm y).2‖ ^ 2)]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, norm_mul, mul_pow,
    ← Finset.mul_sum, ← Finset.sum_mul]

/-- Vector action of the non-complement Kraus outcomes. -/
noncomputable def physicalKrausVector (Wout : Matrix Y (V × J) ℂ)
    (G : Matrix (O × J) X ℂ) (P : Matrix X X ℂ)
    (η : V → ℂ) (j : O) (v : X → ℂ) : Y → ℂ :=
  Matrix.mulVec Wout (Matrix.mulVec (resetMatrix η j) (Matrix.mulVec G (Matrix.mulVec P v)))

/-- The actual vector action is multiplication by the corresponding
rectangular Kraus matrix. -/
theorem physicalKrausMatrix (Wout : Matrix Y (V × J) ℂ)
    (G : Matrix (O × J) X ℂ) (P : Matrix X X ℂ)
    (η : V → ℂ) (j : O) (v : X → ℂ) :
    physicalKrausVector Wout G P η j v =
      Matrix.mulVec
        (Wout * (resetMatrix η j * (G * P : Matrix (O × J) X ℂ) :
          Matrix (V × J) X ℂ) : Matrix Y X ℂ) v := by
  unfold physicalKrausVector
  simp only [Matrix.mulVec_mulVec] <;> rfl

/-- Uniform physical Kraus mass bounds, derived from the two block
Gram bounds, a left inverse on the projected support, and the explicit
reset. The append branch acts on the orthogonal complement. This is a
finite-dimensional theorem, valid without trace normalization.

The input/output maps still have to be instantiated with the
permuted, whitened MPS tensor products; their Gram bounds follow from
the transfer limit and tensorBlockLower/Upper. -/
theorem physicalKrausMassBounds [DecidableEq X]
    (Win : Matrix X (O × J) ℂ) (Wout : Matrix Y (V × J) ℂ)
    (G : Matrix (O × J) X ℂ) (P : Matrix X X ℂ)
    (hp : P.IsHermitian) (hid : P*P=P)
    (hG : Win*G*P=P)
    (η : V → ℂ) (hη : squaredMass η=1)
    (e : X × Bf ≃ Y) (buf : Bf → ℂ)
    (li ui lo uo : ℝ) (hli : 0<li) (hui : 0<ui)
    (hlo : 0≤lo) (huo : 0≤uo)
    (hin : ∀ v, li*squaredMass v ≤ squaredMass (Matrix.mulVec Win v) ∧
      squaredMass (Matrix.mulVec Win v) ≤ ui*squaredMass v)
    (hout : ∀ v, lo*squaredMass v ≤ squaredMass (Matrix.mulVec Wout v) ∧
      squaredMass (Matrix.mulVec Wout v) ≤ uo*squaredMass v)
    (hbuf : lo/ui ≤ squaredMass buf ∧ squaredMass buf ≤ uo/li)
    (v : X → ℂ) :
    let mass := (∑ j : O, squaredMass (physicalKrausVector Wout G P η j v)) +
      squaredMass (appendVector e buf (Matrix.mulVec (1-P) v))
    lo/ui*squaredMass v ≤ mass ∧ mass ≤ uo/li*squaredMass v := by
  dsimp only
  let x := Matrix.mulVec G (Matrix.mulVec P v)
  have hback : Matrix.mulVec Win x = Matrix.mulVec P v := by
    dsimp [x]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hG]
  have h1 := (hin x).1
  have h2 := (hin x).2
  rw [hback] at h1 h2
  have hreset :
      (∑ j : O, squaredMass (Matrix.mulVec (resetMatrix η j) x)) = squaredMass x :=
    rectangularResetMass η x hη
  have hlow :
      lo*squaredMass x ≤ ∑ j : O, squaredMass (physicalKrausVector Wout G P η j v) := by
    rw [← hreset, Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => (hout _).1)
  have hhigh :
      (∑ j : O, squaredMass (physicalKrausVector Wout G P η j v)) ≤ uo*squaredMass x := by
    rw [← hreset, Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => (hout _).2)
  have hpl : lo/ui*squaredMass (Matrix.mulVec P v) ≤ lo*squaredMass x := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hui).mpr
    have h := mul_le_mul_of_nonneg_left h2 hlo
    nlinarith only [h]
  have hpu : uo*squaredMass x ≤ uo/li*squaredMass (Matrix.mulVec P v) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hli).mpr
    have h := mul_le_mul_of_nonneg_left h1 huo
    nlinarith only [h]
  have hmass : 0 ≤ squaredMass (Matrix.mulVec (1-P) v) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs1 := mul_le_mul_of_nonneg_right hbuf.1 hmass
  have hs2 := mul_le_mul_of_nonneg_right hbuf.2 hmass
  rw [appendVectorMass]
  have hsplit := projectionMassSplit P hp hid v
  constructor
  · calc
      lo/ui*squaredMass v =
        lo/ui*squaredMass (Matrix.mulVec P v) +
          lo/ui*squaredMass (Matrix.mulVec (1-P) v) := by rw [← hsplit, mul_add]
      _ ≤ _ := by
        exact add_le_add (hpl.trans hlow) (by simpa [mul_comm] using hs1)
  · calc
      _ ≤ uo/li*squaredMass (Matrix.mulVec P v) +
          uo/li*squaredMass (Matrix.mulVec (1-P) v) := by
        exact add_le_add (hhigh.trans hpu) (by simpa [mul_comm] using hs2)
      _ = uo/li*squaredMass v := by rw [← mul_add, hsplit]

end PhysicalMass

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

#print axioms LTI.MPS.tensorBlockApply
#print axioms LTI.MPS.tensorBlockMass
#print axioms LTI.MPS.tensorBlockLower
#print axioms LTI.MPS.tensorBlockUpper
#print axioms LTI.MPS.squaredMassOrthogonal
#print axioms LTI.MPS.projectionMassSplit
#print axioms LTI.MPS.appendVectorMass
#print axioms LTI.MPS.physicalKrausMatrix
#print axioms LTI.MPS.physicalKrausMassBounds
