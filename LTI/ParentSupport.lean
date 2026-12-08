import LTI.ParentIntersection
import LTI.FiniteParentGap

/-! Overlapping supports for arbitrary entangled physical vectors,
and the kernel of a finite positive parent Hamiltonian. -/
open scoped BigOperators ComplexOrder MatrixOrder
namespace LTI.ParentSupport
open LTI.Transfer (Tensor Pair block)
open LTI.ParentIntersection (expandMiddle leftFlatten rightFlatten)
variable {D P B Q X J : Type*} [Fintype D] [DecidableEq D]
  [Fintype P] [Fintype B] [Fintype Q] [Fintype X] [Fintype J]
set_option maxHeartbeats 1000000

def LeftSupport (A : Tensor P D) (T : Tensor B D) (f : P × B × Q → ℂ) : Prop :=
  ∃ c : Q → Pair D → ℂ, ∀ p s q,
    f (p,s,q) = ∑ ab : Pair D, (A p * T s) ab.1 ab.2 * c q ab

def RightSupport (T : Tensor B D) (C : Tensor Q D) (f : P × B × Q → ℂ) : Prop :=
  ∃ c : P → Pair D → ℂ, ∀ p s q,
    f (p,s,q) = ∑ ab : Pair D, (T s * C q) ab.1 ab.2 * c p ab

def TripleSupport (A : Tensor P D) (T : Tensor B D) (C : Tensor Q D)
    (f : P × B × Q → ℂ) : Prop :=
  ∃ c : Pair D → ℂ, ∀ p s q,
    f (p,s,q) = ∑ ab : Pair D, ((A p * T s) * C q) ab.1 ab.2 * c ab

theorem leftFactorExpansion (A : Tensor P D) (T : Tensor B D)
    (U : Matrix D (Q × D) ℂ) (p : P) (s : B) (q : Q) :
    expandMiddle T (leftFlatten A * U) (p,s,q) =
      ∑ ab : Pair D, (A p*T s) ab.1 ab.2 * U ab.1 (q,ab.2) := by
  classical
  calc
    _ = ∑ u : D, ∑ v : D, ∑ a : D,
          T s u v * (A p a u * U a (q,v)) := by
      simp only [expandMiddle, leftFlatten, Matrix.mul_apply, Matrix.of_apply,
        Fintype.sum_prod_type, Finset.mul_sum]
    _ = ∑ v : D, ∑ u : D, ∑ a : D,
          T s u v * (A p a u * U a (q,v)) := Finset.sum_comm
    _ = ∑ v : D, ∑ a : D, ∑ u : D,
          T s u v * (A p a u * U a (q,v)) := by
      apply Finset.sum_congr rfl
      intro v _
      exact Finset.sum_comm
    _ = ∑ a : D, ∑ v : D, ∑ u : D,
          T s u v * (A p a u * U a (q,v)) := Finset.sum_comm
    _ = _ := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro u _
      ring

theorem rightFactorExpansion (T : Tensor B D) (C : Tensor Q D)
    (V : Matrix (P × D) D ℂ) (p : P) (s : B) (q : Q) :
    expandMiddle T (V * rightFlatten C) (p,s,q) =
      ∑ ab : Pair D, (T s*C q) ab.1 ab.2 * V (p,ab.1) ab.2 := by
  classical
  calc
    _ = ∑ u : D, ∑ v : D, ∑ b : D,
          T s u v * (V (p,u) b * C q v b) := by
      simp only [expandMiddle, rightFlatten, Matrix.mul_apply, Matrix.of_apply,
        Fintype.sum_prod_type, Finset.mul_sum]
    _ = ∑ u : D, ∑ b : D, ∑ v : D,
          T s u v * (V (p,u) b * C q v b) := by
      apply Finset.sum_congr rfl
      intro u _
      exact Finset.sum_comm
    _ = _ := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro v _
      ring

theorem physicalWindowIntersection (A : Tensor P D) (T : Tensor B D) (C : Tensor Q D)
    (hT : Function.Injective (block T).mulVecLin)
    (hL : Function.Injective (leftFlatten A).mulVecLin)
    (f : P × B × Q → ℂ) :
    LeftSupport A T f ∧ RightSupport T C f ↔ TripleSupport A T C f := by
  classical
  constructor
  · rintro ⟨⟨c,hc⟩,⟨e,he⟩⟩
    let U : Matrix D (Q × D) ℂ := Matrix.of fun a qv => c qv.1 (a,qv.2)
    let V : Matrix (P × D) D ℂ := Matrix.of fun pu b => e pu.1 (pu.2,b)
    have h1 : expandMiddle T (leftFlatten A * U) = f := by
      funext x
      rcases x with ⟨p,s,q⟩
      rw [leftFactorExpansion, hc p s q] <;> rfl
    have h2 : expandMiddle T (V * rightFlatten C) = f := by
      funext x
      rcases x with ⟨p,s,q⟩
      rw [rightFactorExpansion, he p s q] <;> rfl
    obtain ⟨Z,hZ⟩ := LTI.ParentIntersection.overlappingWindowIntersection A T C hT hL U V
      (h1.trans h2.symm)
    refine ⟨fun ab => Z ab.1 ab.2, ?_⟩
    intro p s q
    rw [← h1]
    exact hZ p s q
  · rintro ⟨c,hc⟩
    let Z : Matrix D D ℂ := Matrix.of fun a b => c (a,b)
    let U := Z * rightFlatten C
    let V := leftFlatten A * Z
    have h1 (p : P) (s : B) (q : Q) :
        f (p,s,q) = expandMiddle T (leftFlatten A * Z * rightFlatten C) (p,s,q) := by
      rw [LTI.ParentIntersection.tripleWindow, hc p s q] <;> rfl
    constructor
    · refine ⟨fun q ab => U ab.1 (q,ab.2), ?_⟩
      intro p s q
      rw [h1 p s q, Matrix.mul_assoc, leftFactorExpansion] <;> rfl
    · refine ⟨fun p ab => V (p,ab.1) ab.2, ?_⟩
      intro p s q
      rw [h1 p s q, rightFactorExpansion] <;> rfl

theorem positiveSumKernel [DecidableEq X] (H : J → Matrix X X ℂ)
    (hp : ∀ j, (H j).PosSemidef) (v : X → ℂ) :
    Matrix.mulVec (∑ j : J, H j) v = 0 ↔ ∀ j, Matrix.mulVec (H j) v = 0 := by
  classical
  constructor
  · intro hzero j
    have hz : ∑ i : J, (dotProduct (star v) (Matrix.mulVec (H i) v)).re = 0 := by
      have h := congrArg (fun x : X → ℂ => (dotProduct (star v) x).re) hzero
      change (dotProduct (star v) (Matrix.mulVec (∑ i : J, H i) v)).re =
        (dotProduct (star v) (0 : X → ℂ)).re at h
      rw [LTI.Intertwine.sumMulVec, LTI.Intertwine.dotSum, dotProduct_zero, Complex.zero_re] at h
      change Complex.reLm (∑ i : J, dotProduct (star v) (Matrix.mulVec (H i) v)) = 0 at h
      rw [map_sum] at h
      exact h
    have hn (i : J) : 0 ≤ (dotProduct (star v) (Matrix.mulVec (H i) v)).re :=
      (Complex.nonneg_iff.mp ((hp i).dotProduct_mulVec_nonneg v)).1
    have hjle : (dotProduct (star v) (Matrix.mulVec (H j) v)).re ≤ 0 := by
      rw [← hz]
      exact Finset.single_le_sum (f := fun i : J =>
        (dotProduct (star v) (Matrix.mulVec (H i) v)).re) (fun i _ => hn i) (Finset.mem_univ j)
    have hj : dotProduct (star v) (Matrix.mulVec (H j) v) = 0 := by
      apply Complex.ext
      · exact le_antisymm hjle (hn j)
      · simpa using (Complex.nonneg_iff.mp ((hp j).dotProduct_mulVec_nonneg v)).2.symm
    exact (Matrix.PosSemidef.dotProduct_mulVec_zero_iff (hp j)).mp hj
  · intro hz
    rw [LTI.Intertwine.sumMulVec]
    simp [hz]

theorem parentKernelFiniteGap [DecidableEq X]
    (H : J → Matrix X X ℂ) (P : Matrix X X ℂ)
    (hp : ∀ j, (H j).PosSemidef) (hP : P.IsHermitian) (hPP : P*P=P)
    (hHP : ∀ j, H j*P=0) (hPH : ∀ j, P*H j=0)
    (hinter : ∀ v : X → ℂ, (∀ j, Matrix.mulVec (H j) v=0) → Matrix.mulVec P v=v) :
    ∃ g : ℝ, 0 < g ∧ (g : ℂ) • (1-P) ≤ ∑ j : J, H j := by
  let A : Matrix X X ℂ := ∑ j : J, H j
  have hA : A.PosSemidef := Matrix.posSemidef_sum _ (fun j _ => hp j)
  have hAP : A*P=0 := by
    change (∑ j : J, H j)*P=0
    rw [Matrix.sum_mul]
    simp [hHP]
  have hPA : P*A=0 := by
    change P*(∑ j : J, H j)=0
    rw [Matrix.mul_sum]
    simp [hPH]
  exact LTI.FiniteParentGap.finiteParentGap A P hA hP hPP hAP hPA
    (fun v hz => hinter v ((positiveSumKernel H hp v).mp hz))
end LTI.ParentSupport

#print axioms LTI.ParentSupport.leftFactorExpansion
#print axioms LTI.ParentSupport.rightFactorExpansion
#print axioms LTI.ParentSupport.physicalWindowIntersection
#print axioms LTI.ParentSupport.positiveSumKernel
#print axioms LTI.ParentSupport.parentKernelFiniteGap
