import LTI.PhysicalSewing

/-! Each actual Kraus branch is represented by a single local excitation
chosen before the buffer length varies. This includes the complement. -/
open scoped BigOperators
namespace LTI.BufferedExcitation
open LTI.PhysicalSewing (Mat Pair End Out inputBlock outputBlock kraus)
variable {D P I Q : Type*} [Fintype D] [Fintype P] [Fintype I] [Fintype Q]
set_option maxHeartbeats 1000000

def outputCoefficient (W : Mat P (Pair D)) (x : Out D → ℂ)
    (lr : P × P) (z : Pair D) : ℂ :=
  ∑ o : Pair D, ∑ k : Pair D,
    (W lr.1 (o.1,k.1) * W lr.2 (k.2,o.2)) * x ((o,z),k)

theorem outputFactor (W : Mat P (Pair D)) (B : Mat Q (Pair D))
    (x : Out D → ℂ) (lr : P × P) (s : Q) :
    Matrix.mulVec (outputBlock W B) x (lr,s) =
      ∑ z : Pair D, outputCoefficient W x lr z * B s z := by
  calc
    _ = ∑ o : Pair D, ∑ z : Pair D, ∑ k : Pair D,
        (W lr.1 (o.1,k.1) * W lr.2 (k.2,o.2)) * B s z * x ((o,z),k) := by
      simp only [outputBlock, LTI.PhysicalSewing.reorderColumns,
        LTI.PhysicalSewing.outputOrder, LTI.MPS.tensorBlock,
        Matrix.of_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type] <;> rfl
    _ = ∑ z : Pair D, ∑ o : Pair D, ∑ k : Pair D,
        (W lr.1 (o.1,k.1) * W lr.2 (k.2,o.2)) * B s z * x ((o,z),k) :=
      Finset.sum_comm
    _ = _ := by
      unfold outputCoefficient
      apply Finset.sum_congr rfl
      intro z _
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro o _
      apply Finset.sum_congr rfl
      intro k _
      ring

noncomputable def krausCoefficient [DecidableEq P]
    (W : Mat P (Pair D)) (G : Mat (End D) (P × P))
    (p : Mat (P × P) (P × P)) (eta : End D → ℂ) (beta : Pair D → ℂ)
    (v : P × P → ℂ) (j : Pair D ⊕ Unit) (lr : P × P) (z : Pair D) : ℂ :=
  match j with
  | Sum.inl o => outputCoefficient W
      (Matrix.mulVec (LTI.MPS.resetMatrix eta o) (Matrix.mulVec G (Matrix.mulVec p v))) lr z
  | Sum.inr _ => Matrix.mulVec (1-p) v lr * beta z

theorem krausFactor [DecidableEq P]
    (W : Mat P (Pair D)) (B : Mat Q (Pair D))
    (G : Mat (End D) (P × P)) (p : Mat (P × P) (P × P))
    (eta : End D → ℂ) (beta : Pair D → ℂ) (v : P × P → ℂ)
    (j : Pair D ⊕ Unit) (lr : P × P) (s : Q) :
    Matrix.mulVec (kraus (outputBlock W B) G p eta (Matrix.mulVec B beta) j) v (lr,s) =
      ∑ z : Pair D, krausCoefficient W G p eta beta v j lr z * B s z := by
  classical
  cases j with
  | inl o =>
    change Matrix.mulVec (outputBlock W B * (LTI.MPS.resetMatrix eta o *
      (G*p : Mat (End D) (P × P)) : Mat (Out D) (P × P)) :
      Mat ((P × P) × Q) (P × P)) v (lr,s) = _
    rw [← LTI.MPS.physicalKrausMatrix]
    unfold LTI.MPS.physicalKrausVector
    exact outputFactor W B _ lr s
  | inr k =>
    cases k
    change Matrix.mulVec (LTI.PhysicalSewing.appendMatrix (X := P × P) (Matrix.mulVec B beta) * (1-p) :
      Mat ((P × P) × Q) (P × P)) v (lr,s) = _
    rw [← Matrix.mulVec_mulVec, LTI.PhysicalSewing.appendAction]
    change Matrix.mulVec (1-p) v lr * (∑ z : Pair D, B s z * beta z) =
      ∑ z : Pair D, (Matrix.mulVec (1-p) v lr * beta z) * B s z
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring

noncomputable def fixedCoefficients [DecidableEq P]
    (W : Mat P (Pair D)) (G : Mat (End D) (P × P))
    (p : Mat (P × P) (P × P)) (eta : End D → ℂ) (beta : Pair D → ℂ)
    (T : Mat (Pair D) (Pair D)) (v : (P × P) × I → ℂ)
    (j : Pair D ⊕ Unit) : Mat ((P × P) × I) (Pair D) :=
  Matrix.of fun y ab => ∑ z : Pair D,
    krausCoefficient W G p eta beta (fun lr => v (lr,y.2)) j y.1 z * T (ab.2,ab.1) z

theorem fixedCoefficientsFactor [DecidableEq P] [DecidableEq I]
    (W : Mat P (Pair D)) (B : LTI.MPS.Tensor Q D)
    (G : Mat (End D) (P × P)) (p : Mat (P × P) (P × P))
    (eta : End D → ℂ) (beta : Pair D → ℂ)
    (T : Mat (Pair D) (Pair D)) (v : (P × P) × I → ℂ)
    (j : Pair D ⊕ Unit) (lr : P × P) (s : Q) (i : I) :
    let B' := LTI.MPS.blockMatrix B * T
    Matrix.mulVec (LTI.Intertwine.exterior
      (kraus (outputBlock W B') G p eta (Matrix.mulVec B' beta) j)) v ((lr,s),i) =
      Matrix.mulVec (fixedCoefficients W G p eta beta T v j) (LTI.MPS.bufferColumn B s) (lr,i) := by
  dsimp only
  rw [LTI.PhysicalSewing.exteriorAction, krausFactor]
  calc
    _ = ∑ z : Pair D, ∑ a : Pair D,
        krausCoefficient W G p eta beta (fun lr' => v (lr',i)) j lr z *
          ((LTI.MPS.blockMatrix B) s a * T a z) := by
      simp only [Matrix.mul_apply, Finset.mul_sum]
    _ = ∑ a : Pair D, ∑ z : Pair D,
        krausCoefficient W G p eta beta (fun lr' => v (lr',i)) j lr z *
          ((LTI.MPS.blockMatrix B) s a * T a z) := Finset.sum_comm
    _ = ∑ a : Pair D, (∑ z : Pair D,
        krausCoefficient W G p eta beta (fun lr' => v (lr',i)) j lr z * T a z) *
        (LTI.MPS.blockMatrix B) s a := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = _ := by
      let e : Pair D ≃ Pair D := Equiv.prodComm D D
      have he := e.sum_comp (fun a : Pair D =>
        (∑ z : Pair D, krausCoefficient W G p eta beta (fun lr' => v (lr',i)) j lr z * T a z) *
          (LTI.MPS.blockMatrix B) s a)
      change (∑ ab : Pair D, (∑ z : Pair D,
        krausCoefficient W G p eta beta (fun lr' => v (lr',i)) j lr z * T (ab.2,ab.1) z) *
          B s ab.2 ab.1) = _ at he
      exact he.symm

theorem fixedBranchExcitation [DecidableEq P] [DecidableEq I]
    (U : LTI.MPS.Tensor ((P × P) × I) D)
    (hU : Function.Injective (LTI.MPS.blockMatrix U).mulVecLin)
    (W : Mat P (Pair D)) (G : Mat (End D) (P × P))
    (p : Mat (P × P) (P × P)) (eta : End D → ℂ) (beta : Pair D → ℂ)
    (T : Mat (Pair D) (Pair D)) (v : (P × P) × I → ℂ)
    (j : Pair D ⊕ Unit) :
    ∃ A : (((P × P) × I) → ℂ) →ₗ[ℂ] (((P × P) × I) → ℂ),
      ∀ (Q' : Type) [Fintype Q'] (B : LTI.MPS.Tensor Q' D)
        (s : Q') (lr : P × P) (i : I),
        let B' := LTI.MPS.blockMatrix B * T
        Matrix.mulVec (LTI.Intertwine.exterior
          (kraus (outputBlock W B') G p eta (Matrix.mulVec B' beta) j)) v ((lr,s),i) =
          A (fun y => Matrix.trace (U y * B s)) (lr,i) := by
  obtain ⟨A,hA⟩ := LTI.MPS.fixedLocalExcitation U (fixedCoefficients W G p eta beta T v j) hU
  refine ⟨A, ?_⟩
  intro Q' _ B s lr i
  dsimp only
  rw [fixedCoefficientsFactor]
  have hv : (fun y => Matrix.trace (U y * B s)) =
      (LTI.MPS.blockMatrix U).mulVecLin (LTI.MPS.bufferColumn B s) := by
    funext y
    exact (LTI.MPS.periodicTraceCoefficient U B y s).symm
  rw [hv, hA] <;> rfl

theorem bufferSlice {X : Type*} [Fintype X]
    (F : Mat X (Pair D)) (B : LTI.MPS.Tensor Q D) (y : X) :
    (fun s : Q => Matrix.mulVec F (LTI.MPS.bufferColumn B s) y) =
      Matrix.mulVec (LTI.MPS.blockMatrix B) (fun ab : Pair D => F y (ab.2,ab.1)) := by
  funext s
  let e : Pair D ≃ Pair D := Equiv.prodComm D D
  have h := e.sum_comp (fun ab : Pair D => B s ab.1 ab.2 * F y (ab.2,ab.1))
  change (∑ ab : Pair D, B s ab.2 ab.1 * F y ab) =
    ∑ ab : Pair D, B s ab.1 ab.2 * F y (ab.2,ab.1) at h
  change (∑ ab : Pair D, F y ab * B s ab.2 ab.1) = _
  calc
    _ = ∑ ab : Pair D, B s ab.2 ab.1 * F y ab := by
      apply Finset.sum_congr rfl
      intro ab _
      exact mul_comm _ _
    _ = _ := h

theorem actualBufferAnnihilation [DecidableEq P] [DecidableEq I]
    (W : Mat P (Pair D)) (B : LTI.MPS.Tensor Q D) (H : Mat Q Q)
    (hB : H * LTI.MPS.blockMatrix B = 0)
    (G : Mat (End D) (P × P)) (p : Mat (P × P) (P × P))
    (eta : End D → ℂ) (beta : Pair D → ℂ)
    (T : Mat (Pair D) (Pair D)) (v : (P × P) × I → ℂ)
    (j : Pair D ⊕ Unit) (lr : P × P) (i : I) :
    let B' := LTI.MPS.blockMatrix B * T
    Matrix.mulVec H (fun s : Q => Matrix.mulVec (LTI.Intertwine.exterior
      (kraus (outputBlock W B') G p eta (Matrix.mulVec B' beta) j)) v ((lr,s),i)) = 0 := by
  dsimp only
  have hs : (fun s : Q => Matrix.mulVec (LTI.Intertwine.exterior
      (kraus (outputBlock W (LTI.MPS.blockMatrix B * T)) G p eta
        (Matrix.mulVec (LTI.MPS.blockMatrix B * T) beta) j)) v ((lr,s),i)) =
      fun s => Matrix.mulVec (fixedCoefficients W G p eta beta T v j)
        (LTI.MPS.bufferColumn B s) (lr,i) := by
    funext s
    exact fixedCoefficientsFactor W B G p eta beta T v j lr s i
  rw [hs, bufferSlice, Matrix.mulVec_mulVec, hB]
  simp
end LTI.BufferedExcitation

#print axioms LTI.BufferedExcitation.outputFactor
#print axioms LTI.BufferedExcitation.krausFactor
#print axioms LTI.BufferedExcitation.fixedCoefficientsFactor
#print axioms LTI.BufferedExcitation.fixedBranchExcitation
#print axioms LTI.BufferedExcitation.bufferSlice
#print axioms LTI.BufferedExcitation.actualBufferAnnihilation
