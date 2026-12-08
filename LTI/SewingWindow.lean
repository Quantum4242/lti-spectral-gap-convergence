import LTI.PhysicalSewing
import LTI.GaugeReset
open scoped BigOperators
namespace LTI.SewingWindow
open LTI.PhysicalSewing (Pair End Out Mat inputBlock outputBlock kraus)
open LTI.MPS (Tensor blockMatrix windowVirtual sewnPhysical sewnAmplitude outerBufferVector)
variable {D P Q : Type*} [Fintype D] [Fintype P] [Fintype Q]
set_option maxHeartbeats 1000000

theorem rawWindowAction [DecidableEq D] (T : Tensor P D)
    (A C : Mat D D) (a b u v : D) (p q : P) :
    Matrix.mulVec (inputBlock (blockMatrix T)) (windowVirtual A C a b u v) (p,q) =
      (T p * A) a v * (C * T q) u b := by
  classical
  calc
    _ = ∑ o : Pair D, ∑ k : Pair D,
        T p o.1 k.1 * T q k.2 o.2 * windowVirtual A C a b u v (o,k) := by
      simp only [inputBlock, LTI.PhysicalSewing.reorderColumns,
        LTI.PhysicalSewing.inputOrder, LTI.MPS.tensorBlock, blockMatrix,
        Matrix.of_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type] <;> rfl
    _ = ∑ k : Pair D, T p a k.1 * T q k.2 b * (A k.1 v * C u k.2) := by
      rw [Finset.sum_eq_single (a,b)]
      · simp [windowVirtual]
      · intro o _ ho
        simp [windowVirtual,ho]
      · simp
    _ = _ := by
      simp only [Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (s := (Finset.univ : Finset D))]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem rawOutputAction (T : Tensor P D) (B : Tensor Q D)
    (x : Out D → ℂ) (p q : P) (s : Q) :
    Matrix.mulVec (outputBlock (blockMatrix T) (blockMatrix B)) x ((p,q),s) =
      sewnPhysical (T p) (T q) (B s) x := by
  calc
    _ = ∑ o : Pair D, ∑ z : Pair D, ∑ k : Pair D,
        T p o.1 k.1 * T q k.2 o.2 * B s z.1 z.2 * x ((o,z),k) := by
      simp only [outputBlock, LTI.PhysicalSewing.reorderColumns,
        LTI.PhysicalSewing.outputOrder, LTI.MPS.tensorBlock, blockMatrix,
        Matrix.of_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type] <;> rfl
    _ = _ := by
      unfold sewnPhysical
      apply Finset.sum_congr rfl
      intro o _
      exact Finset.sum_comm

theorem recoverWindow [DecidableEq D] (W : Mat (P × P) (End D))
    (G : Mat (End D) (P × P)) (p : Mat (P × P) (P × P))
    (hGW : G*W=1) (hpW : p*W=W) (x : End D → ℂ) :
    Matrix.mulVec G (Matrix.mulVec p (Matrix.mulVec W x)) = x := by
  have hp : Matrix.mulVec p (Matrix.mulVec W x) = Matrix.mulVec W x := by
    rw [Matrix.mulVec_mulVec,hpW]
  rw [hp,Matrix.mulVec_mulVec,hGW,Matrix.one_mulVec]

theorem scaledRawReset (L R B : Mat D D) (x : End D → ℂ)
    (j : Pair D) (c : ℂ) :
    sewnPhysical L R B (Matrix.mulVec
      (LTI.MPS.resetMatrix (fun z : End D => c * outerBufferVector z) j) x) =
      c * sewnAmplitude L R B x j := by
  rw [← LTI.MPS.physicalResetIdentity L R B x j]
  simp only [sewnPhysical, LTI.MPS.resetMatrixApply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro z _
  ring

theorem rawKrausWindow [DecidableEq D] [DecidableEq P]
    (T : Tensor P D) (B : Tensor Q D)
    (G : Mat (End D) (P × P)) (p : Mat (P × P) (P × P))
    (hGW : G*inputBlock (blockMatrix T)=1)
    (hpW : p*inputBlock (blockMatrix T)=inputBlock (blockMatrix T))
    (buf : Q → ℂ) (A C : Mat D D) (a b u v : D)
    (j : Pair D) (c : ℂ) (l r : P) (s : Q) :
    Matrix.mulVec (kraus (outputBlock (blockMatrix T) (blockMatrix B)) G p
      (fun z : End D => c * outerBufferVector z) buf (Sum.inl j))
      (fun lr : P × P => (T lr.1 * A) a v * (C * T lr.2) u b) ((l,r),s) =
      c * (if j = (a,b) then (((C * T r) * B s) * (T l * A)) u v else 0) := by
  let x := windowVirtual A C a b u v
  have hx : (fun lr : P × P => (T lr.1 * A) a v * (C * T lr.2) u b) =
      Matrix.mulVec (inputBlock (blockMatrix T)) x := by
    funext lr
    exact (rawWindowAction T A C a b u v lr.1 lr.2).symm
  rw [hx]
  change Matrix.mulVec (outputBlock (blockMatrix T) (blockMatrix B) *
    (LTI.MPS.resetMatrix (fun z : End D => c * outerBufferVector z) j *
      (G*p : Mat (End D) (P × P)) : Mat (Out D) (P × P)) :
        Mat ((P × P) × Q) (P × P))
    (Matrix.mulVec (inputBlock (blockMatrix T)) x) ((l,r),s) = _
  rw [← LTI.MPS.physicalKrausMatrix]
  unfold LTI.MPS.physicalKrausVector
  rw [recoverWindow (inputBlock (blockMatrix T)) G p hGW hpW x,
    rawOutputAction, scaledRawReset, LTI.MPS.sewnWindowIdentity]

theorem complementKrausWindow [DecidableEq D] [DecidableEq P]
    (T : Tensor P D) (B : Tensor Q D)
    (G : Mat (End D) (P × P)) (p : Mat (P × P) (P × P))
    (hpW : p*inputBlock (blockMatrix T)=inputBlock (blockMatrix T))
    (eta : End D → ℂ) (buf : Q → ℂ) (A C : Mat D D) (a b u v : D) :
    Matrix.mulVec (kraus (outputBlock (blockMatrix T) (blockMatrix B)) G p eta buf
      (Sum.inr ())) (fun lr : P × P => (T lr.1 * A) a v * (C * T lr.2) u b) = 0 := by
  have hx : (fun lr : P × P => (T lr.1 * A) a v * (C * T lr.2) u b) =
      Matrix.mulVec (inputBlock (blockMatrix T)) (windowVirtual A C a b u v) := by
    funext lr
    exact (rawWindowAction T A C a b u v lr.1 lr.2).symm
  have hz : ((1-p)*inputBlock (blockMatrix T) : Mat (P × P) (End D))=0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,hpW,sub_self]
  rw [hx]
  change Matrix.mulVec (LTI.PhysicalSewing.appendMatrix (X := P × P) buf * (1-p) :
    Mat ((P × P) × Q) (P × P))
    (Matrix.mulVec (inputBlock (blockMatrix T)) (windowVirtual A C a b u v)) = 0
  have h0 : Matrix.mulVec (1-p) (Matrix.mulVec (inputBlock (blockMatrix T))
      (windowVirtual A C a b u v)) = 0 := by
    rw [Matrix.mulVec_mulVec,hz]
    simp
  rw [← Matrix.mulVec_mulVec,h0]
  simp
end LTI.SewingWindow

#print axioms LTI.SewingWindow.rawWindowAction
#print axioms LTI.SewingWindow.rawOutputAction
#print axioms LTI.SewingWindow.recoverWindow
#print axioms LTI.SewingWindow.scaledRawReset
#print axioms LTI.SewingWindow.rawKrausWindow
#print axioms LTI.SewingWindow.complementKrausWindow
