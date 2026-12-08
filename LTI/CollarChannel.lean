import LTI.SewingCollar
import LTI.ExcitationLimit

/-! The fixed collar excitation sum is the energy of the entire
reindexed channel, including both seam bonds. -/
open Filter
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.CollarChannel
open LTI.SewingCollar (Collar Buffer bufferOrder collarTensor bufferTensor collarOperator)
open LTI.LocalExcitationAssembly (column)
open LTI.Kraus (energy channel)
open LTI.Transfer (Tensor)
variable {P C Q D X J : Type*} [Fintype P] [Fintype C] [Fintype Q] [Fintype D] [Fintype X] [Fintype J]
  [DecidableEq P] [DecidableEq C] [DecidableEq Q] [DecidableEq D] [DecidableEq X]
abbrev Mat (I K : Type*) := Matrix I K ℂ
set_option maxHeartbeats 2000000

def reorderedBranch (K : Mat (P × Buffer C Q) X) : Mat (Collar C P × Q) X :=
  K.submatrix bufferOrder.symm id

theorem reorderedColumn (K : Mat (P × Buffer C Q) X) (R : Mat X X) (i : X) (z : Collar C P) (q : Q) :
    column (reorderedBranch K*R) i (z,q)=column (K*R) i (bufferOrder.symm (z,q)) := rfl

theorem collarChannelLocalEnergy (S : Tensor C D) (U : Tensor P D) (B : Tensor Q D)
    (K : J → Mat (P × Buffer C Q) X) (rho R : Mat X X) (hR : rho=R*R.conjTranspose)
    (A : J → X → Mat P P)
    (hA : ∀ j i p q, column (K j*R) i (p,q)=
      (A j i).mulVec (fun x => Matrix.trace (U x*bufferTensor S B q)) p)
    (H : Mat (Collar C P) (Collar C P)) :
    energy (channel (fun j => reorderedBranch (K j)) rho)
      (LTI.Chain.liftAlong (Equiv.prodComm Q (Collar C P)) H) =
      ∑ j : J, ∑ i : X, energy (LTI.PeriodicMarginal.marginal (collarTensor S U) B)
        ((collarOperator (C := C) (A j i)).conjTranspose*H*collarOperator (C := C) (A j i)) := by
  apply LTI.LocalExcitationAssembly.channelLocalEnergy _ rho R hR (collarTensor S U) B
    (fun j i => collarOperator (C := C) (A j i))
  intro j i z q
  rw [reorderedColumn]
  exact LTI.SewingCollar.collarStateRepresentation S U B (A j i) (column (K j*R) i) (hA j i) z q

theorem collarChannelMomentLimit {Qn : ℕ → Type*} [∀ n, Fintype (Qn n)] [∀ n, DecidableEq (Qn n)]
    (S : Tensor C D) (U : Tensor P D) (B : (n : ℕ) → Tensor (Qn n) D)
    (K : (n : ℕ) → J → Mat (P × Buffer C (Qn n)) X) (rho R : Mat X X)
    (hR : rho=R*R.conjTranspose) (A : J → X → Mat P P)
    (hA : ∀ n j i p q, column (K n j*R) i (p,q)=
      (A j i).mulVec (fun x => Matrix.trace (U x*bufferTensor S (B n) q)) p)
    (omega : Mat (Collar C P) (Collar C P))
    (hlim : Tendsto (fun n => LTI.PeriodicMarginal.marginal (collarTensor S U) (B n)) atTop (𝓝 omega))
    (H : Mat (Collar C P) (Collar C P)) :
    Tendsto (fun n => energy (channel (fun j => reorderedBranch (K n j)) rho)
      (LTI.Chain.liftAlong (Equiv.prodComm (Qn n) (Collar C P)) H)) atTop
      (𝓝 (∑ j : J, ∑ i : X, energy omega
        ((collarOperator (C := C) (A j i)).conjTranspose*H*collarOperator (C := C) (A j i)))) := by
  have he := LTI.LocalExcitationAssembly.excitationSumLimit (collarTensor S U) B omega hlim
    (fun j i => collarOperator (C := C) (A j i)) H
  apply he.congr'
  exact Eventually.of_forall fun n => (collarChannelLocalEnergy S U (B n) (K n) rho R hR A (hA n) H).symm
end LTI.CollarChannel

#print axioms LTI.CollarChannel.reorderedColumn
#print axioms LTI.CollarChannel.collarChannelLocalEnergy
#print axioms LTI.CollarChannel.collarChannelMomentLimit
