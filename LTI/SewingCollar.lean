import LTI.Chain
import LTI.ParentHamiltonian
import LTI.ParentWindowGap
import LTI.PeriodicMarginal
import LTI.LocalExcitationAssembly

/-! The two nearest buffer sites belong to the fixed observation
window, but the excitation acts trivially on these collar sites.
The middle buffer alone tends to infinity. -/
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.SewingCollar
open LTI.Transfer (Tensor Pair)
open LTI.Chain (liftAlong)
open LTI.Kraus (energy)
open LTI.LocalExcitationAssembly (reshape column)
variable {P C Q D : Type*} [Fintype P] [Fintype C] [Fintype Q] [Fintype D]
  [DecidableEq P] [DecidableEq C] [DecidableEq Q] [DecidableEq D]
abbrev Mat (I K : Type*) := Matrix I K ℂ
abbrev Collar (C P : Type*) := (C × P) × C
abbrev Buffer (C Q : Type*) := (C × Q) × C
set_option maxHeartbeats 1000000

def collarOrder : (C × C) × P ≃ Collar C P where
  toFun z := ((z.1.1,z.2),z.1.2)
  invFun z := ((z.1.1,z.2),z.1.2)
  left_inv := by rintro ⟨⟨a,b⟩,p⟩; rfl
  right_inv := by rintro ⟨⟨a,p⟩,b⟩; rfl

def bufferOrder : P × Buffer C Q ≃ Collar C P × Q where
  toFun z := (((z.2.2,z.1),z.2.1.1),z.2.1.2)
  invFun z := (z.1.1.2,((z.1.2,z.2),z.1.1.1))
  left_inv := by rintro ⟨p,⟨⟨b,q⟩,a⟩⟩; rfl
  right_inv := by rintro ⟨⟨⟨a,p⟩,b⟩,q⟩; rfl

def collarTensor (S : Tensor C D) (U : Tensor P D) : Tensor (Collar C P) D :=
  fun z => (S z.1.1*U z.1.2)*S z.2

def bufferTensor (S : Tensor C D) (B : Tensor Q D) : Tensor (Buffer C Q) D :=
  fun z => (S z.1.1*B z.1.2)*S z.2

def collarOperator (A : Mat P P) : Mat (Collar C P) (Collar C P) :=
  liftAlong collarOrder A

theorem collarAmplitude (S : Tensor C D) (U : Tensor P D) (B : Tensor Q D)
    (a b : C) (p : P) (q : Q) :
    Matrix.trace (U p * bufferTensor S B ((b,q),a)) =
      Matrix.trace (collarTensor S U ((a,p),b)*B q) := by
  unfold bufferTensor collarTensor
  calc
    _ = Matrix.trace ((U p*(S b*B q))*S a) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (S a*(U p*(S b*B q))) := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

theorem collarAction (S : Tensor C D) (U : Tensor P D) (B : Tensor Q D)
    (A : Mat P P) (a b : C) (p : P) (q : Q) :
    A.mulVec (fun x => Matrix.trace (U x*bufferTensor S B ((b,q),a))) p =
      (collarOperator (C := C) A).mulVec
        (fun z => Matrix.trace (collarTensor S U z*B q)) ((a,p),b) := by
  have he := LTI.ParentHamiltonian.liftAction (collarOrder (C := C) (P := P)) A
    (fun z => Matrix.trace (collarTensor S U z*B q)) (a,b) p
  change (collarOperator (C := C) A).mulVec _ ((a,p),b) = _ at he
  rw [he]
  apply congrArg (fun v : P → ℂ => A.mulVec v p)
  funext x
  exact collarAmplitude S U B a b x q

theorem collarStateRepresentation (S : Tensor C D) (U : Tensor P D) (B : Tensor Q D)
    (A : Mat P P) (v : P × Buffer C Q → ℂ)
    (hv : ∀ p q, v (p,q)=A.mulVec (fun x => Matrix.trace (U x*bufferTensor S B q)) p)
    (z : Collar C P) (q : Q) :
    v (bufferOrder.symm (z,q)) =
      (collarOperator (C := C) A).mulVec (fun x => Matrix.trace (collarTensor S U x*B q)) z := by
  obtain ⟨⟨a,p⟩,b⟩ := z
  change v (p,((b,q),a)) = _
  rw [hv]
  exact collarAction S U B A a b p q

theorem collarExcitationDensity (S : Tensor C D) (U : Tensor P D) (B : Tensor Q D)
    (A : Mat P P) (v : P × Buffer C Q → ℂ)
    (hv : ∀ p q, v (p,q)=A.mulVec (fun x => Matrix.trace (U x*bufferTensor S B q)) p) :
    LTI.Chain.reduceAlong (Equiv.prodComm Q (Collar C P))
      (Matrix.vecMulVec (v ∘ bufferOrder.symm) (star (v ∘ bufferOrder.symm))) =
      collarOperator (C := C) A * LTI.PeriodicMarginal.marginal (collarTensor S U) B *
        (collarOperator (C := C) A).conjTranspose := by
  apply LTI.LocalExcitationAssembly.localExcitationDensity
  intro z q
  exact collarStateRepresentation S U B A v hv z q

theorem collarExcitationEnergy (S : Tensor C D) (U : Tensor P D) (B : Tensor Q D)
    (A : Mat P P) (H : Mat (Collar C P) (Collar C P))
    (v : P × Buffer C Q → ℂ)
    (hv : ∀ p q, v (p,q)=A.mulVec (fun x => Matrix.trace (U x*bufferTensor S B q)) p) :
    energy (Matrix.vecMulVec (v ∘ bufferOrder.symm) (star (v ∘ bufferOrder.symm)))
      (liftAlong (Equiv.prodComm Q (Collar C P)) H) =
      energy (LTI.PeriodicMarginal.marginal (collarTensor S U) B)
        ((collarOperator (C := C) A).conjTranspose*H*collarOperator (C := C) A) := by
  apply LTI.LocalExcitationAssembly.localExcitationEnergy
  intro z q
  exact collarStateRepresentation S U B A v hv z q

theorem collarOperatorSquare (A : Mat P P) :
    (collarOperator (C := C) A).conjTranspose*collarOperator (C := C) A =
      collarOperator (C := C) (A.conjTranspose*A) := by
  unfold collarOperator
  rw [LTI.ParentWindowGap.liftAdjoint, ← LTI.ParentWindowGap.liftMul]

theorem collarExpectation (rho : Mat (Collar C P) (Collar C P)) (A : Mat P P) :
    energy rho (collarOperator (C := C) A) =
      energy (LTI.Chain.reduceAlong collarOrder rho) A := by
  unfold energy collarOperator
  rw [LTI.Chain.liftAlongTrace]

theorem collarVariance (rho : Mat (Collar C P) (Collar C P)) (A : Mat P P) :
    LTI.LocalExcitationAssembly.variance rho (collarOperator (C := C) A) =
      LTI.LocalExcitationAssembly.variance (LTI.Chain.reduceAlong collarOrder rho) A := by
  unfold LTI.LocalExcitationAssembly.variance
  rw [collarOperatorSquare, collarExpectation]
  unfold collarOperator
  rw [LTI.Chain.liftAlongTrace]

theorem reindexEnergy {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (rho H : Mat W W) :
    energy (rho.submatrix e e) (H.submatrix e e)=energy rho H := by
  unfold energy
  rw [Matrix.submatrix_mul_equiv]
  apply congrArg Complex.re
  exact e.sum_comp (fun w : W => (rho*H) w w)

theorem reindexChannel {X Y Z J : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (e : Z ≃ Y) (K : J → Mat Y X) (rho : Mat X X) :
    (LTI.Kraus.channel K rho).submatrix e e =
      LTI.Kraus.channel (fun j => (K j).submatrix e id) rho := by
  classical
  ext x y
  simp only [LTI.Kraus.channel,Matrix.sum_apply,Matrix.submatrix_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply, id_eq]
end LTI.SewingCollar

#print axioms LTI.SewingCollar.collarAmplitude
#print axioms LTI.SewingCollar.collarAction
#print axioms LTI.SewingCollar.collarStateRepresentation
#print axioms LTI.SewingCollar.collarExcitationDensity
#print axioms LTI.SewingCollar.collarExcitationEnergy
#print axioms LTI.SewingCollar.collarOperatorSquare
#print axioms LTI.SewingCollar.collarExpectation
#print axioms LTI.SewingCollar.collarVariance
#print axioms LTI.SewingCollar.reindexEnergy
#print axioms LTI.SewingCollar.reindexChannel
