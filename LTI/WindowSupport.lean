import LTI.SewnBoundary
import LTI.InjectiveGram

/-! The actual good support is the tensor product of both endpoint
window maps and the untouched middle identity. -/
open scoped BigOperators
namespace LTI.WindowSupport
open LTI.PhysicalSewing (Mat Pair End Out inputBlock outputBlock kraus)
open LTI.SewnBoundary (Input Output Window goodVector cycleLift cyclicTensor)
open LTI.MPS (Tensor blockMatrix squaredMass tensorBlock outerBufferVector)
open LTI.Transfer (endpointProduct)
variable {D P Q U I : Type*} [Fintype D] [Fintype P] [Fintype Q] [Fintype U] [Fintype I]
set_option maxHeartbeats 1000000
abbrev GoodIndex (D I : Type*) := (Pair D × Pair D) × I
abbrev GoodRows (P U I : Type*) := ((P × U) × (U × P)) × I

def inputWindowOrder : Input P U I ≃ GoodRows P U I where
  toFun y := (((y.1.1,y.2.1),(y.2.2.2,y.1.2)),y.2.2.1)
  invFun z := ((z.1.1.1,z.1.2.2),(z.1.1.2,(z.2,z.1.2.1)))
  left_inv := by rintro ⟨⟨l,r⟩,⟨i,⟨j,k⟩⟩⟩; rfl
  right_inv := by rintro ⟨⟨⟨l,i⟩,⟨k,r⟩⟩,j⟩; rfl

def leftWindow (T : Tensor P D) (A : Tensor U D) : Tensor (P × U) D :=
  fun y => T y.1 * A y.2

def rightWindow (T : Tensor P D) (A : Tensor U D) : Tensor (U × P) D :=
  fun y => A y.1 * T y.2

noncomputable def goodBlock [DecidableEq I] (T : Tensor P D) (A : Tensor U D) :
    Mat (Input P U I) (GoodIndex D I) :=
  Matrix.of fun y z => (tensorBlock
    (tensorBlock (blockMatrix (leftWindow T A)) (blockMatrix (rightWindow T A)))
    (1 : Mat I I)) (inputWindowOrder y) z

theorem goodBlockColumn [DecidableEq I] (T : Tensor P D) (A : Tensor U D)
    (z : GoodIndex D I) :
    (fun y => goodBlock T A y z) = goodVector T A z.1.1.1 z.1.2.2 z.1.2.1 z.1.1.2
      (fun i => if i=z.2 then 1 else 0) := by
  funext y
  simp only [goodBlock, tensorBlock, blockMatrix, Matrix.of_apply, inputWindowOrder,
    leftWindow, rightWindow, goodVector, Matrix.one_apply, Equiv.coe_fn_mk]

theorem goodBlockMassLower [DecidableEq I] (T : Tensor P D) (A : Tensor U D)
    (l r : ℝ) (hl : 0 < l) (hr : 0 < r)
    (hL : ∀ v, l*squaredMass v ≤ squaredMass (Matrix.mulVec (blockMatrix (leftWindow T A)) v))
    (hR : ∀ v, r*squaredMass v ≤ squaredMass (Matrix.mulVec (blockMatrix (rightWindow T A)) v))
    (v : GoodIndex D I → ℂ) :
    (l*r)*squaredMass v ≤ squaredMass (Matrix.mulVec (goodBlock T A) v) := by
  let V := tensorBlock (tensorBlock (blockMatrix (leftWindow T A)) (blockMatrix (rightWindow T A))) (1 : Mat I I)
  have hact : Matrix.mulVec (goodBlock T A) v = fun y => Matrix.mulVec V v (inputWindowOrder y) := by rfl
  rw [hact]
  have hmass : squaredMass (fun y : Input P U I => Matrix.mulVec V v (inputWindowOrder y)) =
      squaredMass (Matrix.mulVec V v) :=
    inputWindowOrder.sum_comp (fun y : GoodRows P U I => ‖Matrix.mulVec V v y‖^2)
  rw [hmass]
  have h := LTI.MPS.tensorBlockLower
    (tensorBlock (blockMatrix (leftWindow T A)) (blockMatrix (rightWindow T A)))
    (1 : Mat I I) (l*r) 1 (mul_nonneg hl.le hr.le)
    (LTI.MPS.tensorBlockLower _ _ l r hl.le hL hR)
    (fun w => by rw [Matrix.one_mulVec,one_mul]) v
  simpa only [mul_one] using h

theorem fixedGoodProjection [DecidableEq D] [DecidableEq P] [DecidableEq U] [DecidableEq I]
    (T : Tensor P D) (A : Tensor U D)
    (hL : Function.Injective (blockMatrix (leftWindow T A)).mulVecLin)
    (hR : Function.Injective (blockMatrix (rightWindow T A)).mulVecLin) :
    ∃ (J : Mat (GoodIndex D I) (Input P U I)) (Pg : Mat (Input P U I) (Input P U I)),
      J*goodBlock (I := I) T A=1 ∧ goodBlock (I := I) T A*J=Pg ∧ Pg.IsHermitian ∧ Pg*Pg=Pg ∧
      Pg*goodBlock (I := I) T A=goodBlock (I := I) T A := by
  obtain ⟨l,hl,hlow⟩ := LTI.InjectiveGram.injectiveMassLower (blockMatrix (leftWindow T A)) hL
  obtain ⟨r,hr,hrow⟩ := LTI.InjectiveGram.injectiveMassLower (blockMatrix (rightWindow T A)) hR
  obtain ⟨J,Pg,hJ,hP,hh,hi,hW,_,_⟩ := LTI.BlockProjection.blockProjection
    (goodBlock (I := I) T A) (l*r) (mul_pos hl hr)
      (goodBlockMassLower (I := I) T A l r hl hr hlow hrow)
  exact ⟨J,Pg,hJ,hP,hh,hi,hW⟩

theorem complementGoodVector [DecidableEq D] [DecidableEq P] [DecidableEq U] [DecidableEq I]
    (T : Tensor P D) (B : Tensor Q D) (A : Tensor U D)
    (TL TR SL SR : Mat D D) (hL : TL*SL=1) (hR : TR*SR=1)
    (G : Mat (End D) (P × P)) (p : Mat (P × P) (P × P))
    (hpW : p*inputBlock (blockMatrix T*endpointProduct TL TR)=inputBlock (blockMatrix T*endpointProduct TL TR))
    (eta : End D → ℂ) (buf : Q → ℂ) (a b u v : D) (w : I → ℂ) :
    Matrix.mulVec (LTI.Intertwine.exterior (kraus
      (outputBlock (blockMatrix T*endpointProduct TL TR) (blockMatrix B*endpointProduct TL TR))
      G p eta buf (Sum.inr ()))) (goodVector T A a b u v w)=0 := by
  funext y
  rw [LTI.PhysicalSewing.exteriorAction]
  let K := kraus (outputBlock (blockMatrix T*endpointProduct TL TR)
    (blockMatrix B*endpointProduct TL TR)) G p eta buf (Sum.inr ())
  let x : P × P → ℂ := fun lr => (T lr.1 * A y.2.1) a v * (A y.2.2.2 * T lr.2) u b
  change Matrix.mulVec K (fun lr => x lr * w y.2.2.1) y.1 = 0
  have hx : x = Matrix.mulVec (inputBlock (blockMatrix T))
      (LTI.MPS.windowVirtual (A y.2.1) (A y.2.2.2) a b u v) := by
    funext lr
    exact (LTI.SewingWindow.rawWindowAction T (A y.2.1) (A y.2.2.2) a b u v lr.1 lr.2).symm
  have hz : Matrix.mulVec K x=0 := by
    rw [hx]
    exact LTI.SewingGauge.whitenedComplementImage (blockMatrix T) (blockMatrix B)
      TL TR SL SR hL hR G p hpW eta buf _
  calc
    _ = Matrix.mulVec K x y.1 * w y.2.2.1 := by
      change (∑ lr : P × P, K y.1 lr * (x lr*w y.2.2.1)) =
        (∑ lr : P × P, K y.1 lr * x lr)*w y.2.2.1
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun lr _ => (mul_assoc _ _ _).symm)
    _ = 0 := by rw [hz]; simp

theorem actualBoundaryOnSupport [DecidableEq D] [DecidableEq P] [DecidableEq U] [DecidableEq I]
    (T : Tensor P D) (B : Tensor Q D) (A : Tensor U D)
    (H : Mat (Window P Q U) (Window P Q U))
    (hH : LTI.MPS.Annihilates H (cyclicTensor T B A))
    (TL TR SL SR : Mat D D) (hL : TL*SL=1) (hR : TR*SR=1) (hSL : SL*TL=1) (hSR : SR*TR=1)
    (G : Mat (End D) (P × P)) (p : Mat (P × P) (P × P))
    (hGW : G*inputBlock (blockMatrix T*endpointProduct TL TR)=1)
    (hpW : p*inputBlock (blockMatrix T*endpointProduct TL TR)=inputBlock (blockMatrix T*endpointProduct TL TR))
    (eta : End D → ℂ) (c : ℂ)
    (heta : Matrix.mulVec (tensorBlock (endpointProduct TL TR) (endpointProduct TL TR)) eta =
      fun z => c*outerBufferVector z)
    (buf : Q → ℂ) (J : Mat (GoodIndex D I) (Input P U I)) (Pg : Mat (Input P U I) (Input P U I))
    (hPg : goodBlock T A*J=Pg) (j : Pair D ⊕ Unit) :
    let K : Mat (Output P Q U I) (Input P U I) := LTI.Intertwine.exterior (kraus
      (outputBlock (blockMatrix T*endpointProduct TL TR) (blockMatrix B*endpointProduct TL TR)) G p eta buf j)
    (cycleLift H * K : Mat (Output P Q U I) (Input P U I))*Pg=0 := by
  dsimp only
  apply LTI.SewnBoundary.killSupport _ _ (goodBlock T A) J Pg hPg
  apply LTI.SewnBoundary.killColumnSpan
  intro z
  rw [goodBlockColumn]
  cases j with
  | inl o =>
    exact LTI.SewnBoundary.whitenedGoodBoundary (I := I) T B A H hH TL TR SL SR hL hR hSL hSR
      G p hGW hpW eta c heta buf z.1.1.1 z.1.2.2 z.1.2.1 z.1.1.2 o
      (fun i : I => if i=z.2 then 1 else 0)
  | inr k =>
    cases k
    rw [complementGoodVector T B A TL TR SL SR hL hR G p hpW eta buf]
    simp
end LTI.WindowSupport

#print axioms LTI.WindowSupport.goodBlockColumn
#print axioms LTI.WindowSupport.goodBlockMassLower
#print axioms LTI.WindowSupport.fixedGoodProjection
#print axioms LTI.WindowSupport.complementGoodVector
#print axioms LTI.WindowSupport.actualBoundaryOnSupport
