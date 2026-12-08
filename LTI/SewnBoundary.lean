import LTI.SewingGauge
import LTI.BufferedExcitation

/-! Lift exact sewn-window annihilation to the complete output space. -/
open scoped BigOperators
namespace LTI.SewnBoundary
open LTI.PhysicalSewing (Mat Pair End Out inputBlock outputBlock kraus)
open LTI.MPS (Tensor blockMatrix outerBufferVector)
open LTI.Transfer (endpointProduct)
variable {D P Q U I : Type*} [Fintype D] [Fintype P] [Fintype Q]
  [Fintype U] [Fintype I]
set_option maxHeartbeats 1000000
abbrev Input (P U I : Type*) := (P × P) × (U × (I × U))
abbrev Output (P Q U I : Type*) := ((P × P) × Q) × (U × (I × U))
abbrev Window (P Q U : Type*) := (((U × P) × Q) × (P × U))

def cycleOrder : Output P Q U I ≃ Window P Q U × I where
  toFun y := ((((y.2.2.2,y.1.1.2),y.1.2),(y.1.1.1,y.2.1)),y.2.2.1)
  invFun z := (((z.1.2.1,z.1.1.1.2),z.1.1.2),(z.1.2.2,(z.2,z.1.1.1.1)))
  left_inv := by rintro ⟨⟨⟨l,r⟩,s⟩,⟨i,⟨j,k⟩⟩⟩; rfl
  right_inv := by rintro ⟨⟨⟨⟨k,r⟩,s⟩,⟨l,i⟩⟩,j⟩; rfl

def cyclicTensor (T : Tensor P D) (B : Tensor Q D) (A : Tensor U D) :
    Tensor (Window P Q U) D :=
  fun z => ((A z.1.1.1 * T z.1.1.2) * B z.1.2) * (T z.2.1 * A z.2.2)

def goodVector (T : Tensor P D) (A : Tensor U D)
    (a b u v : D) (w : I → ℂ) : Input P U I → ℂ :=
  fun y => ((T y.1.1 * A y.2.1) a v * (A y.2.2.2 * T y.1.2) u b) * w y.2.2.1

noncomputable def cycleLift (H : Mat (Window P Q U) (Window P Q U)) :
    Mat (Output P Q U I) (Output P Q U I) := by
  classical
  exact Matrix.of fun y z => if (cycleOrder y).2 = (cycleOrder z).2 then
    H (cycleOrder y).1 (cycleOrder z).1 else 0

theorem cycleLiftAction (H : Mat (Window P Q U) (Window P Q U))
    (f : Output P Q U I → ℂ) (y : Output P Q U I) :
    Matrix.mulVec (cycleLift H) f y =
      ∑ z : Window P Q U, H (cycleOrder y).1 z *
        f (cycleOrder.symm (z,(cycleOrder y).2)) := by
  classical
  let e : Output P Q U I ≃ Window P Q U × I := cycleOrder
  change (∑ x : Output P Q U I, (if (e y).2 = (e x).2 then
    H (e y).1 (e x).1 else 0) * f x) = _
  calc
    _ = ∑ z : Window P Q U × I, (if (e y).2 = z.2 then H (e y).1 z.1 else 0) *
        f (e.symm z) := by
      simpa only [Equiv.symm_apply_apply] using
        e.sum_comp (fun z : Window P Q U × I =>
          (if (e y).2 = z.2 then H (e y).1 z.1 else 0) * f (e.symm z))
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_eq_single (e y).2]
      · simp [e]
      · intro i _ hi
        simp [Ne.symm hi]
      · simp

theorem cycleColumnAnnihilation (T : Tensor P D) (B : Tensor Q D) (A : Tensor U D)
    (H : Mat (Window P Q U) (Window P Q U))
    (hH : LTI.MPS.Annihilates H (cyclicTensor T B A))
    (u v : D) (c : ℂ) (w : I → ℂ) :
    Matrix.mulVec (cycleLift H)
      (fun y : Output P Q U I => c * cyclicTensor T B A (cycleOrder y).1 u v *
        w (cycleOrder y).2) = 0 := by
  funext y
  rw [cycleLiftAction]
  simp only [Equiv.apply_symm_apply, Pi.zero_apply]
  calc
    _ = (c * w (cycleOrder y).2) * (∑ z : Window P Q U,
      H (cycleOrder y).1 z * cyclicTensor T B A z u v) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = 0 := by rw [hH (cycleOrder y).1 u v, mul_zero]

theorem whitenedGoodVector [DecidableEq D] [DecidableEq P] [DecidableEq U] [DecidableEq I]
    (T : Tensor P D) (B : Tensor Q D) (A : Tensor U D)
    (TL TR SL SR : Mat D D)
    (hL : TL*SL=1) (hR : TR*SR=1) (hSL : SL*TL=1) (hSR : SR*TR=1)
    (G : Mat (End D) (P × P)) (p : Mat (P × P) (P × P))
    (hGW : G*inputBlock (blockMatrix T*endpointProduct TL TR)=1)
    (hpW : p*inputBlock (blockMatrix T*endpointProduct TL TR)=
      inputBlock (blockMatrix T*endpointProduct TL TR))
    (eta : End D → ℂ) (c : ℂ)
    (heta : Matrix.mulVec (LTI.MPS.tensorBlock (endpointProduct TL TR) (endpointProduct TL TR)) eta =
      fun z => c*outerBufferVector z)
    (buf : Q → ℂ) (a b u v : D) (j : Pair D) (w : I → ℂ) :
    Matrix.mulVec (LTI.Intertwine.exterior (kraus
      (outputBlock (blockMatrix T*endpointProduct TL TR) (blockMatrix B*endpointProduct TL TR))
      G p eta buf (Sum.inl j))) (goodVector T A a b u v w) =
      (fun y : Output P Q U I => (c*endpointProduct SL SR j (a,b)) *
        cyclicTensor T B A (cycleOrder y).1 u v * w (cycleOrder y).2) := by
  funext y
  rw [LTI.PhysicalSewing.exteriorAction]
  let K := kraus (outputBlock (blockMatrix T*endpointProduct TL TR)
    (blockMatrix B*endpointProduct TL TR)) G p eta buf (Sum.inl j)
  let x : P × P → ℂ := fun lr =>
    (T lr.1 * A y.2.1) a v * (A y.2.2.2 * T lr.2) u b
  change Matrix.mulVec K (fun lr => x lr * w y.2.2.1) y.1 = _
  calc
    _ = Matrix.mulVec K x y.1 * w y.2.2.1 := by
      change (∑ lr : P × P, K y.1 lr * (x lr * w y.2.2.1)) =
        (∑ lr : P × P, K y.1 lr * x lr) * w y.2.2.1
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun lr _ => (mul_assoc _ _ _).symm)
    _ = _ := by
      have h := LTI.SewingGauge.whitenedKrausWindow T B TL TR SL SR hL hR hSL hSR
        G p hGW hpW eta c heta buf (A y.2.1) (A y.2.2.2) a b u v j
        y.1.1.1 y.1.1.2 y.1.2
      change Matrix.mulVec K x y.1 = _ at h
      rw [h]
      rfl

theorem whitenedGoodBoundary [DecidableEq D] [DecidableEq P] [DecidableEq U] [DecidableEq I]
    (T : Tensor P D) (B : Tensor Q D) (A : Tensor U D)
    (H : Mat (Window P Q U) (Window P Q U))
    (hH : LTI.MPS.Annihilates H (cyclicTensor T B A))
    (TL TR SL SR : Mat D D)
    (hL : TL*SL=1) (hR : TR*SR=1) (hSL : SL*TL=1) (hSR : SR*TR=1)
    (G : Mat (End D) (P × P)) (p : Mat (P × P) (P × P))
    (hGW : G*inputBlock (blockMatrix T*endpointProduct TL TR)=1)
    (hpW : p*inputBlock (blockMatrix T*endpointProduct TL TR)=
      inputBlock (blockMatrix T*endpointProduct TL TR))
    (eta : End D → ℂ) (c : ℂ)
    (heta : Matrix.mulVec (LTI.MPS.tensorBlock (endpointProduct TL TR) (endpointProduct TL TR)) eta =
      fun z => c*outerBufferVector z)
    (buf : Q → ℂ) (a b u v : D) (j : Pair D) (w : I → ℂ) :
    Matrix.mulVec (cycleLift H) (Matrix.mulVec (LTI.Intertwine.exterior (kraus
      (outputBlock (blockMatrix T*endpointProduct TL TR) (blockMatrix B*endpointProduct TL TR))
      G p eta buf (Sum.inl j))) (goodVector T A a b u v w)) = 0 := by
  rw [whitenedGoodVector T B A TL TR SL SR hL hR hSL hSR G p hGW hpW eta c heta buf a b u v j w]
  exact cycleColumnAnnihilation T B A H hH u v _ w

theorem killColumnSpan {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (H : Mat Y Y) (K : Mat Y X) (W : Mat X Z)
    (h : ∀ z : Z, Matrix.mulVec H (Matrix.mulVec K (fun x => W x z)) = 0) :
    H*K*W=0 := by
  ext y z
  have hz := congrFun (h z) y
  rw [Matrix.mulVec_mulVec] at hz
  change (∑ x : X, (H*K) y x * W x z) = 0 at hz
  exact hz

theorem killSupport {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (H : Mat Y Y) (K : Mat Y X) (W : Mat X Z) (G : Mat Z X)
    (p : Mat X X) (hp : W*G=p) (h : H*K*W=0) : H*K*p=0 := by
  rw [← hp, ← Matrix.mul_assoc, h, Matrix.zero_mul]
end LTI.SewnBoundary

#print axioms LTI.SewnBoundary.cycleLiftAction
#print axioms LTI.SewnBoundary.cycleColumnAnnihilation
#print axioms LTI.SewnBoundary.whitenedGoodVector
#print axioms LTI.SewnBoundary.whitenedGoodBoundary
#print axioms LTI.SewnBoundary.killColumnSpan
#print axioms LTI.SewnBoundary.killSupport
