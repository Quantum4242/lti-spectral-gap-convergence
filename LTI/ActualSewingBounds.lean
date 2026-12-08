import LTI.WindowSupport
import LTI.SewingEnergyAssembly
import LTI.ParentWindowGap
import LTI.SewingParentSupport

/-! Instantiate the buffered estimates with the actual whitened exterior
channel. Buffer-only annihilation holds on every Kraus branch. -/
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.ActualSewingBounds
open LTI.PhysicalSewing (Mat Pair End inputBlock outputBlock kraus)
open LTI.SewnBoundary (Input Output Window cycleLift cyclicTensor)
open LTI.Transfer (endpointProduct)
open LTI.MPS (Tensor blockMatrix squaredMass Annihilates)
open LTI.Kraus (energy channel pullback)
open LTI.Intertwine (exterior interior)
variable {D P Q U I : Type*} [Fintype D] [Fintype P] [Fintype Q] [Fintype U] [Fintype I]
  [DecidableEq D] [DecidableEq P] [DecidableEq Q] [DecidableEq U] [DecidableEq I]
set_option maxHeartbeats 2000000

def bufferEquiv {X V : Type*} : (X × V) × Q ≃ (X × Q) × V where
  toFun z := ((z.1.1,z.2),z.1.2)
  invFun z := ((z.1.1,z.2),z.1.2)
  left_inv := by rintro ⟨⟨x,v⟩,q⟩; rfl
  right_inv := by rintro ⟨⟨x,q⟩,v⟩; rfl

def bufferLift {X V : Type*} [DecidableEq X] [DecidableEq V] (C : Mat Q Q) : Mat ((X × Q) × V) ((X × Q) × V) :=
  LTI.Chain.liftAlong bufferEquiv C

theorem bufferLiftAction {X V : Type*} [Fintype X] [Fintype V] [DecidableEq X] [DecidableEq V]
    (C : Mat Q Q) (w : (X × Q) × V → ℂ) (x : X) (q : Q) (v : V) :
    (bufferLift C).mulVec w ((x,q),v)=C.mulVec (fun s => w ((x,s),v)) q :=
  LTI.ParentHamiltonian.liftAction bufferEquiv C w (x,v) q

theorem bufferLiftHermitian {X V : Type*} [Fintype X] [Fintype V] [DecidableEq X] [DecidableEq V]
    (C : Mat Q Q) (hC : C.IsHermitian) : (bufferLift (X := X) (V := V) C).IsHermitian := by
  change (LTI.Chain.liftAlong bufferEquiv C).conjTranspose = _
  rw [LTI.ParentWindowGap.liftAdjoint,hC.eq]
  rfl

theorem interiorPositive {X V : Type*} [Fintype X] [Fintype V] [DecidableEq X] [DecidableEq V]
    (H : Mat V V) (hH : H.PosSemidef) : (interior X H).PosSemidef := by
  change (LTI.Chain.liftAlong (Equiv.refl (X × V)) H).PosSemidef
  exact LTI.ParentWindowGap.liftPositive _ _ hH

theorem cycleLiftPositive (H : Mat (Window P Q U) (Window P Q U)) (hH : H.PosSemidef) :
    (cycleLift (I := I) H).PosSemidef := by
  let e : I × Window P Q U ≃ Output P Q U I :=
    (Equiv.prodComm I (Window P Q U)).trans LTI.SewnBoundary.cycleOrder.symm
  have he : cycleLift (I := I) H = LTI.Chain.liftAlong e H := by
    classical
    ext x y
    unfold cycleLift LTI.Chain.liftAlong
    simp only [Matrix.of_apply]
    have hx₁ : (e.symm x).1 = (LTI.SewnBoundary.cycleOrder x).2 := rfl
    have hy₁ : (e.symm y).1 = (LTI.SewnBoundary.cycleOrder y).2 := rfl
    have hx₂ : (e.symm x).2 = (LTI.SewnBoundary.cycleOrder x).1 := rfl
    have hy₂ : (e.symm y).2 = (LTI.SewnBoundary.cycleOrder y).1 := rfl
    rw [hx₁,hy₁,hx₂,hy₂]
    by_cases h : (LTI.SewnBoundary.cycleOrder x).2=(LTI.SewnBoundary.cycleOrder y).2
    · simp only [if_pos h]
    · simp only [if_neg h]
  rw [he]
  exact LTI.ParentWindowGap.liftPositive _ _ hH

theorem bufferAnnihilatesBranch {V : Type*} [Fintype V] [DecidableEq V]
    (W : Mat P (Pair D)) (B : Mat Q (Pair D))
    (G : Mat (End D) (P × P)) (p : Mat (P × P) (P × P))
    (eta : End D → ℂ) (beta : Pair D → ℂ) (C : Mat Q Q) (hz : C*B=0) (j : Pair D ⊕ Unit) :
    (bufferLift (X := P × P) (V := V) C) *
      (exterior (kraus (outputBlock W B) G p eta (B.mulVec beta) j) :
        Mat (((P × P) × Q) × V) ((P × P) × V)) = 0 := by
  classical
  let K : Mat (((P × P) × Q) × V) ((P × P) × V) :=
    exterior (kraus (outputBlock W B) G p eta (B.mulVec beta) j)
  ext y z
  obtain ⟨⟨lr,q⟩,v⟩ := y
  change (bufferLift C).mulVec (fun x => K x z) ((lr,q),v)=0
  rw [bufferLiftAction]
  let f : P × P → ℂ := fun x => if (x,v)=z then 1 else 0
  have he (s : Q) : K ((lr,s),v) z =
      ∑ ab : Pair D, LTI.BufferedExcitation.krausCoefficient W G p eta beta f j lr ab * B s ab := by
    let w : (P × P) × V → ℂ := fun x => if x=z then 1 else 0
    have hcol : ∀ y, K y z=K.mulVec w y := by
      intro y
      change K y z=∑ x, K y x*w x
      simp [w]
    rw [hcol,LTI.PhysicalSewing.exteriorAction]
    exact LTI.BufferedExcitation.krausFactor W B G p eta beta f j lr s
  change (∑ s : Q, C q s * K ((lr,s),v) z)=0
  simp only [he,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro ab _
  have hh := congrArg (fun M : Mat Q (Pair D) => M q ab) hz
  change (∑ s : Q, C q s*B s ab)=0 at hh
  calc
    _ = LTI.BufferedExcitation.krausCoefficient W G p eta beta f j lr ab *
      (∑ s : Q, C q s*B s ab) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = 0 := by rw [hh,mul_zero]

theorem actualBufferedBounds (T : Tensor P D) (B : Tensor Q D) (A : Tensor U D)
    (TL TR SL SR : Mat D D) (hL : TL*SL=1) (hR : TR*SR=1)
    (hSL : SL*TL=1) (hSR : SR*TR=1)
    (G : Mat (End D) (P × P)) (p : Mat (P × P) (P × P))
    (hGW : G*inputBlock (blockMatrix T*endpointProduct TL TR)=1)
    (hpW : p*inputBlock (blockMatrix T*endpointProduct TL TR)=inputBlock (blockMatrix T*endpointProduct TL TR))
    (hp : p.IsHermitian) (hpp : p*p=p)
    (hWGp : inputBlock (blockMatrix T*endpointProduct TL TR)*G*p=p)
    (eta : End D → ℂ) (c : ℂ) (heta : squaredMass eta=1)
    (hreset : Matrix.mulVec (LTI.MPS.tensorBlock (endpointProduct TL TR) (endpointProduct TL TR)) eta =
      fun z => c*LTI.MPS.outerBufferVector z)
    (beta : Pair D → ℂ) (hbeta : squaredMass beta=1)
    (l u lr ur : ℝ) (hl : 0<l) (hu : 0<u) (hlu : l≤u) (hlr : 0≤lr) (hur : 0≤ur)
    (hW : ∀ v, l*squaredMass v ≤ squaredMass ((blockMatrix T*endpointProduct TL TR).mulVec v) ∧
      squaredMass ((blockMatrix T*endpointProduct TL TR).mulVec v)≤u*squaredMass v)
    (hB : ∀ v, lr*squaredMass v ≤ squaredMass ((blockMatrix B*endpointProduct TL TR).mulVec v) ∧
      squaredMass ((blockMatrix B*endpointProduct TL TR).mulVec v)≤ur*squaredMass v)
    (J : Mat (LTI.WindowSupport.GoodIndex D I) (Input P U I))
    (Pg rho : Mat (Input P U I) (Input P U I))
    (hPg : LTI.WindowSupport.goodBlock T A*J=Pg)
    (hP : Pg.IsHermitian) (hPP : Pg*Pg=Pg) (hrho : rho.PosSemidef)
    (F : Mat (U × (I × U)) (U × (I × U))) (hF : F.PosSemidef)
    (H : Mat (Window P Q U) (Window P Q U)) (hH : H.PosSemidef)
    (hzH : Annihilates H (cyclicTensor T B A))
    (C : Mat Q Q) (hC : C.IsHermitian) (hzC : C*blockMatrix B=0)
    (M e : ℝ) (hM : 0≤M) (he : energy rho (1-Pg)≤e)
    (hbound : cycleLift (I := I) H≤(M : ℂ) • (1 : Mat (Output P Q U I) (Output P Q U I)))
    (hbound2 : cycleLift (I := I) H*cycleLift H≤((M^2 : ℝ) : ℂ) • (1 : Mat (Output P Q U I) (Output P Q U I))) :
    let W := blockMatrix T*endpointProduct TL TR
    let V := blockMatrix B*endpointProduct TL TR
    let K := fun j => exterior (kraus (outputBlock W V) G p eta (V.mulVec beta) j)
    let sigma := channel K rho
    let S := interior ((P × P) × Q) F + cycleLift H + bufferLift C
    let a := l^2*lr/u^2
    let b := u^2*ur/l^2
    a*energy rho (interior (P × P) F)≤energy sigma S ∧
    energy sigma S≤b*energy rho (interior (P × P) F)+(M*b)*e ∧
    energy sigma (S*S)≤(Real.sqrt (b*energy rho (interior (P × P) F*interior (P × P) F))+
      Real.sqrt ((M^2*b)*e))^2 := by
  dsimp only
  let W := blockMatrix T*endpointProduct TL TR
  let V := blockMatrix B*endpointProduct TL TR
  let K := fun j => kraus (outputBlock W V) G p eta (V.mulVec beta) j
  let a := l^2*lr/u^2
  let b := u^2*ur/l^2
  have hmass : ∀ v, a*squaredMass v ≤ ∑ j, squaredMass ((K j).mulVec v) ∧
      (∑ j, squaredMass ((K j).mulVec v))≤b*squaredMass v :=
    LTI.PhysicalSewing.exteriorMassForProjection W V l u lr ur hl hu hlu hlr hur
      hW hB eta heta beta hbeta G p hp hpp hWGp
  obtain ⟨⟨hmlo,hmhi⟩,hinter⟩ := LTI.PhysicalSewing.exteriorChannel (I := U × (I × U)) K a b hmass
  have hfirst := LTI.SewingEnergyAssembly.exteriorFirstMoments K rho F hrho hF a b hmlo hmhi
  have hz (j : Pair D ⊕ Unit) : (cycleLift H*exterior (K j) :
      Mat (Output P Q U I) (Input P U I))*Pg=0 :=
    LTI.WindowSupport.actualBoundaryOnSupport T B A H hzH TL TR SL SR hL hR hSL hSR
      G p hGW hpW eta c hreset (V.mulVec beta) J Pg hPg j
  have hzV : C*V=0 := by dsimp [V]; rw [← Matrix.mul_assoc,hzC,Matrix.zero_mul]
  have hbuf (j : Pair D ⊕ Unit) : (bufferLift (X := P × P) (V := U × (I × U)) C * exterior (K j) :
      Mat (Output P Q U I) (Input P U I)) = 0 := by
    change (bufferLift (X := P × P) (V := U × (I × U)) C *
      exterior (kraus (outputBlock W V) G p eta (V.mulVec beta) j) :
      Mat (Output P Q U I) (Input P U I)) = 0
    exact bufferAnnihilatesBranch (V := U × (I × U)) W V G p eta beta C hzV j
  exact LTI.SewingEnergyAssembly.bufferedEnergyBounds (fun j => exterior (K j)) rho Pg
    (interior (P × P) F) (interior ((P × P) × Q) F) (cycleLift H) (bufferLift C)
    a b M e hrho hP hPP (interiorPositive F hF) (cycleLiftPositive H hH)
    (bufferLiftHermitian C hC) (interiorPositive (X := P × P) F hF).isHermitian
    (hinter F) hz hbuf hfirst.1 hfirst.2 hmhi hM
    (by dsimp [b]; positivity) he hbound hbound2
end LTI.ActualSewingBounds

#print axioms LTI.ActualSewingBounds.bufferLiftAction
#print axioms LTI.ActualSewingBounds.bufferLiftHermitian
#print axioms LTI.ActualSewingBounds.interiorPositive
#print axioms LTI.ActualSewingBounds.cycleLiftPositive
#print axioms LTI.ActualSewingBounds.bufferAnnihilatesBranch
#print axioms LTI.ActualSewingBounds.actualBufferedBounds
