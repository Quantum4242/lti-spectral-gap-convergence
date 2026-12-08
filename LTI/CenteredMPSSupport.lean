import LTI.ParentWordSupport
import LTI.ParentWindowGap
import LTI.BondContext
import LTI.RelativeCompactness

/-! Construct the centered MPS projections required by relative compactness. -/
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.CenteredMPSSupport
open LTI.Chain (Op Word bond centerEquiv centerEquivApply centerLift centeredLift)
open LTI.Transfer (Tensor Pair wordTensor block)
open LTI.MPS (Annihilates blockMatrix contextAnnihilation)
variable {d D : Type*} [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
set_option maxHeartbeats 1000000

theorem centerWordTensor (A : Tensor d D) (m : ℕ) (a b : d) (x : Word d (2*m+1)) :
    wordTensor A (2*(m+1)+1) (centerEquiv m ((a,b),x)) =
      (A a * wordTensor A (2*m+1) x) * A b := by
  rw [centerEquivApply,LTI.Transfer.wordTensorCons]
  change A a * wordTensor A ((2*m+1)+1) (Fin.snoc x b) = _
  rw [LTI.BondContext.wordTensorSnoc,Matrix.mul_assoc]

theorem centerLiftAnnihilates (A : Tensor d D) (m : ℕ) (H : Op d (2*m+1))
    (hz : Annihilates H (wordTensor A (2*m+1))) :
    Annihilates (centerLift m H) (wordTensor A (2*(m+1)+1)) := by
  classical
  intro p a b
  let e : (d × d) × Word d (2*m+1) ≃ Word d (2*(m+1)+1) := centerEquiv m
  obtain ⟨⟨⟨u,v⟩,x⟩,rfl⟩ := e.surjective p
  rw [← e.sum_comp (fun q => centerLift m H (e ((u,v),x)) q * wordTensor A (2*(m+1)+1) q a b)]
  change (∑ q : (d × d) × Word d (2*m+1),
    LTI.Chain.liftAlong e H (e ((u,v),x)) (e q) * wordTensor A (2*(m+1)+1) (e q) a b)=0
  simp only [LTI.Chain.liftAlong, Matrix.of_apply, Equiv.symm_apply_apply,Fintype.sum_prod_type]
  have hsum : (∑ u' : d, ∑ v' : d, ∑ y : Word d (2*m+1),
      (if (u,v)=(u',v') then H x y else 0) *
        wordTensor A (2*(m+1)+1) (e ((u',v'),y)) a b) =
      ∑ y : Word d (2*m+1), H x y * ((A u * wordTensor A (2*m+1) y)*A v) a b := by
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single v]
      · simp only [if_true]
        apply Finset.sum_congr rfl
        intro y _
        change H x y * wordTensor A (2*(m+1)+1) (centerEquiv m ((u,v),y)) a b = _
        rw [centerWordTensor]
      · intro v' _ hv'
        simp [Prod.mk.injEq,Ne.symm hv']
      · simp
    · intro u' _ hu'
      simp [Prod.mk.injEq,Ne.symm hu']
    · simp
  rw [hsum]
  exact contextAnnihilation H (wordTensor A (2*m+1)) hz (A u) (A v) x a b

theorem centeredLiftAnnihilates (A : Tensor d D) (m N : ℕ) (hm : m ≤ N)
    (H : Op d (2*m+1)) (hz : Annihilates H (wordTensor A (2*m+1))) :
    Annihilates (centeredLift m H N) (wordTensor A (2*N+1)) := by
  induction N with
  | zero =>
    have he : m=0 := by omega
    subst m
    rw [LTI.Chain.centeredLiftTop]
    exact hz
  | succ N ih =>
    by_cases he : m=N+1
    · subst m
      rw [LTI.Chain.centeredLiftTop]
      exact hz
    · simp only [centeredLift,dite_eq_right (show N+1≠m by omega)]
      exact centerLiftAnnihilates A N _ (ih (by omega))

theorem centeredLiftPositive (m N : ℕ) (hm : m ≤ N) (H : Op d (2*m+1))
    (hH : H.PosSemidef) : (centeredLift m H N).PosSemidef := by
  induction N with
  | zero =>
    have he : m=0 := by omega
    subst m
    rw [LTI.Chain.centeredLiftTop]
    exact hH
  | succ N ih =>
    by_cases he : m=N+1
    · subst m
      rw [LTI.Chain.centeredLiftTop]
      exact hH
    · simp only [centeredLift,dite_eq_right (show N+1≠m by omega)]
      exact LTI.ParentWindowGap.liftPositive (centerEquiv N) _ (ih (by omega))

theorem liftAlongOne {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] (e : X × Y ≃ Z) :
    LTI.Chain.liftAlong e (1 : Matrix Y Y ℂ) = (1 : Matrix Z Z ℂ) := by
  ext x y
  obtain ⟨⟨a,p⟩,rfl⟩ := e.surjective x
  obtain ⟨⟨b,q⟩,rfl⟩ := e.surjective y
  simp only [LTI.Chain.liftAlong, Matrix.of_apply, Equiv.symm_apply_apply, Matrix.one_apply,
    e.injective.eq_iff,Prod.mk.injEq]
  by_cases h : a=b <;> by_cases h' : p=q <;> simp [h,h']

theorem liftAlongSub {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] (e : X × Y ≃ Z) (A B : Matrix Y Y ℂ) :
    LTI.Chain.liftAlong e (A-B) = LTI.Chain.liftAlong e A - LTI.Chain.liftAlong e B := by
  ext x y
  by_cases h : (e.symm x).1=(e.symm y).1 <;> simp [LTI.Chain.liftAlong,h]

theorem centeredLiftComplement (m N : ℕ) (hm : m ≤ N) (H : Op d (2*m+1)) :
    centeredLift m (1-H) N = 1-centeredLift m H N := by
  induction N with
  | zero =>
    have he : m=0 := by omega
    subst m
    rw [LTI.Chain.centeredLiftTop,LTI.Chain.centeredLiftTop]
  | succ N ih =>
    by_cases he : m=N+1
    · subst m
      rw [LTI.Chain.centeredLiftTop,LTI.Chain.centeredLiftTop]
    · simp only [centeredLift,dite_eq_right (show N+1≠m by omega)]
      rw [ih (by omega)]
      unfold centerLift
      rw [liftAlongSub,liftAlongOne]

theorem centeredLiftContraction (m N : ℕ) (hm : m ≤ N) (H : Op d (2*m+1))
    (hH : (1-H).PosSemidef) : (1-centeredLift m H N).PosSemidef := by
  rw [← centeredLiftComplement m N hm H]
  exact centeredLiftPositive m N hm _ hH

theorem projectionKills {n : ℕ} (A : Tensor d D) (H P : Op d n)
    (G : Matrix (Pair D) (Word d n) ℂ)
    (hP : P.IsHermitian) (hH : H.IsHermitian) (hPG : blockMatrix (wordTensor A n)*G=P)
    (hz : Annihilates H (wordTensor A n)) : H*P=0 ∧ P*H=0 := by
  have he := LTI.BondContext.annihilatesBlock H (wordTensor A n) hz
  have hHP : H*P=0 := by rw [← hPG,← Matrix.mul_assoc,he,Matrix.zero_mul]
  refine ⟨hHP,?_⟩
  have h := congrArg Matrix.conjTranspose hHP
  simpa only [Matrix.conjTranspose_mul,hP.eq,hH.eq,Matrix.conjTranspose_zero] using h

theorem parentComplementAnnihilates {n : ℕ} (A : Tensor d D) (P : Op d n)
    (hPW : P*blockMatrix (wordTensor A n)=blockMatrix (wordTensor A n)) :
    Annihilates (1-P) (wordTensor A n) := by
  have hz : (1-P)*blockMatrix (wordTensor A n)=0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,hPW,sub_self]
  intro p a b
  have h := congrArg (fun M : Matrix (Word d n) (Pair D) ℂ => M p (a,b)) hz
  exact h

theorem centeredProjectionFamily (A : Tensor d D) (h : Matrix (d × d) (d × d) ℂ)
    (hh : Annihilates h (fun x : d × d => A x.1*A x.2))
    (hbond : ∀ n j, j+1 < n → (bond h n j).PosSemidef)
    (k : ℕ) (hinj : ∀ L ≥ k, Function.Injective (blockMatrix (wordTensor A (2*L+1))).mulVecLin) :
    ∃ (P : (L : ℕ) → Op d (2*L+1))
      (G : (L : ℕ) → Matrix (Pair D) (Word d (2*L+1)) ℂ),
      (∀ L, (P L).IsHermitian) ∧ (∀ L, P L*P L=P L) ∧
      (∀ L ≥ k, blockMatrix (wordTensor A (2*L+1))*G L=P L ∧
        P L*blockMatrix (wordTensor A (2*L+1))=blockMatrix (wordTensor A (2*L+1))) ∧
      (∀ L i j, i ≤ L → j+1 < 2*i+1 →
        P L*centeredLift i (bond h (2*i+1) j) L=0 ∧ centeredLift i (bond h (2*i+1) j) L*P L=0) ∧
      (∀ L, k ≤ L → P L*centeredLift k (1-P k) L=0 ∧ centeredLift k (1-P k) L*P L=0) ∧
      (∀ L, k ≤ L → (1-centeredLift k (1-P k) L).PosSemidef) := by
  classical
  have hchoose (L : ℕ) : ∃ (P : Op d (2*L+1)) (G : Matrix (Pair D) (Word d (2*L+1)) ℂ),
      P.IsHermitian ∧ P*P=P ∧ (k ≤ L →
      blockMatrix (wordTensor A (2*L+1))*G=P ∧
      P*blockMatrix (wordTensor A (2*L+1))=blockMatrix (wordTensor A (2*L+1))) ∧
      (L < k → P=0) := by
    by_cases hk : k ≤ L
    · obtain ⟨a,ha,hb⟩ := LTI.InjectiveGram.injectiveMassLower _ (hinj L hk)
      obtain ⟨G,P,hGW,hPG,hP,hPP,hPW,_,_⟩ := LTI.BlockProjection.blockProjection _ a ha hb
      exact ⟨P,G,hP,hPP,fun _ => ⟨hPG,hPW⟩,fun hc => (not_lt_of_ge hk hc).elim⟩
    · exact ⟨0,0,by simp [Matrix.IsHermitian],by simp,fun hc => (hk hc).elim,fun _ => rfl⟩
  choose P G hP hPP hPG hsmall using hchoose
  refine ⟨P,G,hP,hPP,hPG,?_,?_,?_⟩
  · intro L i j hi hj
    by_cases hk : k ≤ L
    · have hz := centeredLiftAnnihilates A i L hi _ (LTI.BondContext.wordBondAnnihilation A h hh (2*i+1) j hj)
      have hpsd := centeredLiftPositive i L hi _ (hbond _ _ hj)
      obtain ⟨h₁,h₂⟩ := projectionKills A _ (P L) (G L) (hP L) hpsd.isHermitian (hPG L hk).1 hz
      exact ⟨h₂,h₁⟩
    · rw [hsmall L (by omega),Matrix.zero_mul,Matrix.mul_zero]
      exact ⟨rfl,rfl⟩
  · intro L hk
    have hq := parentComplementAnnihilates A (P k) (hPG k le_rfl).2
    obtain ⟨hqH,hqI⟩ := LTI.FiniteParentGap.complementProjection (P k) (hP k) (hPP k)
    have hqP : (1-P k).PosSemidef := by
      have h := Matrix.posSemidef_conjTranspose_mul_self (1-P k)
      rwa [hqH.eq,hqI] at h
    have hQ := centeredLiftPositive k L hk _ hqP
    obtain ⟨h₁,h₂⟩ := projectionKills A _ (P L) (G L) (hP L) hQ.isHermitian (hPG L hk).1
      (centeredLiftAnnihilates A k L hk _ hq)
    exact ⟨h₂,h₁⟩
  · intro L hk
    apply centeredLiftContraction k L hk
    have h := Matrix.posSemidef_conjTranspose_mul_self (P k)
    rw [(hP k).eq,hPP k] at h
    simpa using h
end LTI.CenteredMPSSupport

#print axioms LTI.CenteredMPSSupport.centerWordTensor
#print axioms LTI.CenteredMPSSupport.centerLiftAnnihilates
#print axioms LTI.CenteredMPSSupport.centeredLiftAnnihilates
#print axioms LTI.CenteredMPSSupport.centeredLiftPositive
#print axioms LTI.CenteredMPSSupport.liftAlongOne
#print axioms LTI.CenteredMPSSupport.liftAlongSub
#print axioms LTI.CenteredMPSSupport.centeredLiftComplement
#print axioms LTI.CenteredMPSSupport.centeredLiftContraction
#print axioms LTI.CenteredMPSSupport.projectionKills
#print axioms LTI.CenteredMPSSupport.parentComplementAnnihilates
#print axioms LTI.CenteredMPSSupport.centeredProjectionFamily
