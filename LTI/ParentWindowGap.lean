import LTI.ParentHamiltonian
import LTI.RelativeSelection
import LTI.FiniteParentGap

/-! Actual finite parent window gap, positive local projector and exact LTI expectations. -/
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.ParentWindowGap
open LTI.Chain (Op Word liftAlong reduceAlong expectation expectationTrace traceFirst traceLast LocallyTI)
open LTI.ParentHamiltonian (liftFirst liftLast parentTerm parentHamiltonian)
open LTI.ParentWordSupport (WordSupport)
open LTI.Transfer (Tensor Pair block wordTensor)
variable {d D : Type*} [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
set_option maxHeartbeats 1000000

theorem liftAdjoint {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X]
    (e : X × Y ≃ Z) (H : Matrix Y Y ℂ) :
    (liftAlong e H).conjTranspose=liftAlong e H.conjTranspose := by
  ext x y
  change star (if (e.symm y).1=(e.symm x).1 then H (e.symm y).2 (e.symm x).2 else 0) =
    if (e.symm x).1=(e.symm y).1 then star (H (e.symm y).2 (e.symm x).2) else 0
  by_cases h : (e.symm x).1=(e.symm y).1
  · rw [if_pos h,if_pos h.symm]
  · rw [if_neg h,if_neg (Ne.symm h),star_zero]

theorem liftMul {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X]
    (e : X × Y ≃ Z) (H K : Matrix Y Y ℂ) :
    liftAlong e (H*K)=liftAlong e H*liftAlong e K := by
  classical
  ext x y
  obtain ⟨⟨a,p⟩,rfl⟩ := e.surjective x
  obtain ⟨⟨b,q⟩,rfl⟩ := e.surjective y
  change (if (e.symm (e (a,p))).1=(e.symm (e (b,q))).1 then
      (H*K) (e.symm (e (a,p))).2 (e.symm (e (b,q))).2 else 0) =
    ∑ z : Z, liftAlong e H (e (a,p)) z * liftAlong e K z (e (b,q))
  rw [← e.sum_comp (fun z : Z => liftAlong e H (e (a,p)) z * liftAlong e K z (e (b,q)))]
  simp only [liftAlong,Matrix.of_apply,Equiv.symm_apply_apply,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · by_cases h : a=b <;> simp [h,Matrix.mul_apply]
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

theorem liftPositive {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (e : X × Y ≃ Z) (H : Matrix Y Y ℂ) (hH : H.PosSemidef) :
    (liftAlong e H).PosSemidef := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hH.nonneg
  rw [Matrix.star_eq_conjTranspose] at hB
  rw [hB,liftMul,← liftAdjoint]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem parentTermPositive {k : ℕ} (q : Op d (k+1)) (hq : q.PosSemidef) (n j : ℕ) :
    (parentTerm q n j).PosSemidef := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => exact hq
    | succ j => exact Matrix.PosSemidef.zero
  | succ n ih =>
    cases j with
    | zero =>
      change (liftLast (parentTerm q n 0)).PosSemidef
      exact liftPositive (Fin.snocEquiv (fun _ : Fin (k+n+2) => d)) _ (ih 0)
    | succ j =>
      change (liftFirst (parentTerm q n j)).PosSemidef
      exact liftPositive (Fin.consEquiv (fun _ : Fin (k+n+2) => d)) _ (ih j)

theorem firstExpectation {n : ℕ} (ρ : Op d (n+1)) (H : Op d n) :
    expectation ρ (liftFirst H)=expectation (traceFirst ρ) H := by
  let e : d × Word d n ≃ Word d (n+1) := Fin.consEquiv (fun _ => d)
  have hred : reduceAlong e ρ=traceFirst ρ := by ext x y; rfl
  rw [expectationTrace,expectationTrace,← hred]
  exact congrArg Complex.re (LTI.Chain.liftAlongTrace e ρ H)

theorem lastExpectation {n : ℕ} (ρ : Op d (n+1)) (H : Op d n) :
    expectation ρ (liftLast H)=expectation (traceLast ρ) H := by
  let e : d × Word d n ≃ Word d (n+1) := Fin.snocEquiv (fun _ => d)
  have hred : reduceAlong e ρ=traceLast ρ := by ext x y; rfl
  rw [expectationTrace,expectationTrace,← hred]
  exact congrArg Complex.re (LTI.Chain.liftAlongTrace e ρ H)

theorem uniformParentValue {k : ℕ} (q : Op d (k+1)) (n : ℕ)
    (ρ : Op d (k+n+1)) (hρ : LocallyTI ρ) (j : ℕ) (hj : j ≤ n) :
    expectation ρ (parentTerm q n j)=expectation ρ (parentTerm q n 0) := by
  cases n with
  | zero =>
    have h : j=0 := by omega
    subst j
    rfl
  | succ n =>
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj' : j ≤ n := by omega
      calc
        _ = expectation (traceFirst ρ) (parentTerm q n j) := firstExpectation ρ _
        _ = expectation (traceLast ρ) (parentTerm q n j) := by
          rw [show traceFirst ρ=traceLast ρ from hρ]
        _ = expectation ρ (parentTerm q (n+1) j) := by
          rw [LTI.ParentHamiltonian.parentTermSnoc q n j hj',lastExpectation]
        _ = _ := ih (by omega)

theorem parentValueSum {k : ℕ} (q : Op d (k+1)) (n : ℕ)
    (ρ : Op d (k+n+1)) (hρ : LocallyTI ρ) :
    expectation ρ (parentHamiltonian q n)=(n+1 : ℝ)*expectation ρ (parentTerm q n 0) := by
  unfold parentHamiltonian
  rw [expectationTrace,Matrix.mul_sum,Matrix.trace_sum]
  change Complex.reLm (∑ j : Fin (n+1), Matrix.trace (ρ*parentTerm q n j.val)) = _
  rw [map_sum]
  change (∑ j : Fin (n+1), expectation ρ (parentTerm q n j.val)) = _
  calc
    _ = ∑ _j : Fin (n+1), expectation ρ (parentTerm q n 0) := by
      apply Finset.sum_congr rfl
      intro j _
      exact uniformParentValue q n ρ hρ j.val (by omega)
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]

theorem baseParentKernel {k : ℕ} (A : Tensor d D)
    (P : Op d (k+1)) (G : Matrix (Pair D) (Word d (k+1)) ℂ)
    (hPG : block (wordTensor A (k+1))*G=P)
    (hPW : P*block (wordTensor A (k+1))=block (wordTensor A (k+1)))
    (v : Word d (k+1) → ℂ) :
    (1-P).mulVec v=0 ↔ WordSupport A (k+1) v := by
  rw [← LTI.ParentWordSupport.projectionFixedIff A (k+1) P G hPG hPW v,
    Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero,eq_comm]

theorem complementPositive {n : ℕ} (P : Op d n) (hP : P.IsHermitian) (hPP : P*P=P) :
    (1-P).PosSemidef := by
  obtain ⟨hQ,hQQ⟩ := LTI.FiniteParentGap.complementProjection P hP hPP
  have h := Matrix.posSemidef_conjTranspose_mul_self (1-P)
  rwa [hQ.eq,hQQ] at h

theorem actualFiniteParentGap [Nonempty D] (A : Tensor d D) (k : ℕ) (hk : 0 < k)
    (hinj : ∀ m ≥ k, Function.Injective (block (wordTensor A m)).mulVecLin)
    (P0 : Op d (k+1)) (G0 : Matrix (Pair D) (Word d (k+1)) ℂ)
    (h0 : P0.IsHermitian) (h00 : P0*P0=P0)
    (hG0 : block (wordTensor A (k+1))*G0=P0)
    (hW0 : P0*block (wordTensor A (k+1))=block (wordTensor A (k+1))) (n : ℕ) :
    ∃ (P : Op d (k+n+1)) (G : Matrix (Pair D) (Word d (k+n+1)) ℂ) (g : ℝ),
      block (wordTensor A (k+n+1))*G=P ∧ P.IsHermitian ∧ P*P=P ∧
      P*block (wordTensor A (k+n+1))=block (wordTensor A (k+n+1)) ∧
      0 < g ∧ (g : ℂ) • (1-P) ≤ parentHamiltonian (1-P0) n := by
  let W := block (wordTensor A (k+n+1))
  have hW : Function.Injective W.mulVecLin := hinj _ (by omega)
  obtain ⟨a,ha,hlo⟩ := LTI.InjectiveGram.injectiveMassLower W hW
  obtain ⟨G,P,hGW,hPG,hP,hPP,hPW,_,_⟩ := LTI.BlockProjection.blockProjection W a ha hlo
  have hPHerm : P.IsHermitian := hP
  let H := parentHamiltonian (1-P0) n
  have hq := complementPositive P0 h0 h00
  have hpsd (j : Fin (n+1)) := parentTermPositive (1-P0) hq n j.val
  have hH : H.PosSemidef := Matrix.posSemidef_sum _ (fun j _ => hpsd j)
  have hker (v : Word d (k+n+1) → ℂ) : H.mulVec v=0 ↔ P.mulVec v=v := by
    rw [LTI.ParentWordSupport.projectionFixedIff A (k+n+1) P G hPG hPW v]
    exact LTI.ParentHamiltonian.parentHamiltonianKernel A hk hinj (1-P0)
      (baseParentKernel A P0 G0 hG0 hW0) n hpsd v
  have hHP : H*P=0 := by
    ext x y
    have hv : P.mulVec (fun z => P z y)=fun z => P z y := by
      funext z
      exact congrFun (congrFun hPP z) y
    have hz := congrFun ((hker _).mpr hv) x
    exact hz
  have hPH : P*H=0 := by
    have h := congrArg Matrix.conjTranspose hHP
    simpa only [Matrix.conjTranspose_mul,hH.isHermitian.eq,hPHerm.eq,Matrix.conjTranspose_zero] using h
  obtain ⟨g,hg,hgap⟩ := LTI.FiniteParentGap.finiteParentGap H P hH hPHerm hPP hHP hPH
    (fun v hz => (hker v).mp hz)
  exact ⟨P,G,g,hPG,hPHerm,hPP,hPW,hg,hgap⟩
end LTI.ParentWindowGap

#print axioms LTI.ParentWindowGap.liftAdjoint
#print axioms LTI.ParentWindowGap.liftMul
#print axioms LTI.ParentWindowGap.liftPositive
#print axioms LTI.ParentWindowGap.parentTermPositive
#print axioms LTI.ParentWindowGap.firstExpectation
#print axioms LTI.ParentWindowGap.lastExpectation
#print axioms LTI.ParentWindowGap.uniformParentValue
#print axioms LTI.ParentWindowGap.parentValueSum
#print axioms LTI.ParentWindowGap.baseParentKernel
#print axioms LTI.ParentWindowGap.complementPositive
#print axioms LTI.ParentWindowGap.actualFiniteParentGap
