import LTI.PeriodicSDPBridge
import LTI.RelativeSelection
import LTI.ParentWindowGap
import LTI.SewingEnergyAssembly

/-! Contiguous physical windows at arbitrary positions. Exact LTI
constraints make their expectations identical. Centered restrictions
are the same expectations, with no boundary translation assumption. -/
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.IntervalGeometry
open LTI.Chain (Word Op expectation traceFirst traceLast LocallyTI centeredRestriction centerTrace)
open LTI.PhysicalPeriodicBond (localEmbed localEntry)
open LTI.PeriodicRingIndex (firstSites lastSites)
open LTI.PeriodicSDPBridge (firstEmbed lastEmbed embedCompose)
variable {d : Type*} [Fintype d] [DecidableEq d]
set_option maxHeartbeats 2000000

def intervalSites (n l j : ℕ) (hj : j+l ≤ n) : Fin l ↪ Fin n where
  toFun i := ⟨j+i.val,by have := i.isLt; omega⟩
  inj' := by
    intro a b h
    apply Fin.ext
    have he := congrArg (fun x : Fin n => x.val) h
    change j+a.val=j+b.val at he
    omega

noncomputable def intervalLift (n l j : ℕ) (hj : j+l ≤ n) (A : Op d l) : Op d n :=
  localEmbed (intervalSites n l j hj) A

theorem intervalLastSites (n l j : ℕ) (hj : j+l ≤ n) :
    (intervalSites n l j hj).trans (lastSites n)=intervalSites (n+1) l j (by omega) := by
  ext a
  rfl

theorem intervalFirstSites (n l j : ℕ) (hj : j+l ≤ n) :
    (intervalSites n l j hj).trans (firstSites n)=intervalSites (n+1) l (j+1) (by omega) := by
  ext a
  change j+a.val+1=j+1+a.val
  omega

theorem intervalLastLift (n l j : ℕ) (hj : j+l ≤ n) (A : Op d l) :
    LTI.ParentHamiltonian.liftLast (intervalLift n l j hj A)=intervalLift (n+1) l j (by omega) A := by
  unfold intervalLift
  rw [lastEmbed,embedCompose,intervalLastSites]

theorem intervalFirstLift (n l j : ℕ) (hj : j+l ≤ n) (A : Op d l) :
    LTI.ParentHamiltonian.liftFirst (intervalLift n l j hj A)=intervalLift (n+1) l (j+1) (by omega) A := by
  unfold intervalLift
  rw [firstEmbed,embedCompose,intervalFirstSites]

theorem intervalWhole (l : ℕ) (A : Op d l) : intervalLift l l 0 (by omega) A=A := by
  classical
  ext x y
  unfold intervalLift
  rw [localEntry]
  have hs : intervalSites l l 0 (by omega) = Function.Embedding.refl (Fin l) := by
    ext i
    change 0+i.val=i.val
    omega
  rw [hs]
  have ho : ∀ i : Fin l, i ∉ Set.range (Function.Embedding.refl (Fin l)) → x i=y i := by
    intro i hi
    exact (hi ⟨i,rfl⟩).elim
  rw [if_pos ho]
  rfl

theorem intervalTraceLast (n l j : ℕ) (hj : j+l ≤ n)
    (rho : Op d (n+1)) (A : Op d l) :
    expectation rho (intervalLift (n+1) l j (by omega) A)=
      expectation (traceLast rho) (intervalLift n l j hj A) := by
  rw [← intervalLastLift n l j hj A,LTI.ParentWindowGap.lastExpectation]

theorem intervalTraceFirst (n l j : ℕ) (hj : j+l ≤ n)
    (rho : Op d (n+1)) (A : Op d l) :
    expectation rho (intervalLift (n+1) l (j+1) (by omega) A)=
      expectation (traceFirst rho) (intervalLift n l j hj A) := by
  rw [← intervalFirstLift n l j hj A,LTI.ParentWindowGap.firstExpectation]

theorem intervalShift (n l j : ℕ) (hj : j+l ≤ n)
    (rho : Op d (n+1)) (hti : LocallyTI rho) (A : Op d l) :
    expectation rho (intervalLift (n+1) l (j+1) (by omega) A)=
      expectation rho (intervalLift (n+1) l j (by omega) A) := by
  rw [intervalTraceFirst n l j hj rho A,show traceFirst rho=traceLast rho from hti,
    ← intervalTraceLast n l j hj rho A]

theorem intervalUniform (n l j : ℕ) (hj : j+l ≤ n+1)
    (rho : Op d (n+1)) (hti : LocallyTI rho) (A : Op d l) :
    expectation rho (intervalLift (n+1) l j hj A)=
      expectation rho (intervalLift (n+1) l 0 (by omega) A) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [intervalShift n l j (by omega) rho hti A]
    exact ih (by omega)

theorem centeredIntervalValue (N m : ℕ) (hm : m ≤ N)
    (rho : Op d (2*N+1)) (A : Op d (2*m+1)) :
    expectation (centeredRestriction N rho m) A =
      expectation rho (intervalLift (2*N+1) (2*m+1) (N-m) (by omega) A) := by
  induction N generalizing m with
  | zero =>
    have he : m=0 := by omega
    subst m
    rw [LTI.Chain.centeredRestrictionTop]
    simpa only [Nat.sub_self] using (congrArg (expectation rho) (intervalWhole 1 A)).symm
  | succ N ih =>
    by_cases he : m=N+1
    · subst m
      rw [LTI.Chain.centeredRestrictionTop]
      calc
        expectation rho A = expectation rho (intervalLift (2*(N+1)+1) (2*(N+1)+1) 0 (by omega) A) :=
          (congrArg (expectation rho) (intervalWhole (2*(N+1)+1) A)).symm
        _ = _ := by
          congr 1
          unfold intervalLift
          congr 1
          ext a
          change 0+a.val=(N+1-(N+1))+a.val
          omega
    · have hle : m ≤ N := by omega
      rw [LTI.Chain.centeredRestrictionBelow N m rho hle,ih m hle (centerTrace N rho) A]
      rw [LTI.RelativeSelection.centerTraceTwo]
      rw [← intervalTraceLast (2*N+1) (2*m+1) (N-m) (by omega) (traceFirst rho) A]
      rw [← intervalTraceFirst (2*N+2) (2*m+1) (N-m) (by omega) rho A]
      have hidx : N+1-m=(N-m)+1 := by omega
      congr 1
      unfold intervalLift
      congr 1
      ext a
      change (N-m)+1+a.val=(N+1-m)+a.val
      omega

theorem allWindowValues (N m j : ℕ) (hm : m ≤ N) (hj : j+(2*m+1) ≤ 2*N+1)
    (rho : Op d (2*N+1)) (hti : LocallyTI rho) (A : Op d (2*m+1)) :
    expectation rho (intervalLift (2*N+1) (2*m+1) j hj A)=
      expectation (centeredRestriction N rho m) A := by
  rw [centeredIntervalValue N m hm rho A,intervalUniform (2*N) (2*m+1) j hj rho hti A,
    intervalUniform (2*N) (2*m+1) (N-m) (by omega) rho hti A]

theorem twoEndDefects (N m j k : ℕ) (hm : m ≤ N)
    (hj : j+(2*m+1) ≤ 2*N+1) (hk : k+(2*m+1) ≤ 2*N+1)
    (rho : Op d (2*N+1)) (hti : LocallyTI rho) (A : Op d (2*m+1))
    (E C : ℝ) (hrel : expectation (centeredRestriction N rho m) A ≤ C*E) :
    expectation rho (intervalLift (2*N+1) (2*m+1) j hj A +
      intervalLift (2*N+1) (2*m+1) k hk A) ≤ 2*C*E := by
  change LTI.Kraus.energy rho _ ≤ _
  rw [LTI.SewingEnergyAssembly.energyAdd]
  change expectation rho _ + expectation rho _ ≤ _
  rw [allWindowValues N m j hm hj rho hti A,allWindowValues N m k hm hk rho hti A]
  linarith
end LTI.IntervalGeometry

#print axioms LTI.IntervalGeometry.intervalLastSites
#print axioms LTI.IntervalGeometry.intervalFirstSites
#print axioms LTI.IntervalGeometry.intervalLastLift
#print axioms LTI.IntervalGeometry.intervalFirstLift
#print axioms LTI.IntervalGeometry.intervalWhole
#print axioms LTI.IntervalGeometry.intervalTraceLast
#print axioms LTI.IntervalGeometry.intervalTraceFirst
#print axioms LTI.IntervalGeometry.intervalShift
#print axioms LTI.IntervalGeometry.intervalUniform
#print axioms LTI.IntervalGeometry.centeredIntervalValue
#print axioms LTI.IntervalGeometry.allWindowValues
#print axioms LTI.IntervalGeometry.twoEndDefects
