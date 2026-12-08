import LTI.RingHamiltonianGeometry
import LTI.PeriodicMarginal
import LTI.PeriodicRayleigh
import LTI.BondContext

/-! Periodic trace MPS on actual cyclic configurations. -/
open Filter
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.PeriodicTraceGround
open LTI.Transfer (Tensor wordTensor)
open LTI.Chain (Word Op bond)
open LTI.RingHamiltonianGeometry (siteChart wordChart fullWindowReindex)
open LTI.PhysicalPeriodicBond (Config Mat periodicBond)
open LTI.MPS (squaredMass Annihilates)
variable {d D : Type*} [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
set_option maxHeartbeats 3000000
section Rotation
variable (n : ℕ) [NeZero (n+1)]

theorem chartTail (x : Config (ZMod (n+1)) d) (i : ZMod (n+1)) (a : Fin n) :
    wordChart (n+1) (i+1) x a.castSucc = wordChart (n+1) i x a.succ := by
  change x ((i+1)+(a.val : ZMod (n+1))) = x (i+((a.val+1 : ℕ) : ZMod (n+1)))
  push_cast
  congr 1
  abel

theorem chartLast (x : Config (ZMod (n+1)) d) (i : ZMod (n+1)) :
    wordChart (n+1) (i+1) x (Fin.last n) = wordChart (n+1) i x 0 := by
  change x ((i+1)+(n : ZMod (n+1))) = x (i+0)
  have h : (1 : ZMod (n+1))+(n : ZMod (n+1))=0 := by
    rw [← Nat.cast_one, ← Nat.cast_add]
    simpa only [Nat.add_comm 1 n] using (ZMod.natCast_self (n+1))
  rw [add_assoc,h]

theorem chartRotate (x : Config (ZMod (n+1)) d) (i : ZMod (n+1)) :
    wordChart (n+1) (i+1) x =
      Fin.snoc (Fin.tail (wordChart (n+1) i x)) (wordChart (n+1) i x 0) := by
  funext a
  refine Fin.lastCases ?_ (fun j => ?_) a
  · rw [Fin.snoc_last]
    exact chartLast n x i
  · rw [Fin.snoc_castSucc]
    exact chartTail n x i j

def traceAt (A : Tensor d D) (i : ZMod (n+1)) (x : Config (ZMod (n+1)) d) : ℂ :=
  Matrix.trace (wordTensor A (n+1) (wordChart (n+1) i x))

theorem traceAtStep (A : Tensor d D) (i : ZMod (n+1)) (x : Config (ZMod (n+1)) d) :
    traceAt n A (i+1) x=traceAt n A i x := by
  unfold traceAt
  rw [chartRotate n x i,LTI.BondContext.wordTensorSnoc]
  have h := LTI.Transfer.wordTensorCons A n (wordChart (n+1) i x 0)
    (Fin.tail (wordChart (n+1) i x))
  rw [Fin.cons_self_tail] at h
  rw [h,Matrix.trace_mul_comm]

theorem traceAtNat (A : Tensor d D) (j : ℕ) (x : Config (ZMod (n+1)) d) :
    traceAt n A (j : ZMod (n+1)) x=traceAt n A 0 x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.cast_succ,traceAtStep,ih]

theorem traceAtIndependent (A : Tensor d D) (i : ZMod (n+1)) (x : Config (ZMod (n+1)) d) :
    traceAt n A i x=traceAt n A 0 x := by
  simpa only [ZMod.natCast_zmod_val] using traceAtNat n A i.val x

noncomputable def traceVector (A : Tensor d D) : Config (ZMod (n+1)) d → ℂ := traceAt n A 0

theorem traceVectorInChart (A : Tensor d D) (i : ZMod (n+1)) (x : Config (ZMod (n+1)) d) :
    traceVector n A x=Matrix.trace (wordTensor A (n+1) (wordChart (n+1) i x)) :=
  (traceAtIndependent n A i x).symm
end Rotation

theorem openTraceKilled (A : Tensor d D) (h : Mat (d × d))
    (hh : Annihilates h (fun x : d × d => A x.1*A x.2))
    (N j : ℕ) (hj : j+1<N) :
    (bond h N j).mulVec (fun x => Matrix.trace (wordTensor A N x))=0 := by
  funext x
  change (∑ y : Word d N, bond h N j x y * ∑ a : D, wordTensor A N y a a)=0
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero (fun a _ => LTI.BondContext.wordBondAnnihilation A h hh N j hj x a a)

theorem reindexAction {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (H : Matrix Y Y ℂ) (v : Y → ℂ) (x : X) :
    (H.submatrix e e).mulVec (v ∘ e) x = H.mulVec v (e x) := by
  change (∑ y : X, H (e x) (e y)*v (e y)) = ∑ y : Y, H (e x) y*v y
  exact e.sum_comp (fun y : Y => H (e x) y*v y)

theorem periodicTraceBondKilled (A : Tensor d D) (h : Mat (d × d))
    (hh : Annihilates h (fun x : d × d => A x.1*A x.2))
    (n : ℕ) [NeZero (n+1)] (hn : 1 ≤ n)
    (ht : (1 : ZMod (n+1)) ≠ 0) (i : ZMod (n+1)) :
    (periodicBond h 1 ht i).mulVec (traceVector n A)=0 := by
  have he := LTI.PeriodicSDPBridge.embedBond (n+1) h (n+1) 0 le_rfl (by omega) ht i
  rw [fullWindowReindex] at he
  simp only [Nat.cast_zero,add_zero] at he
  rw [← he]
  have hv : traceVector n A=(fun w => Matrix.trace (wordTensor A (n+1) w)) ∘ wordChart (n+1) i := by
    funext x
    exact traceVectorInChart n A i x
  rw [hv]
  funext x
  rw [reindexAction,openTraceKilled A h hh (n+1) 0 (by omega)]
  rfl

theorem periodicTraceGround (A : Tensor d D) (h : Mat (d × d))
    (hh : Annihilates h (fun x : d × d => A x.1*A x.2))
    (n : ℕ) [NeZero (n+1)] (hn : 1 ≤ n) (ht : (1 : ZMod (n+1)) ≠ 0) :
    (LTI.PeriodicCertificate.total (periodicBond h 1 ht)).mulVec (traceVector n A)=0 := by
  unfold LTI.PeriodicCertificate.total
  funext x
  change (∑ y : Config (ZMod (n+1)) d, (∑ i : ZMod (n+1), periodicBond h 1 ht i x y)*traceVector n A y)=0
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  exact congrFun (periodicTraceBondKilled A h hh n hn ht i) x

theorem traceVectorMass (A : Tensor d D) (n : ℕ) [NeZero (n+1)] :
    squaredMass (traceVector n A) =
      ∑ w : Word d (n+1), ‖Matrix.trace (wordTensor A (n+1) w)‖^2 := by
  unfold squaredMass
  exact (wordChart (n+1) (0 : ZMod (n+1))).sum_comp
    (fun w => ‖Matrix.trace (wordTensor A (n+1) w)‖^2)

theorem traceMassTransfer (A : Tensor d D) (N : ℕ) :
    (∑ w : Word d N, ‖Matrix.trace (wordTensor A N w)‖^2) =
      (Matrix.trace ((LTI.Transfer.transfer A)^N)).re := by
  rw [← LTI.Transfer.transferWordPower A,LTI.PeriodicMarginal.transferTrace]
  change _ = Complex.reLm _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [Complex.mul_re]

theorem periodicTraceNonzeroEventually (A : Tensor d D)
    (G : Matrix (D × D) (D × D) ℂ) (hG : Tendsto (fun N : ℕ => (LTI.Transfer.transfer A)^N) atTop (𝓝 G))
    (htr : Matrix.trace G=1) :
    ∃ N0 : ℕ, ∀ n ≥ N0, ∀ hN : NeZero (n+1), letI := hN; traceVector n A ≠ 0 := by
  have ht := (LTI.PerronCompact.traceContinuous.tendsto G).comp hG
  have hreal := (Complex.continuous_re.tendsto (Matrix.trace G)).comp ht
  rw [htr,Complex.one_re] at hreal
  have he : ∀ᶠ N : ℕ in atTop, (1/2 : ℝ)<(Matrix.trace ((LTI.Transfer.transfer A)^N)).re :=
    hreal.eventually (lt_mem_nhds (by norm_num : (1/2 : ℝ)<1))
  obtain ⟨N0,hN0⟩ := eventually_atTop.mp he
  refine ⟨N0,?_⟩
  intro n hn hN
  letI := hN
  intro hz
  have hm := traceVectorMass A n
  rw [hz] at hm
  simp only [squaredMass,Pi.zero_apply,norm_zero,zero_pow (by norm_num : 2 ≠ 0),Finset.sum_const_zero] at hm
  rw [traceMassTransfer] at hm
  have h := hN0 (n+1) (by omega)
  linarith
end LTI.PeriodicTraceGround

#print axioms LTI.PeriodicTraceGround.chartTail
#print axioms LTI.PeriodicTraceGround.chartLast
#print axioms LTI.PeriodicTraceGround.chartRotate
#print axioms LTI.PeriodicTraceGround.traceAtStep
#print axioms LTI.PeriodicTraceGround.traceAtNat
#print axioms LTI.PeriodicTraceGround.traceAtIndependent
#print axioms LTI.PeriodicTraceGround.traceVectorInChart
#print axioms LTI.PeriodicTraceGround.openTraceKilled
#print axioms LTI.PeriodicTraceGround.reindexAction
#print axioms LTI.PeriodicTraceGround.periodicTraceBondKilled
#print axioms LTI.PeriodicTraceGround.periodicTraceGround
#print axioms LTI.PeriodicTraceGround.traceVectorMass
#print axioms LTI.PeriodicTraceGround.traceMassTransfer
#print axioms LTI.PeriodicTraceGround.periodicTraceNonzeroEventually
