import LTI.SDPStrongDual
import LTI.PhysicalLTIMoments
import LTI.PeriodicSDPBridge

/-! Actual primal optimum and soundness for every nonzero positive
interaction with h² ≤ h, at the original cutoff. -/
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.ActualSDP
open LTI.Chain (Op Word bond expectation)
open LTI.ExactSDP (DualFeasible PrimalFeasible primalValue dualValue objective)
open LTI.PhysicalPeriodicBond (Config Mat localEmbed splitSites Outside boolConfig)
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
set_option maxHeartbeats 2000000

theorem localEmbedFaithful {A G : Type*} [Fintype A] [Fintype G] [DecidableEq A] [DecidableEq G]
    (e : A ↪ G) (H : Mat (Config A d)) (hz : localEmbed e H=0) : H=0 := by
  classical
  let u : Config (Outside e) d := fun _ => Classical.choice inferInstance
  ext x y
  let E := splitSites (d := d) e
  have h := congrArg (fun M : Mat (Config G d) => M (E.symm (u,x)) (E.symm (u,y))) hz
  rw [LTI.PhysicalPeriodicBond.embedAsTensor] at h
  change LTI.MPS.tensorBlock (1 : Mat (Config (Outside e) d)) H
    (E (E.symm (u,x))) (E (E.symm (u,y))) = 0 at h
  simpa only [Equiv.apply_symm_apply,LTI.MPS.tensorBlock,Matrix.of_apply,Matrix.one_apply_eq,one_mul,Matrix.zero_apply] using h

theorem bondNonzero (h : Mat (d × d)) (hh : h≠0) (n j : ℕ) (hj : j+1<n) :
    bond h n j ≠ 0 := by
  intro hz
  rw [LTI.PeriodicSDPBridge.openBondEmbed h n j hj] at hz
  have hs := localEmbedFaithful (LTI.PeriodicSDPBridge.openPair n j hj) _ hz
  apply hh
  ext x y
  obtain ⟨u,rfl⟩ := (boolConfig (d := d)).surjective x
  obtain ⟨v,rfl⟩ := (boolConfig (d := d)).surjective y
  exact congrArg (fun M : Mat (Config Bool d) => M u v) hs

theorem positiveDualExists (h : Mat (d × d)) (hp : h.PosSemidef) (hh : h≠0)
    (n : ℕ) (hn : 1≤n) : ∃ rho : Op d (n+1), DualFeasible h n rho ∧ rho.PosDef := by
  apply LTI.ExactSDP.identityDual
  exact LTI.PerronCompact.psdTracePositive _
    (LTI.PhysicalLTIMoments.physicalBondPSD h hp (n+1) 0 (by omega))
    (bondNonzero h hh (n+1) 0 (by omega))

theorem objectiveHermitian (h : Mat (d × d)) (hp : h.PosSemidef)
    (n : ℕ) (hn : 3≤n) : (objective h n).IsHermitian := by
  let H : ℕ → Op d (n+1) := bond h (n+1)
  have h0 : (H 0).IsHermitian :=
    (LTI.PhysicalLTIMoments.physicalBondPSD h hp (n+1) 0 (by omega)).isHermitian
  have hsum : (∑ s ∈ Finset.Icc 1 (n-2), (H 0*H s+H s*H 0)).IsHermitian := by
    have hpair (s : ℕ) (hs : s ∈ Finset.Icc 1 (n-2)) :
        (H 0*H s+H s*H 0).IsHermitian := by
      have hs' := (Finset.mem_Icc.mp hs).2
      have hS : (H s).IsHermitian :=
        (LTI.PhysicalLTIMoments.physicalBondPSD h hp (n+1) s (by omega)).isHermitian
      change (H 0*H s+H s*H 0).conjTranspose=_
      rw [Matrix.conjTranspose_add,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,h0.eq,hS.eq]
      exact add_comm _ _
    change (∑ s ∈ Finset.Icc 1 (n-2), (H 0*H s+H s*H 0)).conjTranspose=_
    rw [Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro s hs
    exact (hpair s hs).eq
  change (H 0*H 0+∑ s ∈ Finset.Icc 1 (n-2), (H 0*H s+H s*H 0)).IsHermitian
  have hsq : (H 0*H 0).IsHermitian := by
    change (H 0*H 0).conjTranspose=_
    rw [Matrix.conjTranspose_mul,h0.eq]
  exact hsq.add hsum

theorem actualStrongDuality (h : Mat (d × d)) (hp : h.PosSemidef) (hh : h≠0)
    (hcap : h*h≤h) (n : ℕ) (hn : 3≤n) :
    primalValue h n=dualValue h n ∧ PrimalFeasible h n (dualValue h n) := by
  obtain ⟨rho,hrho,_⟩ := positiveDualExists h hp hh n (by omega)
  exact LTI.SDPStrongDual.strongDuality h n
    (LTI.PhysicalLTIMoments.physicalBondPSD h hp (n+1) 0 (by omega))
    (objectiveHermitian h hp n hn) rho hrho
    (LTI.PhysicalLTIMoments.actualDualBounded h hp hcap n hn)

theorem optimalPeriodicSoundness (h : Mat (d × d)) (hp : h.PosSemidef) (hh : h≠0)
    (hcap : h*h≤h) (n N : ℕ) [NeZero N] (hn : 3≤n) (hN : 2*n+1≤N)
    (ht : (1 : ZMod N)≠0) (lam : ℝ) (hlam : 0<lam) (v : Config (ZMod N) d → ℂ) (hv : v≠0)
    (he : (LTI.PeriodicCertificate.total (LTI.PhysicalPeriodicBond.periodicBond h 1 ht)).mulVec v=(lam : ℂ) • v) :
    primalValue h n≤lam := by
  obtain ⟨heq,hcert⟩ := actualStrongDuality h hp hh hcap n hn
  rw [heq]
  exact LTI.PeriodicSDPBridge.actualPeriodicSoundness N h hp n hn hN ht _ hcert lam hlam v hv he

end LTI.ActualSDP

#print axioms LTI.ActualSDP.localEmbedFaithful
#print axioms LTI.ActualSDP.bondNonzero
#print axioms LTI.ActualSDP.positiveDualExists
#print axioms LTI.ActualSDP.objectiveHermitian
#print axioms LTI.ActualSDP.actualStrongDuality
#print axioms LTI.ActualSDP.optimalPeriodicSoundness
