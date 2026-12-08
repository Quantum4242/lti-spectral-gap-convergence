import LTI.LocalEmbedding
import LTI.ExactSDP

/-! Lift the exact Eq. (9) certificate to an actual cyclic chain. -/
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.PeriodicSDPBridge
open LTI.PhysicalPeriodicBond (Config Mat localEmbed localEntry periodicBond)
open LTI.PeriodicRingIndex (window firstSites lastSites offsets windowFirst windowLast offsetOne offsetInjective offsetZero offsetDisjoint)
open LTI.Chain (Op Word bond)
variable {d : Type*} [Fintype d] [DecidableEq d]
set_option maxHeartbeats 1000000

theorem firstEmbed (n : ℕ) (Y : Op d n) :
    LTI.ParentHamiltonian.liftFirst Y=localEmbed (firstSites n) Y := by
  classical
  ext x y
  rw [localEntry]
  change (if x 0=y 0 then Y (Fin.tail x) (Fin.tail y) else 0) = _
  by_cases h : x 0=y 0
  · rw [if_pos h,if_pos ((firstOutside n x y).mpr h)]
    <;> rfl
  · rw [if_neg h,if_neg (fun h' => h ((firstOutside n x y).mp h'))]

theorem lastEmbed (n : ℕ) (Y : Op d n) :
    LTI.ParentHamiltonian.liftLast Y=localEmbed (lastSites n) Y := by
  classical
  ext x y
  rw [localEntry]
  change (if x (Fin.last n)=y (Fin.last n) then Y (Fin.init x) (Fin.init y) else 0) = _
  by_cases h : x (Fin.last n)=y (Fin.last n)
  · rw [if_pos h,if_pos ((lastOutside n x y).mpr h)]
    <;> rfl
  · rw [if_neg h,if_neg (fun h' => h ((lastOutside n x y).mp h'))]

variable (N : ℕ) [NeZero N]

theorem embedFirst (n : ℕ) (hn : n+1≤N) (i : ZMod N) (Y : Op d n) :
    localEmbed (window N (n+1) hn i) (LTI.ParentHamiltonian.liftFirst Y)=
      localEmbed (window N n (by omega) (i+1)) Y := by
  rw [firstEmbed,embedCompose,windowFirst]

theorem embedLast (n : ℕ) (hn : n+1≤N) (i : ZMod N) (Y : Op d n) :
    localEmbed (window N (n+1) hn i) (LTI.ParentHamiltonian.liftLast Y)=
      localEmbed (window N n (by omega) i) Y := by
  rw [lastEmbed,embedCompose,windowLast]

theorem exactSlackLift (h : Mat (d × d)) (n : ℕ) (hn : 3≤n) (hN : 2*n+1≤N)
    (ht : (1 : ZMod N)≠0) (i : ZMod N) (γ : ℝ) (Y : Op d n) :
    localEmbed (window N (n+1) (by omega) i) (LTI.ExactSDP.primalSlack h n γ Y)=
      LTI.PeriodicCertificate.localSquare (periodicBond h 1 ht) (offsets N n) i -
      (γ : ℂ) • periodicBond h 1 ht i +
      localEmbed (window N n (by omega) (i+1)) Y - localEmbed (window N n (by omega) i) Y := by
  classical
  let e := window N (n+1) (by omega) i
  have hb (s : ℕ) (hs : s+1<n+1) :
      localEmbed e (bond h (n+1) s)=periodicBond h 1 ht (i+(s : ZMod N)) :=
    embedBond N h (n+1) s (by omega) hs ht i
  have h0 : localEmbed e (bond h (n+1) 0)=periodicBond h 1 ht i := by
    simpa using hb 0 (by omega)
  have hsum : localEmbed e (∑ s ∈ Finset.Icc 1 (n-2),
      (bond h (n+1) 0*bond h (n+1) s+bond h (n+1) s*bond h (n+1) 0)) =
      ∑ s ∈ offsets N n, (periodicBond h 1 ht i*periodicBond h 1 ht (i+s)+
        periodicBond h 1 ht (i+s)*periodicBond h 1 ht i) := by
    rw [embedSum]
    unfold offsets
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro s hs
      have hs' := (Finset.mem_Icc.mp hs).2
      rw [embedAdd,LTI.PhysicalPeriodicBond.localMul,LTI.PhysicalPeriodicBond.localMul,h0,hb s (by omega)]
    · intro a ha b hb he
      exact offsetInjective N n (by omega) ha hb he
  unfold LTI.ExactSDP.primalSlack LTI.ExactSDP.objective LTI.PeriodicCertificate.localSquare
  change localEmbed e _ = _
  rw [embedSub,embedAdd,embedSub,embedScale,embedAdd,LTI.PhysicalPeriodicBond.localMul,h0,hsum]
  change _ + localEmbed (window N (n+1) (by omega) i) (LTI.ParentHamiltonian.liftFirst Y) - _ = _
  rw [embedFirst,embedLast]

theorem actualPeriodicSoundness (h : Mat (d × d)) (hp : h.PosSemidef)
    (n : ℕ) (hn : 3≤n) (hN : 2*n+1≤N) (ht : (1 : ZMod N)≠0)
    (γ : ℝ) (hg : LTI.ExactSDP.PrimalFeasible h n γ)
    (lam : ℝ) (hlam : 0<lam) (v : Config (ZMod N) d → ℂ) (hv : v≠0)
    (he : (LTI.PeriodicCertificate.total (periodicBond h 1 ht)).mulVec v=(lam : ℂ) • v) :
    γ≤lam := by
  obtain ⟨Y,_,hY⟩ := hg
  let CY : ZMod N → Mat (Config (ZMod N) d) := fun i => localEmbed (window N n (by omega) i) Y
  have hlocal (i : ZMod N) :
      (LTI.PeriodicCertificate.localSquare (periodicBond h 1 ht) (offsets N n) i-
        (γ : ℂ) • periodicBond h 1 ht i+CY (i+1)-CY i).PosSemidef := by
    have hh := LTI.PhysicalPeriodicBond.localPositive (window N (n+1) (by omega) i) _ hY
    rw [exactSlackLift N h n hn hN ht i γ Y] at hh
    exact hh
  have hcert := LTI.PhysicalPeriodicBond.physicalSquareCertificate h hp 1 ht (offsets N n)
    (offsetOne N n hn) (offsetZero N n (by omega)) (offsetDisjoint N n hN) CY γ hlocal
  exact LTI.PeriodicCertificate.certificateEigenvalue _ γ lam hlam v hv he hcert
end LTI.PeriodicSDPBridge

#print axioms LTI.PeriodicSDPBridge.firstEmbed
#print axioms LTI.PeriodicSDPBridge.lastEmbed
#print axioms LTI.PeriodicSDPBridge.embedFirst
#print axioms LTI.PeriodicSDPBridge.embedLast
#print axioms LTI.PeriodicSDPBridge.exactSlackLift
#print axioms LTI.PeriodicSDPBridge.actualPeriodicSoundness
