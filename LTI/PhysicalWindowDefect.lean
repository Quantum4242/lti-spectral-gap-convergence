import LTI.FixedWindowCoordinates
import LTI.AllLengthRelative

/-! The bootstrap uses parent-normalized (not h-normalized) densities. -/
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.PhysicalWindowDefect
open LTI.Chain (Op Word expectation centeredRestriction LocallyTI)
open LTI.IntervalGeometry (intervalLift intervalSites allWindowValues)
open LTI.ParentHamiltonian (parentHamiltonian parentTerm)
open LTI.Kraus (energy energyMono energyScale)
open LTI.SeamDecomposition (wordCast intervalLengthCast)
open LTI.FixedWindowCoordinates (oldOdd innerWord)
open LTI.SewnEndpointGeometry (endWord)
open LTI.SewnWordGeometry (joinWord)
open LTI.SewingParentSupport (goodProjection goodInverse)
open LTI.Transfer (Tensor wordTensor Pair)
open LTI.MPS (blockMatrix)
variable {d D : Type*} [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
set_option maxHeartbeats 6000000

theorem parentWindowExact (k N t j : ℕ) (hk : k ≤ N)
    (hj : j+(2*k+t+1) ≤ 2*N+1) (q : Op d (2*k+1))
    (rho : Op d (2*N+1)) (hti : LocallyTI rho) :
    expectation rho (intervalLift (2*N+1) (2*k+t+1) j hj (parentHamiltonian q t)) =
      (t+1 : ℝ)*expectation (centeredRestriction N rho k) q := by
  have he : intervalLift (2*N+1) (2*k+t+1) j hj (parentHamiltonian q t)=
      ∑ i : Fin (t+1), intervalLift (2*N+1) (2*k+t+1) j hj (parentTerm q t i.val) := by
    unfold parentHamiltonian intervalLift
    exact LTI.PeriodicSDPBridge.embedSum (intervalSites (2*N+1) (2*k+t+1) j hj)
      Finset.univ (fun i : Fin (t+1) => parentTerm q t i.val)
  rw [he]
  change energy rho _ = _
  rw [LTI.FiniteCorrelation.energySum]
  calc
    _ = ∑ _i : Fin (t+1), expectation (centeredRestriction N rho k) q := by
      apply Finset.sum_congr rfl
      intro i _
      change expectation rho (intervalLift (2*N+1) (2*k+t+1) j hj (parentTerm q t i.val))=_
      have hi : i.val ≤ t := by have := i.isLt; omega
      rw [LTI.AllLengthRelative.parentTermInterval q t i.val hi,
          LTI.AllLengthRelative.nestedInterval]
      exact allWindowValues N k (j+i.val) hk (by omega) rho hti q
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]

theorem parentWindowDefect (k N t j : ℕ) (hk : k ≤ N)
    (hj : j+(2*k+t+1) ≤ 2*N+1) (q : Op d (2*k+1))
    (rho : Op d (2*N+1)) (hr : rho.PosSemidef) (hti : LocallyTI rho)
    (P : Op d (2*k+t+1)) (δ : ℝ) (hδ : 0<δ)
    (hgap : (δ:ℂ) • (1-P) ≤ parentHamiltonian q t) :
    expectation rho (intervalLift (2*N+1) (2*k+t+1) j hj (1-P)) ≤
      ((t+1 : ℝ)/δ)*expectation (centeredRestriction N rho k) q := by
  have he := LTI.PhysicalSeamBounds.embedOrder (intervalSites (2*N+1) (2*k+t+1) j hj)
    ((δ:ℂ) • (1-P)) (parentHamiltonian q t) hgap
  rw [LTI.PeriodicSDPBridge.embedScale] at he
  have hb := energyMono rho _ _ hr he
  rw [energyScale] at hb
  let x : ℝ := expectation rho (intervalLift (2*N+1) (2*k+t+1) j hj (1-P))
  let y : ℝ := expectation (centeredRestriction N rho k) q
  change δ*x≤expectation rho (intervalLift (2*N+1) (2*k+t+1) j hj (parentHamiltonian q t)) at hb
  rw [parentWindowExact k N t j hk hj q rho hti] at hb
  change δ*x≤(t+1 : ℝ)*y at hb
  let z : ℝ := (t+1 : ℝ)
  change δ*x ≤ z*y at hb
  change x ≤ (z/δ)*y
  have hmul : x*δ ≤ z*y := (mul_comm x δ).le.trans hb
  have hdiv : x ≤ z*y/δ := (le_div_iff₀ hδ).mpr hmul
  calc
    x ≤ z*y/δ := hdiv
    _ = z/δ*y := by ring

theorem intervalBothCast {n n' l l' : ℕ} (hn : n=n') (hl : l=l')
    (j : ℕ) (hj : j+l≤n) (F : Op d l') :
    intervalLift n l j hj (F.submatrix (wordCast hl) (wordCast hl)) =
      (intervalLift n' l' j (by omega) F).submatrix (wordCast hn) (wordCast hn) := by
  subst n'
  subst l'
  rfl

def rightJoin (m : ℕ) : Word d 1 × Word d m ≃ Word d (m+1) :=
  (joinWord 1 m).trans (wordCast (by omega))

theorem rawEndDefect (m s : ℕ) (rho : Op d (2*(m+s+1)+1)) (hr : rho.PosSemidef)
    (P : Op d (m+1)) (hP : P.IsHermitian) (hPP : P*P=P) :
    energy (rho.submatrix (oldOdd m s) (oldOdd m s))
      (1-goodProjection (I := Word d (2*s+1)) (P.submatrix (joinWord m 1) (joinWord m 1))
        (P.submatrix (rightJoin m) (rightJoin m))) ≤
    expectation rho (intervalLift (2*(m+s+1)+1) (m+1) 0 (by omega) (1-P)) +
    expectation rho (intervalLift (2*(m+s+1)+1) (m+1) (m+1+(2*s+1)) (by omega) (1-P)) := by
  classical
  have hn : (((m+1)+(2*s+1))+(1+m))=2*(m+s+1)+1 := by omega
  have hm : 1+m=m+1 := by omega
  let e := wordCast (d := d) hn
  let f := wordCast (d := d) hm
  let P' : Op d (1+m) := P.submatrix f f
  have hP' : P'.IsHermitian := hP.submatrix _
  have hPP' : P'*P'=P' := by dsimp [P']; rw [Matrix.submatrix_mul_equiv,hPP]
  have h := LTI.SewnEndpointGeometry.physicalEndDefect m 1 (2*s+1)
    (rho.submatrix e e) (hr.submatrix _) P P' hP hPP hP' hPP'
  have hq : 1-P'=(1-P).submatrix f f := by
    ext i j
    simp only [P',Matrix.submatrix_apply,Matrix.sub_apply,Matrix.one_apply,f.injective.eq_iff]
  let HL := intervalLift (2*(m+s+1)+1) (m+1) 0 (by omega) (1-P)
  let HR := intervalLift (2*(m+s+1)+1) (m+1) (m+1+(2*s+1)) (by omega) (1-P)
  have hleft : intervalLift (((m+1)+(2*s+1))+(1+m)) (m+1) 0 (by omega) (1-P) =
      HL.submatrix e e := by
    exact intervalBothCast hn (rfl : m+1=m+1) 0 (by omega) (1-P)
  have hright : intervalLift (((m+1)+(2*s+1))+(1+m)) (1+m) (m+1+(2*s+1))
      (by omega) ((1-P).submatrix f f) = HR.submatrix e e := by
    exact intervalBothCast hn hm (m+1+(2*s+1)) (by omega) (1-P)
  rw [hq,hleft,hright] at h
  change energy (rho.submatrix (oldOdd m s) (oldOdd m s))
      (1-goodProjection (I := Word d (2*s+1)) (P.submatrix (joinWord m 1) (joinWord m 1))
        (P.submatrix (rightJoin m) (rightJoin m))) ≤
    energy (rho.submatrix e e) (HL.submatrix e e) + energy (rho.submatrix e e) (HR.submatrix e e) at h
  rw [LTI.SewingCollar.reindexEnergy e rho HL,LTI.SewingCollar.reindexEnergy e rho HR] at h
  exact h

theorem rawEndDefectParent (k t s : ℕ) (hk : k≤2*k+t+s+1)
    (rho : Op d (2*((2*k+t)+s+1)+1)) (hr : rho.PosSemidef) (hti : LocallyTI rho)
    (q : Op d (2*k+1)) (P : Op d (2*k+t+1)) (hP : P.IsHermitian) (hPP : P*P=P)
    (δ : ℝ) (hδ : 0<δ) (hgap : (δ:ℂ) • (1-P)≤parentHamiltonian q t) :
    energy (rho.submatrix (oldOdd (2*k+t) s) (oldOdd (2*k+t) s))
      (1-goodProjection (I := Word d (2*s+1)) (P.submatrix (joinWord (2*k+t) 1) (joinWord (2*k+t) 1))
        (P.submatrix (rightJoin (2*k+t)) (rightJoin (2*k+t)))) ≤
      (2*((t+1:ℝ)/δ))*expectation (centeredRestriction (2*k+t+s+1) rho k) q := by
  have h := rawEndDefect (2*k+t) s rho hr P hP hPP
  have hL := parentWindowDefect k (2*k+t+s+1) t 0 hk (by omega) q rho hr hti P δ hδ hgap
  have hR := parentWindowDefect k (2*k+t+s+1) t (2*k+t+1+(2*s+1)) hk (by omega) q rho hr hti P δ hδ hgap
  calc
    _ ≤ _ := h.trans (add_le_add hL hR)
    _ = _ := by ring
end LTI.PhysicalWindowDefect

#print axioms LTI.PhysicalWindowDefect.parentWindowExact
#print axioms LTI.PhysicalWindowDefect.parentWindowDefect
#print axioms LTI.PhysicalWindowDefect.intervalBothCast
#print axioms LTI.PhysicalWindowDefect.rawEndDefect
#print axioms LTI.PhysicalWindowDefect.rawEndDefectParent
