import LTI.RelativeCompactness
import LTI.IntervalGeometry
import LTI.PhysicalSeamBounds
import LTI.SewnEndpointGeometry

/-! Extend the odd-volume relative comparison to all sufficiently large
physical intervals. The finite parent window gap then controls the *actual*
end-support defect, with a constant depending only on the end length.
Neither a uniform parent gap nor finite-ring ground uniqueness is needed. -/
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.AllLengthRelative
open LTI.Chain (Op Positive LocallyTI traceLast expectation centeredRestriction)
open LTI.RelativeSelection (admissible localValue)
open LTI.IntervalGeometry (intervalLift intervalSites intervalUniform)
open LTI.ParentHamiltonian (parentTerm parentHamiltonian)
open LTI.Kraus (energy energyMono energyScale)
variable {d : Type*} [Fintype d] [DecidableEq d]
set_option maxHeartbeats 6000000

/-- Odd-volume comparison, as supplied by relativeComparisonFromSewing. -/
def OddComparison (h : Matrix (d × d) (d × d) ℂ) (k : ℕ)
    (q : Op d (2*k+1)) (N0 : ℕ) (C : ℝ) : Prop :=
  ∀ N, N0≤N → ∀ rho : Op d (2*N+1), admissible N rho →
    localValue N k rho q ≤ C*localValue N 1 rho (LTI.Chain.bond h 3 0)

/-- The same inequality on every interval of either parity. The density is
unnormalized and the energy at the first bond need not be positive. -/
theorem relativeOnOdd (h : Matrix (d × d) (d × d) ℂ) (k N0 : ℕ)
    (q : Op d (2*k+1)) (C : ℝ) (hrel : OddComparison h k q N0 C)
    (N j : ℕ) (hN : N0≤N) (hk : k≤N) (h1 : 1≤N)
    (hj : j+(2*k+1)≤2*N+1) (rho : Op d (2*N+1))
    (hr : rho.PosSemidef) (hti : LocallyTI rho) :
    expectation rho (intervalLift (2*N+1) (2*k+1) j hj q) ≤
      C*expectation rho (LTI.Chain.bond h (2*N+1) 0) := by
  have ha : admissible N rho := ⟨(LTI.Chain.positiveIffPSD _).mpr hr,hti⟩
  have hc := hrel N hN rho ha
  unfold localValue at hc
  rw [LTI.IntervalGeometry.allWindowValues N k j hk hj rho hti q]
  have hb := LTI.RelativeSelection.centeredBondZero h N rho hti h1
  unfold localValue at hb
  rw [← hb]
  exact hc

/-- Drop the last site from an even interval after translating the test
observable to its first possible position. Neither its expectation nor
that of the first h bond changes. -/
theorem relativeOnEven (h : Matrix (d × d) (d × d) ℂ) (k N0 : ℕ)
    (q : Op d (2*k+1)) (C : ℝ) (hrel : OddComparison h k q N0 C)
    (N j : ℕ) (hN : N0≤N) (hk : k≤N) (h1 : 1≤N)
    (hj : j+(2*k+1)≤2*N+2) (rho : Op d (2*N+2))
    (hr : rho.PosSemidef) (hti : LocallyTI rho) :
    expectation rho (intervalLift (2*N+2) (2*k+1) j hj q) ≤
      C*expectation rho (LTI.Chain.bond h (2*N+2) 0) := by
  let R : Op d (2*N+1) := traceLast rho
  have hR : R.PosSemidef := (LTI.Chain.positiveIffPSD _).mp
    (LTI.Chain.traceLastPositive rho ((LTI.Chain.positiveIffPSD _).mpr hr))
  have hRTI : LocallyTI R := LTI.RelativeSelection.traceLastLTI (2*N) rho hti
  have hbound := relativeOnOdd h k N0 q C hrel N 0 hN hk h1 (by omega) R hR hRTI
  rw [intervalUniform (2*N+1) (2*k+1) j hj rho hti q,
      LTI.IntervalGeometry.intervalTraceLast (2*N+1) (2*k+1) 0 (by omega) rho q]
  change expectation R _ ≤ _
  have hb : expectation R (LTI.Chain.bond h (2*N+1) 0)=
      expectation rho (LTI.Chain.bond h (2*N+2) 0) :=
    LTI.RelativeSelection.traceLastBond h (2*N+1) 0 rho (by omega)
  rw [hb] at hbound
  exact hbound

theorem allLengthRelative (h : Matrix (d × d) (d × d) ℂ) (k N0 : ℕ)
    (q : Op d (2*k+1)) (C : ℝ) (hrel : OddComparison h k q N0 C)
    (n j : ℕ) (hN : 2*N0≤n) (hk : 2*k≤n) (h1 : 2≤n)
    (hj : j+(2*k+1)≤n+1) (rho : Op d (n+1))
    (hr : rho.PosSemidef) (hti : LocallyTI rho) :
    expectation rho (intervalLift (n+1) (2*k+1) j hj q) ≤
      C*expectation rho (LTI.Chain.bond h (n+1) 0) := by
  have hparity : ∃ N : ℕ, n=2*N ∨ n=2*N+1 := ⟨n/2, by omega⟩
  obtain ⟨N,he|he⟩ := hparity
  · subst n
    exact relativeOnOdd h k N0 q C hrel N j (by omega) (by omega) (by omega) hj rho hr hti
  · subst n
    exact relativeOnEven h k N0 q C hrel N j (by omega) (by omega) (by omega) hj rho hr hti

/-- Physical coordinates of the recursively defined parent term. -/
theorem parentTermInterval {k : ℕ} (q : Op d (k+1)) (s j : ℕ) (hj : j ≤ s) :
    parentTerm q s j=intervalLift (k+s+1) (k+1) j (by omega) q := by
  induction s generalizing j with
  | zero =>
    have h : j=0 := by omega
    subst j
    exact (LTI.IntervalGeometry.intervalWhole (k+1) q).symm
  | succ s ih =>
    cases j with
    | zero =>
      change LTI.ParentHamiltonian.liftLast (parentTerm q s 0)=_
      rw [ih 0 (by omega)]
      exact LTI.IntervalGeometry.intervalLastLift (k+s+1) (k+1) 0 (by omega) q
    | succ j =>
      change LTI.ParentHamiltonian.liftFirst (parentTerm q s j)=_
      rw [ih j (by omega)]
      exact LTI.IntervalGeometry.intervalFirstLift (k+s+1) (k+1) j (by omega) q

/-- Nesting finite interval embeddings adds the two starting positions. -/
theorem nestedInterval (n w l j i : ℕ) (hj : j+w≤n) (hi : i+l≤w)
    (A : Op d l) :
    intervalLift n w j hj (intervalLift w l i hi A)=
      intervalLift n l (j+i) (by omega) A := by
  unfold intervalLift
  rw [LTI.PeriodicSDPBridge.embedCompose]
  have he : (intervalSites w l i hi).trans (intervalSites n w j hj)=
      intervalSites n l (j+i) (by omega) := by
    ext a
    change j+(i+a.val)=j+i+a.val
    omega
  rw [he]

/-- The parent Hamiltonian restricted to a window of length 2k+s+1 has
exactly s+1 terms. Each term is bounded by the relative comparison in the
*full* LTI state; no extra positivity/normalization of a marginal is needed. -/
theorem windowParentEnergy (h : Matrix (d × d) (d × d) ℂ) (k N0 : ℕ)
    (q : Op d (2*k+1)) (C : ℝ) (hrel : OddComparison h k q N0 C)
    (n s j : ℕ) (hN : 2*N0≤n) (h1 : 2≤n) (hj : j+(2*k+s+1)≤n+1)
    (rho : Op d (n+1)) (hr : rho.PosSemidef) (hti : LocallyTI rho) :
    expectation rho (intervalLift (n+1) (2*k+s+1) j hj (parentHamiltonian q s)) ≤
      (s+1 : ℝ)*C*expectation rho (LTI.Chain.bond h (n+1) 0) := by
  let E := expectation rho (LTI.Chain.bond h (n+1) 0)
  have he : intervalLift (n+1) (2*k+s+1) j hj (parentHamiltonian q s)=
      ∑ i : Fin (s+1), intervalLift (n+1) (2*k+s+1) j hj (parentTerm q s i.val) := by
    unfold parentHamiltonian intervalLift
    exact LTI.PeriodicSDPBridge.embedSum (intervalSites (n+1) (2*k+s+1) j hj)
      Finset.univ (fun i : Fin (s+1) => parentTerm q s i.val)
  rw [he]
  change energy rho _ ≤ _
  rw [LTI.FiniteCorrelation.energySum]
  calc
    _ ≤ ∑ _i : Fin (s+1), C*E := by
      apply Finset.sum_le_sum
      intro i _
      change expectation rho (intervalLift (n+1) (2*k+s+1) j hj (parentTerm q s i.val))≤C*E
      have hi : i.val ≤ s := by have := i.isLt; omega
      rw [parentTermInterval q s i.val hi,nestedInterval]
      exact allLengthRelative h k N0 q C hrel n (j+i.val) hN (by omega) h1
        (by omega) rho hr hti
    _ = _ := by simp [E,Finset.sum_const,nsmul_eq_mul,mul_assoc]

/-- Embed the finite parent gap into an arbitrary interval of a large LTI
chain and use the actual relative comparison. -/
theorem windowDefectEnergy (h : Matrix (d × d) (d × d) ℂ) (k N0 : ℕ)
    (q : Op d (2*k+1)) (C : ℝ) (hrel : OddComparison h k q N0 C)
    (n s j : ℕ) (hN : 2*N0≤n) (h1 : 2≤n) (hj : j+(2*k+s+1)≤n+1)
    (rho : Op d (n+1)) (hr : rho.PosSemidef) (hti : LocallyTI rho)
    (P : Op d (2*k+s+1)) (g : ℝ) (hg : 0<g)
    (hgap : (g : ℂ) • (1-P) ≤ parentHamiltonian q s) :
    expectation rho (intervalLift (n+1) (2*k+s+1) j hj (1-P)) ≤
      ((s+1 : ℝ)*C/g)*expectation rho (LTI.Chain.bond h (n+1) 0) := by
  have hh := LTI.PhysicalSeamBounds.embedOrder (intervalSites (n+1) (2*k+s+1) j hj)
    ((g : ℂ) • (1-P)) (parentHamiltonian q s) hgap
  rw [LTI.PeriodicSDPBridge.embedScale] at hh
  have hb := energyMono rho _ _ hr hh
  rw [energyScale] at hb
  change g*expectation rho (intervalLift (n+1) (2*k+s+1) j hj (1-P))≤
    expectation rho (intervalLift (n+1) (2*k+s+1) j hj (parentHamiltonian q s)) at hb
  let x : ℝ := expectation rho (intervalLift (n+1) (2*k+s+1) j hj (1-P))
  let y : ℝ := expectation rho (LTI.Chain.bond h (n+1) 0)
  let z : ℝ := (s+1 : ℝ)*C
  have hbound : g*x ≤ z*y := hb.trans
    (windowParentEnergy h k N0 q C hrel n s j hN h1 hj rho hr hti)
  change x ≤ (z/g)*y
  have hmul : x*g ≤ z*y := (mul_comm x g).le.trans hbound
  have hdiv : x ≤ z*y/g := (le_div_iff₀ hg).mpr hmul
  calc
    x ≤ z*y/g := hdiv
    _ = z/g*y := by ring

/-- Both endpoint contributions of a normalized feasible density are
bounded by the same fixed-window constant. This is the physical estimate
needed before applying actualBufferedBounds. -/
theorem twoWindowDefectEnergy (h : Matrix (d × d) (d × d) ℂ) (k N0 : ℕ)
    (q : Op d (2*k+1)) (C : ℝ) (hrel : OddComparison h k q N0 C)
    (n s j j' : ℕ) (hN : 2*N0≤n) (h1 : 2≤n)
    (hj : j+(2*k+s+1)≤n+1) (hj' : j'+(2*k+s+1)≤n+1)
    (rho : Op d (n+1)) (hr : LTI.ExactSDP.DualFeasible h n rho)
    (P : Op d (2*k+s+1)) (g : ℝ) (hg : 0<g)
    (hgap : (g : ℂ) • (1-P) ≤ parentHamiltonian q s) :
    expectation rho (intervalLift (n+1) (2*k+s+1) j hj (1-P)) +
      expectation rho (intervalLift (n+1) (2*k+s+1) j' hj' (1-P)) ≤
      2*((s+1 : ℝ)*C/g) := by
  have hL := windowDefectEnergy h k N0 q C hrel n s j hN h1 hj rho hr.1 hr.2.1 P g hg hgap
  have hR := windowDefectEnergy h k N0 q C hrel n s j' hN h1 hj' rho hr.1 hr.2.1 P g hg hgap
  rw [hr.2.2,mul_one] at hL hR
  linarith only [hL,hR]
end LTI.AllLengthRelative

#print axioms LTI.AllLengthRelative.relativeOnOdd
#print axioms LTI.AllLengthRelative.relativeOnEven
#print axioms LTI.AllLengthRelative.allLengthRelative
#print axioms LTI.AllLengthRelative.parentTermInterval
#print axioms LTI.AllLengthRelative.nestedInterval
#print axioms LTI.AllLengthRelative.windowParentEnergy
#print axioms LTI.AllLengthRelative.windowDefectEnergy
#print axioms LTI.AllLengthRelative.twoWindowDefectEnergy
