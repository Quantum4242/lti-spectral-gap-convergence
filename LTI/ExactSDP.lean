import LTI.ParentWindowGap
import LTI.SewingLimit

/-! The unrestricted Eq. (9) hierarchy. The variable n is the number of
sites minus one; the cutoff n-2 equals physical length minus three.
No trace-one constraint. Strong duality remains to be discharged. -/
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.ExactSDP
open LTI.Chain (Op Word expectation expectationTrace bond LocallyTI traceFirst traceLast)
open LTI.ParentHamiltonian (liftFirst liftLast)
variable {d : Type*} [Fintype d] [DecidableEq d]
set_option maxHeartbeats 1000000

noncomputable def objective (h : Matrix (d × d) (d × d) ℂ) (n : ℕ) : Op d (n+1) :=
  bond h (n+1) 0 * bond h (n+1) 0 +
    ∑ s ∈ Finset.Icc 1 (n-2),
      (bond h (n+1) 0 * bond h (n+1) s + bond h (n+1) s * bond h (n+1) 0)

def DualFeasible (h : Matrix (d × d) (d × d) ℂ) (n : ℕ) (ρ : Op d (n+1)) : Prop :=
  ρ.PosSemidef ∧ LocallyTI ρ ∧ expectation ρ (bond h (n+1) 0) = 1

noncomputable def primalSlack (h : Matrix (d × d) (d × d) ℂ) (n : ℕ)
    (γ : ℝ) (Y : Op d n) : Op d (n+1) :=
  objective h n - (γ : ℂ) • bond h (n+1) 0 + liftFirst Y - liftLast Y

def PrimalFeasible (h : Matrix (d × d) (d × d) ℂ) (n : ℕ) (γ : ℝ) : Prop :=
  ∃ Y : Op d n, Y.IsHermitian ∧ (primalSlack h n γ Y).PosSemidef

noncomputable def dualValue (h : Matrix (d × d) (d × d) ℂ) (n : ℕ) : ℝ :=
  sInf {x : ℝ | ∃ ρ : Op d (n+1), DualFeasible h n ρ ∧ x = expectation ρ (objective h n)}

noncomputable def primalValue (h : Matrix (d × d) (d × d) ℂ) (n : ℕ) : ℝ :=
  sSup {x : ℝ | PrimalFeasible h n x}

theorem expectationAdd {n : ℕ} (ρ A B : Op d n) :
    expectation ρ (A+B)=expectation ρ A+expectation ρ B := by
  simp only [expectationTrace,Matrix.mul_add,Matrix.trace_add,Complex.add_re]

theorem expectationSub {n : ℕ} (ρ A B : Op d n) :
    expectation ρ (A-B)=expectation ρ A-expectation ρ B := by
  simp only [expectationTrace,Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re]

theorem expectationScaleRight {n : ℕ} (ρ H : Op d n) (t : ℝ) :
    expectation ρ ((t : ℂ) • H)=t*expectation ρ H := by
  rw [expectationTrace,expectationTrace,Matrix.mul_smul,Matrix.trace_smul]
  simp [smul_eq_mul,Complex.mul_re]

theorem coboundaryZero {n : ℕ} (ρ : Op d (n+1)) (hρ : LocallyTI ρ) (Y : Op d n) :
    expectation ρ (liftFirst Y-liftLast Y)=0 := by
  rw [expectationSub,LTI.ParentWindowGap.firstExpectation,LTI.ParentWindowGap.lastExpectation,
    show traceFirst ρ=traceLast ρ from hρ,sub_self]

theorem slackPairing (h : Matrix (d × d) (d × d) ℂ) (n : ℕ)
    (ρ : Op d (n+1)) (hρ : DualFeasible h n ρ) (γ : ℝ) (Y : Op d n) :
    expectation ρ (primalSlack h n γ Y)=expectation ρ (objective h n)-γ := by
  unfold primalSlack
  rw [expectationSub,expectationAdd,expectationSub,expectationScaleRight,hρ.2.2,mul_one,
    LTI.ParentWindowGap.firstExpectation,LTI.ParentWindowGap.lastExpectation,
    show traceFirst ρ=traceLast ρ from hρ.2.1]
  ring

theorem weakDuality (h : Matrix (d × d) (d × d) ℂ) (n : ℕ)
    (ρ : Op d (n+1)) (hρ : DualFeasible h n ρ) (γ : ℝ) (hg : PrimalFeasible h n γ) :
    γ ≤ expectation ρ (objective h n) := by
  obtain ⟨Y,_,hY⟩ := hg
  have hpos := LTI.Chain.expectationPSDNonneg ρ (primalSlack h n γ Y) hρ.1 hY
  rw [slackPairing h n ρ hρ γ Y] at hpos
  linarith

theorem identityDual (h : Matrix (d × d) (d × d) ℂ) (n : ℕ)
    (ht : 0 < (Matrix.trace (bond h (n+1) 0)).re) :
    ∃ ρ : Op d (n+1), DualFeasible h n ρ ∧ ρ.PosDef := by
  let a : ℝ := (Matrix.trace (bond h (n+1) 0)).re
  let ρ : Op d (n+1) := ((a⁻¹ : ℝ) : ℂ) • 1
  have hc : (0 : ℂ) < ((a⁻¹ : ℝ) : ℂ) := by
    exact_mod_cast (inv_pos.mpr ht)
  have hpos : ρ.PosDef := Matrix.PosDef.one.smul hc
  have hti : LocallyTI (1 : Op d (n+1)) := by
    change traceFirst (1 : Op d (n+1)) = traceLast (1 : Op d (n+1))
    ext x y
    by_cases hxy : x=y
    · subst y
      simp [traceFirst,traceLast,Matrix.one_apply]
    · have hc (b : d) : (Fin.cons b x : Word d (n+1)) ≠ Fin.cons b y := by
        intro h
        exact hxy (by simpa using congrArg Fin.tail h)
      have hs (b : d) : (Fin.snoc x b : Word d (n+1)) ≠ Fin.snoc y b := by
        intro h
        exact hxy (by simpa using congrArg Fin.init h)
      simp [traceFirst,traceLast,Matrix.one_apply,hc,hs]
  have hρti : LocallyTI ρ := LTI.RelativeSelection.locallyTIScale n 1 hti _
  have hnorm : expectation ρ (bond h (n+1) 0)=1 := by
    change expectation (((a⁻¹ : ℝ) : ℂ) • (1 : Op d (n+1))) _=1
    rw [LTI.Chain.expectationRealScale,expectationTrace,Matrix.one_mul]
    exact inv_mul_cancel₀ (ne_of_gt ht)
  exact ⟨ρ,⟨hpos.posSemidef,hρti,hnorm⟩,hpos⟩

theorem lowerDualValue (h : Matrix (d × d) (d × d) ℂ) (n : ℕ)
    (hne : ∃ ρ : Op d (n+1), DualFeasible h n ρ) (c : ℝ)
    (hc : ∀ ρ : Op d (n+1), DualFeasible h n ρ → c ≤ expectation ρ (objective h n)) :
    c ≤ dualValue h n := by
  unfold dualValue
  apply le_csInf
  · obtain ⟨ρ,hρ⟩ := hne
    exact ⟨_,ρ,hρ,rfl⟩
  · rintro x ⟨ρ,hρ,rfl⟩
    exact hc ρ hρ

theorem primalBelowDual (h : Matrix (d × d) (d × d) ℂ) (n : ℕ)
    (hne : ∃ ρ : Op d (n+1), DualFeasible h n ρ)
    (hpr : ∃ γ, PrimalFeasible h n γ) : primalValue h n ≤ dualValue h n := by
  unfold primalValue
  apply csSup_le
  · exact hpr
  · intro γ hg
    exact lowerDualValue h n hne γ (fun ρ hρ => weakDuality h n ρ hρ γ hg)
end LTI.ExactSDP

#print axioms LTI.ExactSDP.expectationAdd
#print axioms LTI.ExactSDP.expectationSub
#print axioms LTI.ExactSDP.expectationScaleRight
#print axioms LTI.ExactSDP.coboundaryZero
#print axioms LTI.ExactSDP.slackPairing
#print axioms LTI.ExactSDP.weakDuality
#print axioms LTI.ExactSDP.identityDual
#print axioms LTI.ExactSDP.lowerDualValue
#print axioms LTI.ExactSDP.primalBelowDual
