import LTI.ActualSDP
import LTI.ConvergenceAssembly
import LTI.PhysicalLTIMoments

/-! Pass the actual feasible-density estimate to the unrestricted
SDP optimum. No existence of a dual minimizer is required. -/
open Filter
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.PhysicalOptimumBounds
open LTI.Chain (Op bond expectation)
open LTI.ExactSDP (DualFeasible primalValue dualValue objective)
open LTI.Kraus (energy energyNonneg)
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
abbrev Interaction := Matrix (d × d) (d × d) ℂ
set_option maxHeartbeats 2000000

theorem interiorHermitian (h : Interaction (d := d)) (hp : h.PosSemidef)
    (n m L : ℕ) (hvol : m+L≤n) :
    (∑ i ∈ Finset.range L, bond h (n+1) (m+i)).IsHermitian := by
  change (∑ i ∈ Finset.range L, bond h (n+1) (m+i)).conjTranspose=_
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hv : m+i+1<n+1 := by have := Finset.mem_range.mp hi; omega
  exact (LTI.PhysicalLTIMoments.physicalBondPSD h hp (n+1) (m+i) hv).isHermitian.eq

theorem feasibleSecondMomentNonneg (h : Interaction (d := d)) (hp : h.PosSemidef) (hcap : h*h≤h)
    (n m L : ℕ) (hn : 3≤n) (hL : 2≤L) (hc : L-1≤n-2) (hvol : m+L≤n)
    (rho : Op d (n+1)) (hrho : DualFeasible h n rho) :
    0≤(L : ℝ)*expectation rho (objective h n)+2 := by
  let H := ∑ i ∈ Finset.range L, bond h (n+1) (m+i)
  have hH := interiorHermitian h hp n m L hvol
  have hs : (H*H).PosSemidef := by
    have hh := Matrix.posSemidef_conjTranspose_mul_self H
    rwa [hH.eq] at hh
  exact (energyNonneg rho (H*H) hrho.1 hs).trans
    (LTI.PhysicalLTIMoments.actualInteriorSecondMoment h hp hcap n m L hn hL hc hvol rho hrho)

theorem actualOptimumSecondMomentNonneg (h : Interaction (d := d)) (hp : h.PosSemidef)
    (hh : h≠0) (hcap : h*h≤h) (n m L : ℕ)
    (hn : 3≤n) (hL : 2≤L) (hc : L-1≤n-2) (hvol : m+L≤n) :
    0≤(L : ℝ)*primalValue h n+2 := by
  have hpos : 0 < (L : ℝ) := by exact_mod_cast (show 0<L by omega)
  obtain ⟨rho,hrho,_⟩ := LTI.ActualSDP.positiveDualExists h hp hh n (by omega)
  have hlo : -2/(L : ℝ) ≤ dualValue h n := by
    apply LTI.ExactSDP.lowerDualValue h n ⟨rho,hrho⟩
    intro R hR
    apply (div_le_iff₀ hpos).mpr
    nlinarith only [feasibleSecondMomentNonneg h hp hcap n m L hn hL hc hvol R hR]
  rw [(LTI.ActualSDP.actualStrongDuality h hp hh hcap n hn).1]
  have h := (div_le_iff₀ hpos).mp hlo
  nlinarith

theorem fixedWindowOptimumLower (h : Interaction (d := d)) (hp : h.PosSemidef) (hh : h≠0)
    (hcap : h*h≤h) (n m L : ℕ) (hn : 3≤n) (hL : 2≤L) (hc : L-1≤n-2) (hvol : m+L≤n)
    (g a b C t : ℝ) (hb : 0<b) (hC : 0≤C) (ht : 0<t)
    (hsew : ∀ rho : Op d (n+1), DualFeasible h n rho →
      g*a*(L : ℝ)≤(Real.sqrt (b*((L : ℝ)*expectation rho (objective h n)+2))+Real.sqrt C)^2) :
    a/((1+t)*b)*g-2/(L : ℝ)-((1+t⁻¹)*C)/(((1+t)*b)*(L : ℝ))≤primalValue h n := by
  obtain ⟨rho,hrho,_⟩ := LTI.ActualSDP.positiveDualExists h hp hh n (by omega)
  rw [(LTI.ActualSDP.actualStrongDuality h hp hh hcap n hn).1]
  apply LTI.ExactSDP.lowerDualValue h n ⟨rho,hrho⟩
  intro R hR
  exact LTI.SewingLimit.fixedWindowLinearLower g a b C (L : ℝ) _ t hb hC
    (by exact_mod_cast (show 0<L by omega)) ht
    (feasibleSecondMomentNonneg h hp hcap n m L hn hL hc hvol R hR) (hsew R hR)

theorem zeroGapLowerActual (h : Interaction (d := d)) (hp : h.PosSemidef) (hh : h≠0)
    (hcap : h*h≤h) :
    ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ n≥N, -ε≤primalValue h n := by
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (2/ε+3)
  refine ⟨N,?_⟩
  intro n hn
  have hnR : (N : ℝ)≤n := by exact_mod_cast hn
  have h3 : 3≤n := by
    have hpos : 0<2/ε := by positivity
    have he : (3 : ℝ)<n := by linarith
    exact_mod_cast he.le
  have hl : (2 : ℝ)/ε ≤ ((n-1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (show 1≤n by omega),Nat.cast_one]
    linarith
  have hmul := (div_le_iff₀ hε).mp hl
  have hnon := actualOptimumSecondMomentNonneg h hp hh hcap n 0 (n-1) h3 (by omega) (by omega) (by omega)
  have hpos : 0 < ((n-1 : ℕ) : ℝ) := by exact_mod_cast (show 0<n-1 by omega)
  apply le_of_mul_le_mul_left _ hpos
  nlinarith only [hmul,hnon]
end LTI.PhysicalOptimumBounds

#print axioms LTI.PhysicalOptimumBounds.interiorHermitian
#print axioms LTI.PhysicalOptimumBounds.feasibleSecondMomentNonneg
#print axioms LTI.PhysicalOptimumBounds.actualOptimumSecondMomentNonneg
#print axioms LTI.PhysicalOptimumBounds.fixedWindowOptimumLower
#print axioms LTI.PhysicalOptimumBounds.zeroGapLowerActual
