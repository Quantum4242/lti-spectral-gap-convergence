import LTI.PhysicalOptimumBounds
import LTI.PhysicalRayleighUpper
import LTI.WhitenedMassSchedule
import LTI.HierarchyMonotonicity

/-! Assemble the exact SDP and finite-ring limits once the physical
fixed-window lower bound is supplied. -/
open Filter
open scoped Topology BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.PhysicalConvergence
open LTI.Chain (Op CenteredFamily InfiniteFF expectation)
open LTI.ExactSDP (DualFeasible primalValue objective)
open LTI.PhysicalPeriodicBond (Mat Config periodicBond)
open LTI.PhysicalRayleighUpper (LocalTest localGap testMass)
open LTI.MPS (squaredMass)
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
set_option maxHeartbeats 3000000

def SewnBoundAlong (h : Mat (d × d)) (g : ℝ)
    (v M : ℕ → ℕ) (a b C : ℕ → ℝ) : Prop :=
  ∀ m, ∀ᶠ n in atTop, ∀ rho : Op d (v n+1), DualFeasible h (v n) rho →
    g*a m*((v n-2*M m : ℕ) : ℝ) ≤
      (Real.sqrt (b m*(((v n-2*M m : ℕ) : ℝ)*expectation rho (objective h (v n))+2)) +
        Real.sqrt (C m))^2

abbrev SewnBound (h : Mat (d × d)) (g : ℝ)
    (M : ℕ → ℕ) (a b C : ℕ → ℝ) : Prop :=
  SewnBoundAlong h g id M a b C

theorem positiveLowerAlong (h : Mat (d × d)) (hp : h.PosSemidef) (hh : h≠0)
    (hcap : h*h≤h) (g : ℝ) (hg : 0≤g)
    (v M : ℕ → ℕ) (hv : ∀ n, n≤v n) (a b C t : ℕ → ℝ)
    (hM : ∀ m, 1≤M m) (hb : ∀ m, 0<b m) (hC : ∀ m, 0≤C m)
    (ht : ∀ m, 0<t m)
    (haLim : Tendsto a atTop (𝓝 1)) (hbLim : Tendsto b atTop (𝓝 1))
    (htLim : Tendsto t atTop (𝓝 0)) (hsew : SewnBoundAlong h g v M a b C) :
    ∀ ε>0, ∃ N : ℕ, ∀ n≥N, g-ε≤primalValue h (v n) := by
  let B : ℕ → ℝ := fun m => (1+t m)*b m
  have hB (m : ℕ) : 0<B m := mul_pos (by linarith [ht m]) (hb m)
  have hBLim : Tendsto B atTop (𝓝 1) := by
    have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa [B] using (hconst.add htLim).mul hbLim
  let c : ℕ → ℝ := fun m => a m/B m*g
  have hcLim : Tendsto c atTop (𝓝 g) := by
    simpa [c] using (haLim.div hBLim (one_ne_zero : (1:ℝ)≠0)).mul_const g
  intro ε hε
  obtain ⟨m,hm⟩ := Metric.tendsto_atTop.mp hcLim (ε/2) (by positivity)
  have hclose : |c m-g|<ε/2 := by simpa only [Real.dist_eq] using hm m le_rfl
  let K : ℝ := 2+(1+(t m)⁻¹)*C m/B m
  have hK : 0≤K := by
    dsimp [K]
    exact add_nonneg (by norm_num) (div_nonneg
      (mul_nonneg (add_nonneg zero_le_one (inv_nonneg.mpr (ht m).le)) (hC m)) (hB m).le)
  obtain ⟨R,hR⟩ := exists_nat_gt (2*K/ε)
  have hR' : 2*K/ε≤(R:ℝ) := hR.le
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (hsew m)
  refine ⟨max N₀ (2*M m+R+3),?_⟩
  intro n hn
  have hn₀ : N₀≤n := (le_max_left _ _).trans hn
  have hbig : 2*M m+R+3≤v n := ((le_max_right _ _).trans hn).trans (hv n)
  let L := v n-2*M m
  have hL : 2≤L := by dsimp [L]; omega
  have hLn : L-1≤v n-2 := by have := hM m; dsimp [L]; omega
  have hvol : M m+L≤v n := by dsimp [L]; omega
  have hLR : R≤L := by dsimp [L]; omega
  have hLR' : (R:ℝ)≤(L:ℝ) := by exact_mod_cast hLR
  have hLp : 0<(L:ℝ) := by exact_mod_cast (show 0<L by omega)
  have hlow := LTI.PhysicalOptimumBounds.fixedWindowOptimumLower h hp hh hcap
    (v n) (M m) L (by omega) hL hLn hvol g (a m) (b m) (C m) (t m)
    (hb m) (hC m) (ht m) (hN₀ n hn₀)
  have hrewrite : c m-K/(L:ℝ) =
      a m/((1+t m)*b m)*g-2/(L:ℝ)-
      ((1+(t m)⁻¹)*C m)/(((1+t m)*b m)*(L:ℝ)) := by
    dsimp [c,K,B]
    have ht' : 1+t m≠0 := by linarith [ht m]
    field_simp [ht', ne_of_gt (hb m), ne_of_gt hLp, ne_of_gt (ht m)] <;> ring
  have herror : K/(L:ℝ)≤ε/2 := by
    apply (div_le_iff₀ hLp).mpr
    have hh' := (div_le_iff₀ hε).mp (hR'.trans hLR')
    nlinarith only [hh']
  rw [← hrewrite] at hlow
  linarith [(abs_lt.mp hclose).1]

theorem positiveLower (h : Mat (d × d)) (hp : h.PosSemidef) (hh : h≠0)
    (hcap : h*h≤h) (g : ℝ) (hg : 0≤g)
    (M : ℕ → ℕ) (a b C t : ℕ → ℝ)
    (hM : ∀ m, 1≤M m) (hb : ∀ m, 0<b m) (hC : ∀ m, 0≤C m)
    (ht : ∀ m, 0<t m)
    (haLim : Tendsto a atTop (𝓝 1)) (hbLim : Tendsto b atTop (𝓝 1))
    (htLim : Tendsto t atTop (𝓝 0)) (hsew : SewnBound h g M a b C) :
    ∀ ε>0, ∃ N : ℕ, ∀ n≥N, g-ε≤primalValue h n :=
  positiveLowerAlong h hp hh hcap g hg id M (fun n => le_rfl) a b C t
    hM hb hC ht haLim hbLim htLim hsew

theorem positiveLowerOddVolumes (h : Mat (d × d)) (hp : h.PosSemidef) (hh : h≠0)
    (hcap : h*h≤h) (g : ℝ) (hg : 0≤g)
    (M : ℕ → ℕ) (a b C t : ℕ → ℝ)
    (hM : ∀ m, 1≤M m) (hb : ∀ m, 0<b m) (hC : ∀ m, 0≤C m)
    (ht : ∀ m, 0<t m)
    (haLim : Tendsto a atTop (𝓝 1)) (hbLim : Tendsto b atTop (𝓝 1))
    (htLim : Tendsto t atTop (𝓝 0))
    (hsew : SewnBoundAlong h g (fun n => 2*n) M a b C) :
    ∀ ε>0, ∃ N : ℕ, ∀ n≥N, g-ε≤primalValue h n := by
  apply LTI.HierarchyMonotonicity.lowerEvenLevelsAll h hp hh hcap g
  exact positiveLowerAlong h hp hh hcap g hg (fun n => 2*n) M (fun n => by omega)
    a b C t hM hb hC ht haLim hbLim htLim hsew

theorem actualLower (h : Mat (d × d)) (hp : h.PosSemidef) (hh : h≠0)
    (hcap : h*h≤h) (g : ℝ) (hg : 0≤g)
    (hpositive : 0<g → ∀ ε>0, ∃ N : ℕ, ∀ n≥N, g-ε≤primalValue h n) :
    ∀ ε>0, ∃ N : ℕ, ∀ n≥N, g-ε≤primalValue h n := by
  rcases eq_or_lt_of_le hg with he | he
  · rw [← he]
    simpa only [zero_sub] using LTI.PhysicalOptimumBounds.zeroGapLowerActual h hp hh hcap
  · exact hpositive he

theorem actualSandwich (h : Mat (d × d)) (hp : h.PosSemidef) (hh : h≠0)
    (hcap : h*h≤h) (ω : CenteredFamily d) (hω : InfiniteFF h ω)
    (hu : ∀ F : CenteredFamily d, InfiniteFF h F → F=ω)
    (hne : ∃ t : LocalTest ω, 0<testMass ω t)
    (ht : ∀ n : ℕ, (1 : ZMod (n+2))≠0)
    (P : (n : ℕ) → Mat (Config (ZMod (n+2)) d))
    (ψ v : (n : ℕ) → Config (ZMod (n+2)) d → ℂ) (Δ : ℕ → ℝ)
    (hfinite : ∀ᶠ n in atTop,
      (P n).IsHermitian ∧ P n*P n=P n ∧ (P n).mulVec (ψ n)=ψ n ∧ squaredMass (ψ n)=1 ∧
      (∀ w, (P n).mulVec w=w →
        (LTI.PeriodicCertificate.total (periodicBond h 1 (ht n))).mulVec w=0) ∧
      0≤Δ n ∧ (Δ n:ℂ) • (1-P n)≤LTI.PeriodicCertificate.total (periodicBond h 1 (ht n)))
    (heigen : ∀ᶠ n in atTop, 0<Δ n ∧ v n≠0 ∧
      (LTI.PeriodicCertificate.total (periodicBond h 1 (ht n))).mulVec (v n)=(Δ n:ℂ) • v n)
    (hpositive : 0<localGap h ω → ∀ ε>0, ∃ N : ℕ, ∀ n≥N,
      localGap h ω-ε≤primalValue h n) :
    Tendsto (primalValue h) atTop (𝓝 (localGap h ω)) ∧
      Tendsto Δ atTop (𝓝 (localGap h ω)) := by
  let g := localGap h ω
  have hg : 0≤g := LTI.PhysicalRayleighUpper.localGapNonneg h hp ω hω hne
  have hlower := actualLower h hp hh hcap g hg hpositive
  have hupper := LTI.PhysicalRayleighUpper.actualPeriodicInfUpper h hp ω hω hu hne ht P ψ Δ hfinite
  have hs (m : ℕ) : ∀ᶠ n in atTop, primalValue h (m+3)≤Δ n := by
    filter_upwards [heigen, eventually_ge_atTop (2*(m+3)+1)] with n hn hN
    exact LTI.ActualSDP.optimalPeriodicSoundness h hp hh hcap (m+3) (n+2)
      (by omega) (by omega) (ht n) (Δ n) hn.1 (v n) hn.2.1 hn.2.2
  have hshift : ∀ ε>0, ∃ N : ℕ, ∀ n≥N, g-ε≤primalValue h (n+3) := by
    intro ε hε
    obtain ⟨N,hN⟩ := hlower ε hε
    exact ⟨N,fun n hn => hN (n+3) (by omega)⟩
  obtain ⟨hγ,hΔ⟩ := LTI.ConvergenceAssembly.qualitativeSandwich g
    (fun m => primalValue h (m+3)) Δ hs hupper hshift
  refine ⟨?_,hΔ⟩
  rw [Metric.tendsto_atTop] at hγ ⊢
  intro ε hε
  obtain ⟨N,hN⟩ := hγ ε hε
  refine ⟨N+3,?_⟩
  intro n hn
  have h := hN (n-3) (by omega)
  have he : n-3+3=n := by omega
  simpa only [he] using h
end LTI.PhysicalConvergence

#print axioms LTI.PhysicalConvergence.positiveLowerAlong
#print axioms LTI.PhysicalConvergence.positiveLower
#print axioms LTI.PhysicalConvergence.positiveLowerOddVolumes
#print axioms LTI.PhysicalConvergence.actualLower
#print axioms LTI.PhysicalConvergence.actualSandwich
