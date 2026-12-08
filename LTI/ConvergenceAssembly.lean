import LTI.SewingLimit
open Filter
open scoped Topology
namespace LTI.ConvergenceAssembly
set_option maxHeartbeats 1000000

/-- Ordered limit: choose endpoint window before the chain tends to infinity.
No uniform estimate of the boundary constant in window length is needed. -/
theorem fixedWindowApproximation (g : ℝ) (γ : ℕ → ℝ)
    (a b t C : ℕ → ℝ) (L : ℕ → ℕ → ℝ)
    (hg : 0 ≤ g) (hb : ∀ m, 0 < b m) (ht : ∀ m, 0 < t m)
    (hC : ∀ m, 0 ≤ C m)
    (haLim : Tendsto a atTop (𝓝 1)) (hbLim : Tendsto b atTop (𝓝 1))
    (htLim : Tendsto t atTop (𝓝 0))
    (hL : ∀ m, Tendsto (L m) atTop atTop)
    (hbound : ∀ m, ∀ᶠ n in atTop,
      0 < L m n ∧ 0 ≤ L m n * γ n + 2 ∧
      g * a m * L m n ≤
        (Real.sqrt (b m * (L m n * γ n + 2)) + Real.sqrt (C m))^2) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, g-ε ≤ γ n := by
  let B : ℕ → ℝ := fun m => (1+t m)*b m
  have hB (m : ℕ) : 0 < B m := mul_pos (by linarith [ht m]) (hb m)
  have hBLim : Tendsto B atTop (𝓝 1) := by
    have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h := (hconst.add htLim).mul hbLim
    simpa [B] using h
  let c : ℕ → ℝ := fun m => a m / B m * g
  have hcLim : Tendsto c atTop (𝓝 g) := by
    have h := (haLim.div hBLim (one_ne_zero : (1:ℝ) ≠ 0)).mul_const g
    simpa [c] using h
  intro ε hε
  obtain ⟨m₀,hm₀⟩ := Metric.tendsto_atTop.mp hcLim (ε/2) (by positivity)
  have hm : |c m₀-g| < ε/2 := by
    simpa [Real.dist_eq] using hm₀ m₀ le_rfl
  have hclose : g-ε/2 < c m₀ := by
    have h := (abs_lt.mp hm).1
    linarith
  let K := 2 + (1+(t m₀)⁻¹)*C m₀/B m₀
  have hK : 0 ≤ K := by
    dsimp [K]
    exact add_nonneg (by norm_num) (div_nonneg (mul_nonneg (add_nonneg zero_le_one (inv_nonneg.mpr (ht m₀).le)) (hC m₀)) (hB m₀).le)
  have hlarge : ∀ᶠ n in atTop, (2*K/ε) ≤ L m₀ n :=
    (hL m₀).eventually (eventually_ge_atTop (2*K/ε))
  have hfinal : ∀ᶠ n in atTop, g-ε ≤ γ n := by
    filter_upwards [hbound m₀,hlarge] with n hn hl
    obtain ⟨hpos,hF,hineq⟩ := hn
    have hlin := LTI.SewingLimit.fixedWindowLinearLower g (a m₀) (b m₀)
      (C m₀) (L m₀ n) (γ n) (t m₀) (hb m₀) (hC m₀) hpos (ht m₀) hF hineq
    have he : c m₀ - K/(L m₀ n) ≤ γ n := by
      have hid : c m₀ - K/(L m₀ n) =
          a m₀/((1+t m₀)*b m₀)*g-2/(L m₀ n)-
          ((1+(t m₀)⁻¹)*C m₀)/(((1+t m₀)*b m₀)*(L m₀ n)) := by
        dsimp [c,K,B]
        field_simp [ne_of_gt (hB m₀), ne_of_gt hpos,
          ne_of_gt (hb m₀), ne_of_gt (ht m₀), show 1+t m₀ ≠ 0 by linarith [ht m₀]] <;> ring
      rw [hid]
      exact hlin
    have herr : K/(L m₀ n) ≤ ε/2 := by
      apply (div_le_iff₀ hpos).mpr
      have h := (div_le_iff₀ hε).mp hl
      nlinarith only [h]
    linarith
  exact eventually_atTop.mp hfinal

theorem zeroGapConvergence (γ : ℕ → ℝ) (L : ℕ → ℝ)
    (hL : Tendsto L atTop atTop)
    (hlo : ∀ᶠ n in atTop, 0 < L n ∧ 0 ≤ L n*γ n+2)
    (hhi : ∀ n, γ n ≤ 0) : Tendsto γ atTop (𝓝 0) := by
  apply LTI.convergenceFromBounds γ 0 hhi
  intro ε hε
  have hlarge : ∀ᶠ n in atTop, 2/ε ≤ L n :=
    hL.eventually (eventually_ge_atTop (2/ε))
  have h : ∀ᶠ n in atTop, 0-ε ≤ γ n := by
    filter_upwards [hlo,hlarge] with n hn hbig
    have hh := (div_le_iff₀ hε).mp hbig
    have hmul : L n * (0-ε) ≤ L n * γ n := by nlinarith only [hh,hn.2]
    exact le_of_mul_le_mul_left hmul hn.1
  exact eventually_atTop.mp h

theorem qualitativeSandwich (g : ℝ) (γ Δ : ℕ → ℝ)
    (hsound : ∀ m, ∀ᶠ N in atTop, γ m ≤ Δ N)
    (hperiodic : ∀ ε > 0, ∀ᶠ N in atTop, Δ N ≤ g+ε)
    (hlower : ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, g-ε ≤ γ n) :
    Tendsto γ atTop (𝓝 g) ∧ Tendsto Δ atTop (𝓝 g) := by
  have hγ (m : ℕ) : γ m ≤ g := by
    by_contra hn
    have hp : 0 < (γ m-g)/2 := by linarith
    have he : ∀ᶠ N : ℕ in atTop, γ m ≤ g+(γ m-g)/2 := by
      filter_upwards [hsound m,hperiodic _ hp] with N h₁ h₂
      exact h₁.trans h₂
    obtain ⟨N,hh⟩ := (eventually_atTop.mp he)
    have hh' := hh N le_rfl
    linarith
  refine ⟨LTI.convergenceFromBounds γ g hγ hlower, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m,hm⟩ := hlower (ε/2) (by positivity)
  have he : ∀ᶠ N in atTop, dist (Δ N) g < ε := by
    filter_upwards [hsound m,hperiodic (ε/2) (by positivity)] with N h₁ h₂
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [hm m le_rfl]
  exact eventually_atTop.mp he
end LTI.ConvergenceAssembly

#print axioms LTI.ConvergenceAssembly.fixedWindowApproximation
#print axioms LTI.ConvergenceAssembly.zeroGapConvergence
#print axioms LTI.ConvergenceAssembly.qualitativeSandwich
