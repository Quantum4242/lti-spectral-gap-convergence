import LTI.Chain
import LTI.MPS
import LTI.LocalMoment

/-! Uniform local convergence over the entire finite FF state space.
No one-dimensional finite-ring kernel assumption is used. -/
open Filter
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.PeriodicGroundLimit
open LTI.Chain
variable {d : Type*} [Fintype d] [DecidableEq d]
set_option maxHeartbeats 1000000

theorem densityRestrictionEntry (N m : ℕ) (ρ : Op d (2*N+1))
    (hp : Positive ρ) (ht : Matrix.trace ρ=1) (x y : Word d (2*m+1)) :
    ‖centeredRestriction N ρ m x y‖ ≤ 1 := by
  by_cases hm : m ≤ N
  · obtain ⟨hpos,htrace⟩ := centeredRestrictionState N m ρ hp hm
    exact normalizedPositiveEntry _ hpos (htrace.trans ht) x y
  · rw [centeredRestrictionAbove N m ρ (by omega)]
    simp

theorem uniformGroundExpectation
    (h : Matrix (d × d) (d × d) ℂ) (ω : CenteredFamily d)
    (hunique : ∀ F : CenteredFamily d, InfiniteFF h F → F=ω)
    (m₀ : ℕ) (A : Op d (2*m₀+1)) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ρ : Op d (2*N+1),
      Positive ρ → Matrix.trace ρ=1 →
      (∀ m j, m ≤ N → j+1 < 2*m+1 →
        expectation (centeredRestriction N ρ m) (bond h (2*m+1) j)=0) →
      |expectation (centeredRestriction N ρ m₀) A-expectation (ω m₀) A| < ε := by
  classical
  by_contra! hn
  choose N hN ρ hp ht hff hbad using hn
  let R : ℕ → CenteredFamily d := fun n m => centeredRestriction (N n) (ρ n) m
  have hb (n m : ℕ) (x y : Word d (2*m+1)) : ‖R n m x y‖ ≤ 1 :=
    densityRestrictionEntry (N n) m (ρ n) (hp n) (ht n) x y
  have hstate (m : ℕ) : ∀ᶠ n in atTop, Positive (R n m) ∧ Matrix.trace (R n m)=1 := by
    filter_upwards [eventually_ge_atTop m] with n hn'
    obtain ⟨hpos,htr⟩ := centeredRestrictionState (N n) m (ρ n) (hp n) (hn'.trans (hN n))
    exact ⟨hpos,htr.trans (ht n)⟩
  have hcons (m : ℕ) : ∀ᶠ n in atTop, centerTrace m (R n (m+1))=R n m := by
    filter_upwards [eventually_ge_atTop (m+1)] with n hn'
    exact centeredRestrictionCons (N n) m (ρ n) (by have := hN n; omega)
  obtain ⟨F,φ,hφ,hlim,hFp,hFc⟩ := centeredLimitState R hb hstate hcons
  have hzero (m j : ℕ) (hj : j+1 < 2*m+1) :
      Tendsto (fun n => expectation (R n m) (bond h (2*m+1) j)) atTop (𝓝 0) := by
    have he : ∀ᶠ n in atTop, expectation (R n m) (bond h (2*m+1) j)=0 := by
      filter_upwards [eventually_ge_atTop m] with n hn'
      exact hff n m j (hn'.trans (hN n)) hj
    exact tendsto_const_nhds.congr' (he.mono fun n hn' => hn'.symm)
  have hF : InfiniteFF h F := ⟨⟨hFp,hFc⟩,fun m j hj =>
    centeredExpectationZero R F φ hφ hlim m (bond h (2*m+1) j) (hzero m j hj)⟩
  have hEq : F=ω := hunique F hF
  let S : Set (CenteredFamily d) := {G | ε ≤ |expectation (G m₀) A-expectation (ω m₀) A|}
  have hclosed : IsClosed S :=
    isClosed_le continuous_const ((centeredExpectationContinuous m₀ A).sub continuous_const).abs
  have hmem : F∈S := limitClosedConstraint R F φ hφ hlim S hclosed
    (Eventually.of_forall (fun n => hbad n))
  change ε ≤ |expectation (F m₀) A-expectation (ω m₀) A| at hmem
  rw [hEq,sub_self,abs_zero] at hmem
  exact (not_le_of_gt hε) hmem

theorem rayleighLimit (Δ E V : ℕ → ℝ) (e v : ℝ) (hv : 0 < v)
    (he : Tendsto E atTop (𝓝 e)) (hm : Tendsto V atTop (𝓝 v))
    (hR : ∀ᶠ n in atTop, Δ n*V n≤E n) :
    ∀ ε > 0, ∀ᶠ n in atTop, Δ n≤e/v+ε := by
  intro ε hε
  have hp : ∀ᶠ n in atTop, 0 < V n := hm.eventually (lt_mem_nhds hv)
  have hlim := he.div hm (ne_of_gt hv)
  have hclose : ∀ᶠ n in atTop, E n/V n < e/v+ε :=
    hlim.eventually (gt_mem_nhds (by linarith : e/v < e/v+ε))
  filter_upwards [hp,hR,hclose] with n hn hR' hc
  exact ((le_div_iff₀ hn).mpr (by simpa only [mul_comm] using hR')).trans hc.le

theorem variationalInfUpper {B : Type*} (Δ : ℕ → ℝ) (E V : B → ℝ)
    (hB : ∃ b : B, 0 < V b)
    (hbounded : BddBelow {x : ℝ | ∃ b : B, 0 < V b ∧ x=E b/V b})
    (hR : ∀ b : B, 0 < V b → ∀ ε > 0, ∀ᶠ n in atTop, Δ n≤E b/V b+ε) :
    ∀ (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, Δ n ≤ (sInf {x : ℝ | ∃ b : B, 0 < V b ∧ x=E b/V b})+ε := by
  intro ε hε
  let S := {x : ℝ | ∃ b : B, 0 < V b ∧ x=E b/V b}
  have hne : S.Nonempty := by
    obtain ⟨b,hb⟩ := hB
    exact ⟨_,b,hb,rfl⟩
  have hlt : sInf S < sInf S+ε/2 := by linarith
  have hex : ∃ x ∈ S, x < sInf S+ε/2 := by
    by_contra! hn
    have h := le_csInf hne hn
    linarith
  obtain ⟨x,hx,hsmall⟩ := hex
  obtain ⟨b,hv,rfl⟩ := hx
  filter_upwards [hR b hv (ε/2) (by positivity)] with n hn
  change Δ n ≤ (sInf S)+ε
  linarith
end LTI.PeriodicGroundLimit

#print axioms LTI.PeriodicGroundLimit.densityRestrictionEntry
#print axioms LTI.PeriodicGroundLimit.uniformGroundExpectation
#print axioms LTI.PeriodicGroundLimit.rayleighLimit
#print axioms LTI.PeriodicGroundLimit.variationalInfUpper
