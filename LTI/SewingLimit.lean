import LTI
import Mathlib
open Filter
open scoped Topology
namespace LTI.SewingLimit
set_option maxHeartbeats 1000000

theorem firstMomentLimit (g a x b L e B E X : ℝ) (hg : 0≤g)
    (er xr : ℕ → ℝ) (he : Tendsto er atTop (𝓝 E)) (hx : Tendsto xr atTop (𝓝 X))
    (hlo : ∀ᶠ r in atTop, a*x≤xr r)
    (hhi : ∀ᶠ r in atTop, er r≤b*L*e+B)
    (hgap : g*X≤E) :
    a*g*x≤b*L*e+B := by
  have hl : a*x≤X := ge_of_tendsto hx hlo
  have hu : E≤b*L*e+B := le_of_tendsto he hhi
  calc
    a*g*x = g*(a*x) := by ring
    _ ≤ g*X := mul_le_mul_of_nonneg_left hl hg
    _ ≤ E := hgap
    _ ≤ _ := hu

theorem squareRootLimit (b c : ℕ → ℝ) (B C U : ℝ)
    (hb : Tendsto b atTop (𝓝 B)) (hc : Tendsto c atTop (𝓝 C)) :
    Tendsto (fun r => (Real.sqrt (b r*U)+Real.sqrt (c r))^2) atTop
      (𝓝 ((Real.sqrt (B*U)+Real.sqrt C)^2)) := by
  have hb' := (Real.continuous_sqrt.tendsto (B*U)).comp (hb.mul_const U)
  have hc' := (Real.continuous_sqrt.tendsto C).comp hc
  simpa only [Function.comp_def] using (hb'.add hc').pow 2

theorem secondMomentLimit (g a b C L F E E2 : ℝ) (hg : 0≤g)
    (ar br cr er e2r : ℕ → ℝ)
    (ha : Tendsto ar atTop (𝓝 a)) (hb : Tendsto br atTop (𝓝 b))
    (hc : Tendsto cr atTop (𝓝 C))
    (he : Tendsto er atTop (𝓝 E)) (he2 : Tendsto e2r atTop (𝓝 E2))
    (hlo : ∀ᶠ r in atTop, ar r*L≤er r)
    (hhi : ∀ᶠ r in atTop, e2r r≤(Real.sqrt (br r*(L*F+2))+Real.sqrt (cr r))^2)
    (hgap : g*E≤E2) : g*a*L≤(Real.sqrt (b*(L*F+2))+Real.sqrt C)^2 := by
  have hl : a*L≤E := le_of_tendsto_of_tendsto (ha.mul_const L) he hlo
  have hu : E2≤(Real.sqrt (b*(L*F+2))+Real.sqrt C)^2 :=
    le_of_tendsto_of_tendsto he2 (squareRootLimit br cr b C (L*F+2) hb hc) hhi
  calc
    g*a*L = g*(a*L) := by ring
    _ ≤ g*E := mul_le_mul_of_nonneg_left hl hg
    _ ≤ E2 := hgap
    _ ≤ _ := hu

theorem squareRootLower (g a b C L F : ℝ)
    (hg : 0≤g) (ha : 0≤a) (hb : 0<b) (hC : 0≤C) (hL : 0<L)
    (hF : 0≤L*F+2)
    (h : g*a*L≤(Real.sqrt (b*(L*F+2))+Real.sqrt C)^2) :
    (max 0 (Real.sqrt (g*a*L)-Real.sqrt C))^2/(b*L)-2/L≤F := by
  have hnon : 0≤Real.sqrt (b*(L*F+2))+Real.sqrt C := by positivity
  have hx := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq_eq_abs,abs_of_nonneg hnon] at hx
  have hroot : max 0 (Real.sqrt (g*a*L)-Real.sqrt C)≤Real.sqrt (b*(L*F+2)) :=
    max_le (Real.sqrt_nonneg _) (by linarith)
  have hsq := mul_self_le_mul_self (le_max_left 0 _) hroot
  have hprod : 0≤b*(L*F+2) := mul_nonneg hb.le hF
  have hsq' : (max 0 (Real.sqrt (g*a*L)-Real.sqrt C))^2≤b*(L*F+2) := by
    simpa only [pow_two,Real.mul_self_sqrt hprod] using hsq
  have hBL : 0<b*L := mul_pos hb hL
  apply (sub_le_iff_le_add).mpr
  apply (div_le_iff₀ hBL).mpr
  have hh : (F+2/L)*(b*L)=b*(L*F+2) := by field_simp [ne_of_gt hL] <;> ring
  rw [hh]
  exact hsq'

theorem youngRootBound (u v t : ℝ) (hu : 0≤u) (hv : 0≤v) (ht : 0<t) :
    (Real.sqrt u+Real.sqrt v)^2≤(1+t)*u+(1+t⁻¹)*v := by
  have htv : t*t⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt ht)
  have hp := sq_nonneg (t*Real.sqrt u-Real.sqrt v)
  have he : t*(((1+t)*u+(1+t⁻¹)*v)-(Real.sqrt u+Real.sqrt v)^2) =
      (t*Real.sqrt u-Real.sqrt v)^2 := by
    calc
      _ = t^2*u + (t*t⁻¹)*v - 2*t*Real.sqrt u*Real.sqrt v := by
        nlinarith only [Real.sq_sqrt hu, Real.sq_sqrt hv,
          congrArg (fun x : ℝ => t*x) (Real.sq_sqrt hu),
          congrArg (fun x : ℝ => t*x) (Real.sq_sqrt hv)]
      _ = _ := by
        rw [htv,one_mul]
        nlinarith only [Real.sq_sqrt hv, congrArg (fun x : ℝ => t^2*x) (Real.sq_sqrt hu)]
  have hh : 0≤t*(((1+t)*u+(1+t⁻¹)*v)-(Real.sqrt u+Real.sqrt v)^2) := by rw [he]; exact hp
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh ht)

theorem fixedWindowLinearLower (g a b C L F t : ℝ)
    (hb : 0<b) (hC : 0≤C) (hL : 0<L) (ht : 0<t) (hF : 0≤L*F+2)
    (h : g*a*L≤(Real.sqrt (b*(L*F+2))+Real.sqrt C)^2) :
    a/((1+t)*b)*g-2/L-((1+t⁻¹)*C)/(((1+t)*b)*L)≤F := by
  have h' := h.trans (youngRootBound (b*(L*F+2)) C t (mul_nonneg hb.le hF) hC ht)
  have hp : 0<(1+t)*b := mul_pos (by linarith) hb
  apply LTI.linearError g a ((1+t)*b) L F ((1+t⁻¹)*C) hp hL
  nlinarith only [h']

theorem dualInfLower {S : Type*} (f : S → ℝ) (hS : Nonempty S) (c : ℝ)
    (h : ∀ x, c≤f x) : c ≤ sInf (Set.range f) := by
  letI := hS
  apply le_csInf (Set.range_nonempty f)
  rintro _ ⟨x,rfl⟩
  exact h x
end LTI.SewingLimit

#print axioms LTI.SewingLimit.firstMomentLimit
#print axioms LTI.SewingLimit.squareRootLimit
#print axioms LTI.SewingLimit.secondMomentLimit
#print axioms LTI.SewingLimit.squareRootLower
#print axioms LTI.SewingLimit.youngRootBound
#print axioms LTI.SewingLimit.fixedWindowLinearLower
#print axioms LTI.SewingLimit.dualInfLower
