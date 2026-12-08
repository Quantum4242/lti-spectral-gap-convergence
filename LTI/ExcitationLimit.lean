import LTI.LocalExcitationAssembly
import LTI.SewingLimit
import LTI.ConvergenceAssembly

/-! Discharge the limiting scalar inequalities from fixed finite
excitation sums. No uniformity in the buffer length of the excitation
coefficients is needed beyond their being fixed. -/
open Filter
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.ExcitationLimit
open LTI.Kraus (energy)
open LTI.LocalExcitationAssembly (variance excitationSumRayleigh excitationSumLimit)
open LTI.PeriodicMarginal (marginal)
variable {P X J D : Type*} [Fintype P] [DecidableEq P]
  [Fintype X] [DecidableEq X] [Fintype J] [Fintype D] [DecidableEq D]
abbrev Mat := Matrix P P ℂ
set_option maxHeartbeats 1000000

def sewnMoment (rho : Mat (P := P)) (A : J → X → Mat (P := P)) (H : Mat (P := P)) : ℝ :=
  ∑ j : J, ∑ i : X, energy rho ((A j i).conjTranspose*H*(A j i))

theorem fixedMomentLimit {Qn : ℕ → Type*} [∀ n, Fintype (Qn n)]
    (U : LTI.Transfer.Tensor P D) (B : (n : ℕ) → LTI.Transfer.Tensor (Qn n) D)
    (rho : Mat (P := P)) (hlim : Tendsto (fun n => marginal U (B n)) atTop (𝓝 rho))
    (A : J → X → Mat (P := P)) (H : Mat (P := P)) :
    Tendsto (fun n => sewnMoment (marginal U (B n)) A H) atTop (𝓝 (sewnMoment rho A H)) :=
  excitationSumLimit U B rho hlim A H

theorem firstSewingComparison {Qn : ℕ → Type*} [∀ n, Fintype (Qn n)]
    (U : LTI.Transfer.Tensor P D) (B : (n : ℕ) → LTI.Transfer.Tensor (Qn n) D)
    (rho H C : Mat (P := P)) (hlim : Tendsto (fun n => marginal U (B n)) atTop (𝓝 rho))
    (A : J → X → Mat (P := P)) (g a x b L e R : ℝ)
    (hg : 0≤g) (hp : rho.PosSemidef) (ht : Matrix.trace rho=1)
    (hH : H.PosSemidef) (hC : C≤1) (hzH : rho*H=0) (hzC : C*rho=0) (hzC' : rho*C=0)
    (hgap : ∀ j i, g*variance rho (A j i) ≤ energy rho ((A j i).conjTranspose*H*(A j i)))
    (hlo : ∀ᶠ n in atTop, a*x ≤ sewnMoment (marginal U (B n)) A C)
    (hhi : ∀ᶠ n in atTop, sewnMoment (marginal U (B n)) A H ≤ b*L*e+R) :
    a*g*x≤b*L*e+R := by
  have h := excitationSumRayleigh rho H C A g hg hp ht hH hC hzH hzC hzC' hgap
  exact LTI.SewingLimit.firstMomentLimit g a x b L e R _ _ hg
    _ _ (fixedMomentLimit U B rho hlim A H) (fixedMomentLimit U B rho hlim A C)
    hlo hhi h.1

theorem secondSewingComparison {Qn : ℕ → Type*} [∀ n, Fintype (Qn n)]
    (U : LTI.Transfer.Tensor P D) (B : (n : ℕ) → LTI.Transfer.Tensor (Qn n) D)
    (rho H C : Mat (P := P)) (hlim : Tendsto (fun n => marginal U (B n)) atTop (𝓝 rho))
    (A : J → X → Mat (P := P)) (g a b R L F : ℝ)
    (hg : 0≤g) (hp : rho.PosSemidef) (ht : Matrix.trace rho=1)
    (hH : H.PosSemidef) (hC : C≤1) (hzH : rho*H=0) (hzC : C*rho=0) (hzC' : rho*C=0)
    (hgap : ∀ j i, g*variance rho (A j i) ≤ energy rho ((A j i).conjTranspose*H*(A j i)))
    (ar br cr : ℕ → ℝ)
    (ha : Tendsto ar atTop (𝓝 a)) (hb : Tendsto br atTop (𝓝 b)) (hc : Tendsto cr atTop (𝓝 R))
    (hlo : ∀ᶠ n in atTop, ar n*L ≤ sewnMoment (marginal U (B n)) A H)
    (hhi : ∀ᶠ n in atTop, sewnMoment (marginal U (B n)) A (H*H) ≤ 
      (Real.sqrt (br n*(L*F+2))+Real.sqrt (cr n))^2) :
    g*a*L≤(Real.sqrt (b*(L*F+2))+Real.sqrt R)^2 := by
  have h := excitationSumRayleigh rho H C A g hg hp ht hH hC hzH hzC hzC' hgap
  exact LTI.SewingLimit.secondMomentLimit g a b R L F _ _ hg ar br cr _ _
    ha hb hc (fixedMomentLimit U B rho hlim A H) (fixedMomentLimit U B rho hlim A (H*H)) hlo hhi h.2

end LTI.ExcitationLimit

#print axioms LTI.ExcitationLimit.fixedMomentLimit
#print axioms LTI.ExcitationLimit.firstSewingComparison
#print axioms LTI.ExcitationLimit.secondSewingComparison
