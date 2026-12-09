import LTI.PhysicalSpectralData
import LTI.PhysicalConvergence
import LTI.LocalTestExistence

/-! The positive-gap convergence input is the isolated physical sewing
lower bound. The finite positive spectrum and minimality are constructed. -/
open Filter
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.SpectralConvergenceBridge
open LTI.Chain (CenteredFamily InfiniteFF)
open LTI.PhysicalPeriodicBond (Mat Config periodicBond)
open LTI.PhysicalRayleighUpper (LocalTest localGap testMass)
open LTI.PhysicalSpectralData (nontrivialRingStep)
variable {d D : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype D] [DecidableEq D]
set_option maxHeartbeats 4000000

theorem convergenceWithActualSpectrum (A : LTI.Transfer.Tensor d D)
    (h : Mat (d × d)) (hp : h.PosSemidef) (hh : h≠0) (hcap : h*h≤h)
    (hA : LTI.MPS.Annihilates h (fun x : d × d => A x.1*A x.2))
    (G : Mat (D × D))
    (hG : Tendsto (fun n : ℕ => (LTI.Transfer.transfer A)^n) atTop (𝓝 G))
    (htr : Matrix.trace G=1)
    (ω : CenteredFamily d) (hω : InfiniteFF h ω)
    (hu : ∀ F : CenteredFamily d, InfiniteFF h F → F=ω)
    (hpositive : 0<localGap h ω → ∀ ε>0, ∃ N : ℕ, ∀ n≥N,
      localGap h ω-ε≤LTI.ExactSDP.primalValue h n) :
    let H := fun n : ℕ => LTI.PeriodicCertificate.total
      (periodicBond h 1 (nontrivialRingStep n))
    ∃ Δ : ℕ → ℝ,
      (∀ n, 0<Δ n ∧ ∃ v : Config (ZMod (n+2)) d → ℂ,
        v≠0 ∧ (H n).mulVec v=(Δ n:ℂ) • v) ∧
      (∀ (n : ℕ) (lam : ℝ) (w : Config (ZMod (n+2)) d → ℂ), 0<lam → w≠0 →
        (H n).mulVec w=(lam:ℂ) • w → Δ n≤lam) ∧
      Tendsto (LTI.ExactSDP.primalValue h) atTop (𝓝 (localGap h ω)) ∧
      Tendsto Δ atTop (𝓝 (localGap h ω)) := by
  dsimp only
  obtain ⟨P,ψ,v,Δ,hfinite,heigen,hmin⟩ :=
    LTI.PhysicalSpectralData.periodicDataFamily A h hp hh hA G hG htr
  have hne := LTI.LocalTestExistence.physicalTestExists h hp hh ω hω
  have he : ∀ᶠ n in atTop, 0<Δ n ∧ v n≠0 ∧
      (LTI.PeriodicCertificate.total (periodicBond h 1 (nontrivialRingStep n))).mulVec (v n)=(Δ n:ℂ) • v n :=
    Eventually.of_forall heigen
  obtain ⟨hγ,hΔ⟩ := LTI.PhysicalConvergence.actualSandwich h hp hh hcap ω hω hu hne
    nontrivialRingStep P ψ v Δ hfinite he hpositive
  refine ⟨Δ,?_,hmin,hγ,hΔ⟩
  intro n
  exact ⟨(heigen n).1,v n,(heigen n).2.1,(heigen n).2.2⟩
end LTI.SpectralConvergenceBridge

#print axioms LTI.SpectralConvergenceBridge.convergenceWithActualSpectrum
