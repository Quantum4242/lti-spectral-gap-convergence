import LTI.SDPAlternative
import LTI.ExactSDP

/-! Specialization of the matrix alternative to the exact LTI SDP. -/
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.SDPStrongDual
open LTI.Kraus (energy)
open LTI.SDPCone (tr)
open LTI.Chain (Op Word expectation expectationTrace LocallyTI traceFirst traceLast liftAlong bond)
open LTI.ParentHamiltonian (liftFirst liftLast)
open LTI.ExactSDP (DualFeasible PrimalFeasible primalSlack objective dualValue primalValue)
variable {d I : Type*} [Fintype d] [DecidableEq d] [Fintype I] [DecidableEq I]
abbrev Mat (I : Type*) := Matrix I I ℂ
set_option maxHeartbeats 1000000

def difference {n : ℕ} (Y : Op d n) : Op d (n+1) := liftFirst Y-liftLast Y

theorem liftAdd {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X]
    (e : X × Y ≃ Z) (A B : Matrix Y Y ℂ) : liftAlong e (A+B)=liftAlong e A+liftAlong e B := by
  ext x y
  by_cases h : (e.symm x).1=(e.symm y).1 <;> simp [liftAlong,h]

theorem liftScale {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X]
    (e : X × Y ≃ Z) (t : ℝ) (A : Matrix Y Y ℂ) : liftAlong e (t • A)=t • liftAlong e A := by
  ext x y
  by_cases h : (e.symm x).1=(e.symm y).1 <;> simp [liftAlong,h]

theorem liftZero {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X]
    (e : X × Y ≃ Z) : liftAlong e (0 : Matrix Y Y ℂ)=0 := by
  ext x y
  simp [liftAlong]

theorem differenceAdd {n : ℕ} (A B : Op d n) : difference (A+B)=difference A+difference B := by
  unfold difference liftFirst liftLast
  rw [liftAdd,liftAdd]
  abel

theorem differenceScale {n : ℕ} (t : ℝ) (A : Op d n) : difference (t • A)=t • difference A := by
  unfold difference liftFirst liftLast
  rw [liftScale,liftScale,smul_sub]

theorem differenceHermitian {n : ℕ} (A : Op d n) (hA : A.IsHermitian) : (difference A).IsHermitian := by
  change (liftFirst A-liftLast A).conjTranspose=liftFirst A-liftLast A
  unfold liftFirst liftLast
  rw [Matrix.conjTranspose_sub,LTI.ParentWindowGap.liftAdjoint,LTI.ParentWindowGap.liftAdjoint,hA.eq]

def differenceSubspace (d : Type*) [Fintype d] [DecidableEq d] (n : ℕ) : Submodule ℝ (Op d (n+1)) where
  carrier := {B | ∃ Y : Op d n, Y.IsHermitian ∧ difference Y=B}
  zero_mem' := by
    refine ⟨0,by simp [Matrix.IsHermitian],?_⟩
    unfold difference liftFirst liftLast
    rw [liftZero,liftZero,sub_self]
  add_mem' := by
    rintro A B ⟨Y,hY,rfl⟩ ⟨Z,hZ,rfl⟩
    exact ⟨Y+Z,hY.add hZ,differenceAdd Y Z⟩
  smul_mem' := by
    rintro t A ⟨Y,hY,rfl⟩
    refine ⟨t • Y,?_,differenceScale t Y⟩
    change (((t : ℂ) • Y)).conjTranspose=((t : ℂ) • Y)
    simp [Matrix.conjTranspose_smul,hY.eq]

theorem differenceTrace {n : ℕ} (A : Op d n) : tr (difference A)=0 := by
  have hti : LocallyTI (1 : Op d (n+1)) := by
    change traceFirst (1 : Op d (n+1))=traceLast (1 : Op d (n+1))
    ext x y
    by_cases he : x=y
    · subst y
      simp [traceFirst,traceLast,Matrix.one_apply]
    · have hc (b : d) : (Fin.cons b x : Word d (n+1)) ≠ Fin.cons b y := by
        intro h
        exact he (by simpa using congrArg Fin.tail h)
      have hs (b : d) : (Fin.snoc x b : Word d (n+1)) ≠ Fin.snoc y b := by
        intro h
        exact he (by simpa using congrArg Fin.init h)
      simp [traceFirst,traceLast,Matrix.one_apply,hc,hs]
  have h := LTI.ExactSDP.coboundaryZero (1 : Op d (n+1)) hti A
  rw [expectationTrace,Matrix.one_mul] at h
  exact h

theorem differenceSubspaceTrace (n : ℕ) : ∀ A∈differenceSubspace d n, tr A=0 := by
  rintro A ⟨Y,hY,rfl⟩
  exact differenceTrace Y

theorem differenceSubspaceHermitian (n : ℕ) : ∀ A∈differenceSubspace d n, A.IsHermitian := by
  rintro A ⟨Y,hY,rfl⟩
  exact differenceHermitian Y hY

theorem adjointFirst {n : ℕ} (ρ : Op d (n+1)) : (traceFirst ρ).conjTranspose=traceFirst ρ.conjTranspose := by
  ext x y
  simp [traceFirst,Matrix.conjTranspose_apply,star_sum]

theorem adjointLast {n : ℕ} (ρ : Op d (n+1)) : (traceLast ρ).conjTranspose=traceLast ρ.conjTranspose := by
  ext x y
  simp [traceLast,Matrix.conjTranspose_apply,star_sum]

theorem hermitianTraceSquareZero (A : Mat I) (hA : A.IsHermitian) (hz : energy A A=0) : A=0 := by
  have hp : (A.conjTranspose*A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have ht : (Matrix.trace (A.conjTranspose*A)).re=0 := by
    rw [hA.eq]
    exact hz
  have htC : Matrix.trace (A.conjTranspose*A)=0 := by
    rw [LTI.PerronCompact.psdTraceReal _ hp,ht,Complex.ofReal_zero]
  have hzero : A.conjTranspose*A=0 := hp.trace_eq_zero_iff.mp htC
  ext i j
  have hj := congrArg (fun B : Mat I => (B j j).re) hzero
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.zero_apply] at hj
  have hs : (∑ k : I, ‖A k j‖^2)=0 := by
    have he : (∑ k : I, ‖A k j‖^2) =
        (∑ k : I, star (A k j)*A k j).re := by
      change _ = Complex.reLm _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Complex.mul_re]
      ring
    rw [he]
    exact hj
  have hi : ‖A i j‖^2 ≤ 0 := by
    rw [← hs]
    exact Finset.single_le_sum (f := fun k : I => ‖A k j‖^2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  have hn : ‖A i j‖=0 := by nlinarith [norm_nonneg (A i j)]
  exact norm_eq_zero.mp hn

theorem annihilatorIffLTI {n : ℕ} (ρ : Op d (n+1)) (hρ : ρ.IsHermitian) :
    (∀ A∈differenceSubspace d n, energy ρ A=0) ↔ LocallyTI ρ := by
  constructor
  · intro hann
    let D := traceFirst ρ-traceLast ρ
    have hd : D.IsHermitian := by
      change D.conjTranspose=D
      dsimp [D]
      rw [Matrix.conjTranspose_sub,adjointFirst,adjointLast,hρ.eq]
    have h := hann (difference D) ⟨D,hd,rfl⟩
    change expectation ρ (liftFirst D-liftLast D)=0 at h
    rw [LTI.ExactSDP.expectationSub,LTI.ParentWindowGap.firstExpectation,LTI.ParentWindowGap.lastExpectation] at h
    have he : energy D D=0 := by
      change energy (traceFirst ρ-traceLast ρ) D=0
      simp only [energy,Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re]
      simpa only [expectationTrace] using h
    exact sub_eq_zero.mp (hermitianTraceSquareZero D hd he)
  · intro hti A hA
    obtain ⟨Y,_,rfl⟩ := hA
    exact LTI.ExactSDP.coboundaryZero ρ hti Y

theorem lowerBoundCertificate (h : Matrix (d × d) (d × d) ℂ) (n : ℕ)
    (hh : (bond h (n+1) 0).PosSemidef)
    (hC : (objective h n).IsHermitian)
    (R₀ : Op d (n+1)) (hR₀ : DualFeasible h n R₀)
    (γ : ℝ) (hlow : ∀ ρ, DualFeasible h n ρ → γ ≤ expectation ρ (objective h n)) :
    PrimalFeasible h n γ := by
  let H := bond h (n+1) 0
  let B := objective h n - (γ : ℂ) • H
  let S := differenceSubspace d n
  have hB : B.IsHermitian := by
    change B.conjTranspose=B
    dsimp [B,H]
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,hC.eq,hh.isHermitian.eq]
    simp
  have ha₀ := (annihilatorIffLTI R₀ hR₀.1.isHermitian).mpr hR₀.2.1
  have hn₀ : energy R₀ H=1 := hR₀.2.2
  have hcone := LTI.SDPAlternative.lowerBoundInCone S (differenceSubspaceTrace (d := d) n)
    (differenceSubspaceHermitian (d := d) n) H B R₀ hh hB hR₀.1 ha₀ hn₀ (by
    intro R hR ha hn
    have hti := (annihilatorIffLTI R hR.isHermitian).mp ha
    have hfeas : DualFeasible h n R := ⟨hR,hti,hn⟩
    change expectation R (objective h n-(γ : ℂ) • H) ≥ 0
    rw [LTI.ExactSDP.expectationSub,LTI.ExactSDP.expectationScaleRight,show expectation R H=1 from hn,mul_one]
    exact sub_nonneg.mpr (hlow R hfeas))
  obtain ⟨P,hP,hPS⟩ := hcone
  obtain ⟨Y,hY,hYP⟩ := hPS
  refine ⟨-Y,hY.neg,?_⟩
  have hneg : difference (-Y) = -difference Y := by
    simpa using differenceScale (-1) Y
  have hslack : primalSlack h n γ (-Y)=P := by
    unfold primalSlack
    change B+liftFirst (-Y)-liftLast (-Y)=P
    calc
      _ = B+difference (-Y) := by unfold difference; abel
      _ = B-difference Y := by rw [hneg,sub_eq_add_neg]
      _ = P := by rw [hYP]; abel
  rw [hslack]
  exact hP

theorem strongDuality (h : Matrix (d × d) (d × d) ℂ) (n : ℕ)
    (hh : (bond h (n+1) 0).PosSemidef) (hC : (objective h n).IsHermitian)
    (R₀ : Op d (n+1)) (hR₀ : DualFeasible h n R₀)
    (hbdd : BddBelow {x : ℝ | ∃ ρ : Op d (n+1), DualFeasible h n ρ ∧ x=expectation ρ (objective h n)}) :
    primalValue h n=dualValue h n ∧ PrimalFeasible h n (dualValue h n) := by
  have hlower (ρ : Op d (n+1)) (hr : DualFeasible h n ρ) : dualValue h n ≤ expectation ρ (objective h n) := by
    unfold dualValue
    exact csInf_le hbdd ⟨ρ,hr,rfl⟩
  have hcert := lowerBoundCertificate h n hh hC R₀ hR₀ (dualValue h n) hlower
  have hprBdd : BddAbove {γ : ℝ | PrimalFeasible h n γ} :=
    ⟨expectation R₀ (objective h n),fun γ hg => LTI.ExactSDP.weakDuality h n R₀ hR₀ γ hg⟩
  refine ⟨le_antisymm (LTI.ExactSDP.primalBelowDual h n ⟨R₀,hR₀⟩ ⟨_,hcert⟩) ?_,hcert⟩
  unfold primalValue
  exact le_csSup hprBdd hcert
end LTI.SDPStrongDual

#print axioms LTI.SDPStrongDual.liftAdd
#print axioms LTI.SDPStrongDual.liftScale
#print axioms LTI.SDPStrongDual.liftZero
#print axioms LTI.SDPStrongDual.differenceAdd
#print axioms LTI.SDPStrongDual.differenceScale
#print axioms LTI.SDPStrongDual.differenceHermitian
#print axioms LTI.SDPStrongDual.differenceTrace
#print axioms LTI.SDPStrongDual.differenceSubspaceTrace
#print axioms LTI.SDPStrongDual.differenceSubspaceHermitian
#print axioms LTI.SDPStrongDual.adjointFirst
#print axioms LTI.SDPStrongDual.adjointLast
#print axioms LTI.SDPStrongDual.hermitianTraceSquareZero
#print axioms LTI.SDPStrongDual.annihilatorIffLTI
#print axioms LTI.SDPStrongDual.lowerBoundCertificate
#print axioms LTI.SDPStrongDual.strongDuality
