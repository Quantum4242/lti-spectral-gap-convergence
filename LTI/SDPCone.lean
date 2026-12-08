import LTI.PerronCompact
import LTI.Kraus
import Mathlib.Analysis.LocallyConvex.Separation

/-! Closed positive cone plus a trace-zero real subspace. -/
open Filter
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.SDPCone
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Mat (I : Type*) := Matrix I I ℂ
set_option maxHeartbeats 1000000

def tr (A : Mat I) : ℝ := (Matrix.trace A).re

theorem trContinuous : Continuous (tr : Mat I → ℝ) :=
  Complex.continuous_re.comp LTI.PerronCompact.traceContinuous

theorem trAdd (A B : Mat I) : tr (A+B)=tr A+tr B := by
  simp [tr, Matrix.trace_add]

theorem trSub (A B : Mat I) : tr (A-B)=tr A-tr B := by
  simp [tr, Matrix.trace_sub]

theorem trScale (a : ℝ) (A : Mat I) : tr (a • A)=a*tr A := by
  change tr ((a : ℂ) • A)=_
  simp [tr, Matrix.trace_smul, smul_eq_mul, Complex.mul_re]

theorem realScalePositive (a : ℝ) (ha : 0 ≤ a) (P : Mat I) (hp : P.PosSemidef) :
    (a • P).PosSemidef := by
  change (((a : ℂ) • P)).PosSemidef
  exact hp.smul (Complex.nonneg_iff.mpr ⟨by simpa using ha, by simp⟩)

theorem psdEntryBound (P : Mat I) (hp : P.PosSemidef) (i j : I) : ‖P i j‖ ≤ tr P := by
  by_cases hz : P = 0
  · simp [hz,tr]
  let t : ℝ := tr P
  have ht : 0 < t := LTI.PerronCompact.psdTracePositive P hp hz
  let Q : Mat I := t⁻¹ • P
  have hq : Q.PosSemidef := realScalePositive t⁻¹ (inv_nonneg.mpr ht.le) P hp
  have htr : tr Q=1 := by
    change tr (t⁻¹ • P)=1
    rw [trScale]
    exact inv_mul_cancel₀ (ne_of_gt ht)
  have htc : Matrix.trace Q = 1 := by
    rw [LTI.PerronCompact.psdTraceReal Q hq, show (Matrix.trace Q).re=1 from htr]
    simp
  have hentry := LTI.PerronCompact.densityEntry Q hq htc i j
  have hback : P=t • Q := by
    dsimp [Q]
    rw [smul_smul,mul_inv_cancel₀ (ne_of_gt ht),one_smul]
  calc
    ‖P i j‖ = t*‖Q i j‖ := by
      rw [hback]
      change ‖(t : ℂ)*Q i j‖=_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    _ ≤ t*1 := mul_le_mul_of_nonneg_left hentry ht.le
    _ = tr P := by simp [t]

def traceSlice (R : ℝ) : Set (Mat I) := {P | P.PosSemidef ∧ tr P≤R}

theorem traceSliceCompact (R : ℝ) : IsCompact (traceSlice (I := I) R) := by
  let S : Set (Mat I) := Set.pi Set.univ (fun _ : I =>
    Set.pi Set.univ (fun _ : I => Metric.closedBall (0 : ℂ) R))
  have hc : IsCompact S := isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_closedBall _ _))
  have hclosed : IsClosed (traceSlice (I := I) R) :=
    Matrix.posSemidef_is_closed.inter (isClosed_le trContinuous continuous_const)
  refine hc.of_isClosed_subset hclosed ?_
  intro P hP
  change P.PosSemidef ∧ tr P≤R at hP
  change ∀ i : I, i∈(Set.univ : Set I) → ∀ j : I, j∈(Set.univ : Set I) → P i j∈Metric.closedBall (0:ℂ) R
  intro i _ j _
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (psdEntryBound P hP.1 i j).trans hP.2

def conePlus (S : Submodule ℝ (Mat I)) : Set (Mat I) :=
  {A | ∃ P : Mat I, P.PosSemidef ∧ A-P ∈ S}

theorem positiveMem (S : Submodule ℝ (Mat I)) (P : Mat I) (hp : P.PosSemidef) :
    P∈conePlus S := ⟨P,hp,by simp⟩

theorem subspaceMem (S : Submodule ℝ (Mat I)) (A : Mat I) (ha : A∈S) : A∈conePlus S :=
  ⟨0,Matrix.PosSemidef.zero,by simpa using ha⟩

theorem conePlusScale (S : Submodule ℝ (Mat I)) (A : Mat I) (ha : A∈conePlus S) (t : ℝ) (ht : 0≤t) :
    t • A ∈ conePlus S := by
  obtain ⟨P,hp,hs⟩ := ha
  exact ⟨t • P,realScalePositive t ht P hp,by rw [← smul_sub]; exact S.smul_mem t hs⟩

theorem conePlusConvex (S : Submodule ℝ (Mat I)) : Convex ℝ (conePlus S) := by
  intro A hA B hB a b ha hb hab
  obtain ⟨P,hp,hps⟩ := hA
  obtain ⟨Q,hq,hqs⟩ := hB
  refine ⟨a • P+b • Q,(realScalePositive a ha P hp).add (realScalePositive b hb Q hq),?_⟩
  have he : a • A+b • B-(a • P+b • Q)=a • (A-P)+b • (B-Q) := by simp only [smul_sub]; abel
  rw [he]
  exact S.add_mem (S.smul_mem a hps) (S.smul_mem b hqs)

theorem conePlusClosed (S : Submodule ℝ (Mat I)) (ht : ∀ A∈S, tr A=0) :
    IsClosed (conePlus S) := by
  apply isSeqClosed_iff_isClosed.mp
  intro a A ha hlim
  choose p hp hsub using ha
  have htrace (n : ℕ) : tr (p n)=tr (a n) := by
    have h := ht (a n-p n) (hsub n)
    rw [trSub] at h
    linarith
  have htrlim : Tendsto (fun n => tr (a n)) atTop (𝓝 (tr A)) :=
    (trContinuous.tendsto A).comp hlim
  have hb : ∀ᶠ n in atTop, p n∈traceSlice (tr A+1) := by
    have he : ∀ᶠ n in atTop, tr (a n)<tr A+1 :=
      htrlim.eventually (gt_mem_nhds (by linarith : tr A < tr A+1))
    filter_upwards [he] with n hn
    exact ⟨hp n,(htrace n).trans_le hn.le⟩
  obtain ⟨P,hP,φ,hφ,hplim⟩ := (traceSliceCompact (I := I) (tr A+1)).tendsto_subseq' hb.frequently
  have hsubLim : Tendsto (fun n => a (φ n)-p (φ n)) atTop (𝓝 (A-P)) :=
    (hlim.comp hφ.tendsto_atTop).sub hplim
  have hSclosed : IsClosed (S : Set (Mat I)) := S.isClosed_of_finiteDimensional
  have hAs : A-P∈S := hSclosed.mem_of_tendsto hsubLim (Eventually.of_forall (fun n => hsub (φ n)))
  exact ⟨P,hP.1,hAs⟩

theorem coneSeparator (S : Submodule ℝ (Mat I)) (ht : ∀ A∈S, tr A=0)
    (B : Mat I) (hb : B∉conePlus S) :
    ∃ f : Mat I →L[ℝ] ℝ, f B < 0 ∧
      (∀ P : Mat I, P.PosSemidef → 0≤f P) ∧ (∀ A∈S, f A=0) := by
  obtain ⟨f,u,hf,hu⟩ := geometric_hahn_banach_point_closed
    (conePlusConvex S) (conePlusClosed S ht) hb
  have hu0 : u < 0 := by
    simpa using hu 0 (subspaceMem S 0 S.zero_mem)
  have hnon (P : Mat I) (hp : P∈conePlus S) : 0≤f P := by
    by_contra! hn
    let t : ℝ := (u-1)/(f P)
    have htpos : 0 < t := div_pos_of_neg_of_neg (by linarith) hn
    have h := hu (t • P) (conePlusScale S P hp t htpos.le)
    rw [map_smul,smul_eq_mul] at h
    have he : t*f P=u-1 := by dsimp [t]; field_simp [ne_of_lt hn]
    rw [he] at h
    linarith
  refine ⟨f,hf.trans hu0,fun P hp => hnon P (positiveMem S P hp),?_⟩
  intro A ha
  have h1 := hnon A (subspaceMem S A ha)
  have h2 := hnon (-A) (subspaceMem S (-A) (S.neg_mem ha))
  rw [map_neg] at h2
  linarith
end LTI.SDPCone

#print axioms LTI.SDPCone.trContinuous
#print axioms LTI.SDPCone.trAdd
#print axioms LTI.SDPCone.trSub
#print axioms LTI.SDPCone.trScale
#print axioms LTI.SDPCone.realScalePositive
#print axioms LTI.SDPCone.psdEntryBound
#print axioms LTI.SDPCone.traceSliceCompact
#print axioms LTI.SDPCone.positiveMem
#print axioms LTI.SDPCone.subspaceMem
#print axioms LTI.SDPCone.conePlusScale
#print axioms LTI.SDPCone.conePlusConvex
#print axioms LTI.SDPCone.conePlusClosed
#print axioms LTI.SDPCone.coneSeparator
