import LTI.PeriodicGroundRestriction
import LTI.PhysicalSeamBounds
import LTI.PeriodicRayleigh
import LTI.CenteredMPSSupport

/-! Periodic excitation energy on the full ring equals the fixed collar
energy; every bond outside the collar annihilates the excited vector. -/
open Filter
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.PhysicalRayleighBridge
open LTI.Chain (Word Op expectation CenteredFamily InfiniteFF bond)
open LTI.PhysicalPeriodicBond (Config Mat localEmbed localEntry bondSites periodicBond jointEmbed)
open LTI.PeriodicRingIndex (window)
open LTI.RingHamiltonianGeometry (arcSum totalAsArc arcSumAdd ringArcLift intervalRingLift)
open LTI.IntervalGeometry (intervalLift)
open LTI.PeriodicRayleigh (sesq)
open LTI.MPS (squaredMass)
variable {d : Type*} [Fintype d] [DecidableEq d]
set_option maxHeartbeats 3000000
section Embed
variable {S T G : Type*} [Fintype S] [Fintype T] [Fintype G]
  [DecidableEq S] [DecidableEq T] [DecidableEq G]
theorem localAdjoint (e : S ↪ G) (A : Mat (Config S d)) :
    (localEmbed e A).conjTranspose=localEmbed e A.conjTranspose := by
  classical
  ext x y
  rw [Matrix.conjTranspose_apply,localEntry,localEntry]
  by_cases h : ∀ i : G, i ∉ Set.range e → x i=y i
  · have hs : ∀ i : G, i ∉ Set.range e → y i=x i := fun i hi => (h i hi).symm
    simp only [if_pos h,if_pos hs,Matrix.conjTranspose_apply]
  · have hs : ¬ (∀ i : G, i ∉ Set.range e → y i=x i) := fun he => h (fun i hi => (he i hi).symm)
    simp only [if_neg h,if_neg hs,star_zero]
theorem disjointCommute (e : S ↪ G) (f : T ↪ G) (hd : ∀ a b, e a ≠ f b)
    (A : Mat (Config S d)) (B : Mat (Config T d)) :
    localEmbed e A*localEmbed f B=localEmbed f B*localEmbed e A := by
  classical
  rw [LTI.PhysicalPeriodicBond.disjointProduct e f hd A B]
  have he := LTI.PhysicalPeriodicBond.disjointLeft e f hd A
  have hf := LTI.PhysicalPeriodicBond.disjointRight e f hd B
  rw [he,hf,← LTI.PhysicalPeriodicBond.jointMul,
    ← LTI.SewingGauge.tensorBlockMul,Matrix.one_mul,Matrix.mul_one]
end Embed
section Quadratic
variable {X : Type*} [Fintype X] [DecidableEq X]
theorem excitationSesq (A H : Mat X) (v : X → ℂ) :
    sesq H (A.mulVec v) (A.mulVec v)=sesq (A.conjTranspose*H*A) v v := by
  unfold sesq
  rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]
theorem excitationMass (A : Mat X) (v : X → ℂ) :
    squaredMass (A.mulVec v)=(sesq (A.conjTranspose*A) v v).re := by
  have he := excitationSesq A (1 : Mat X) v
  unfold sesq at he
  rw [Matrix.one_mulVec,Matrix.mul_one,LTI.PeriodicRayleigh.massPair] at he
  exact_mod_cast congrArg Complex.re he
theorem scaleObservable (c : ℂ) (A : Mat X) (v : X → ℂ) :
    sesq (c • A) v v=c*sesq A v v := by
  simp only [sesq,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
theorem normalizeGround (H : Mat X) (v : X → ℂ) (hv : v ≠ 0) (hz : H.mulVec v=0) :
    ∃ u : X → ℂ, ∃ s : ℝ, 0<s ∧ v=(s:ℂ) • u ∧ squaredMass u=1 ∧ H.mulVec u=0 := by
  let s := Real.sqrt (squaredMass v)
  have hm : 0 < squaredMass v := LTI.BlockProjection.positiveMass v hv
  have hs : 0 < s := Real.sqrt_pos.2 hm
  have hs2 : s^2=squaredMass v := Real.sq_sqrt hm.le
  let u := ((s⁻¹ : ℝ) : ℂ) • v
  refine ⟨u,s,hs,?_,?_,?_⟩
  · have hsi : (s : ℂ) * ((s⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul,mul_inv_cancel₀ (ne_of_gt hs),Complex.ofReal_one]
    funext i
    change v i = (s : ℂ) * (((s⁻¹ : ℝ) : ℂ) * v i)
    rw [← mul_assoc,hsi,one_mul]
  · change squaredMass (((s⁻¹ : ℝ) : ℂ) • v)=1
    rw [LTI.PeriodicRayleigh.massScale,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),← hs2]
    field_simp [ne_of_gt hs]
  · dsimp [u]
    rw [Matrix.mulVec_smul,hz,smul_zero]
theorem sumAction {J : Type*} (S : Finset J) (H : J → Mat X) (v : X → ℂ)
    (hz : ∀ j∈S, (H j).mulVec v=0) : (∑ j∈S,H j).mulVec v=0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.sum_insert hj,Matrix.add_mulVec,hz j (Finset.mem_insert_self _ _)]
    rw [ih (fun i hi => hz i (Finset.mem_insert_of_mem hi)),add_zero]
end Quadratic
section Ring
variable (N : ℕ) [NeZero N]
theorem distantBondSites (l j : ℕ) (hl : l+2≤N) (hj : l+1≤j) (hjN : j<N)
    (ht : (1 : ZMod N)≠0) :
    ∀ a : Fin l, ∀ b : Bool, window N l (by omega) 1 a ≠ bondSites (j:ZMod N) 1 ht b := by
  intro a b hab
  have ha : a.val<l := a.isLt
  have hval := congrArg ZMod.val hab
  have he : (1+(a.val:ZMod N))=((1+a.val:ℕ):ZMod N) := by push_cast <;> rfl
  cases b
  · change (1+(a.val:ZMod N)).val=(j:ZMod N).val at hval
    rw [he,ZMod.val_natCast_of_lt (by omega : 1+a.val<N),ZMod.val_natCast_of_lt hjN] at hval
    omega
  · change (1+(a.val:ZMod N)).val=((j:ZMod N)+1).val at hval
    have he' : ((j:ZMod N)+1)=((j+1:ℕ):ZMod N) := by push_cast <;> rfl
    rw [he,he',ZMod.val_natCast_of_lt (by omega : 1+a.val<N)] at hval
    by_cases heq : j+1=N
    · rw [heq,ZMod.natCast_self,ZMod.val_zero] at hval
      omega
    · rw [ZMod.val_natCast_of_lt (by omega : j+1<N)] at hval
      omega
theorem distantBondKilled (h : Mat (d × d)) (hp : h.PosSemidef) (ht : (1 : ZMod N)≠0)
    (l j : ℕ) (hl : l+2≤N) (hj : l+1≤j) (hjN : j<N)
    (A : Op d l) (v : Config (ZMod N) d → ℂ)
    (hz : (LTI.PeriodicCertificate.total (periodicBond h 1 ht)).mulVec v=0) :
    (periodicBond h 1 ht (j:ZMod N)).mulVec ((localEmbed (window N l (by omega) 1) A).mulVec v)=0 := by
  have hc := disjointCommute (window N l (by omega) 1) (bondSites (j:ZMod N) 1 ht)
    (distantBondSites N l j hl hj hjN ht) A (h.submatrix LTI.PhysicalPeriodicBond.boolConfig LTI.PhysicalPeriodicBond.boolConfig)
  change localEmbed (window N l (by omega) 1) A*periodicBond h 1 ht (j:ZMod N)=
    periodicBond h 1 ht (j:ZMod N)*localEmbed (window N l (by omega) 1) A at hc
  rw [Matrix.mulVec_mulVec,← hc,← Matrix.mulVec_mulVec,
    LTI.PeriodicGroundRestriction.allRingBondsZero N h hp ht v hz,Matrix.mulVec_zero]
noncomputable def collarH (h : Mat (d × d)) (l : ℕ) : Op d (l+2) :=
  ∑ j ∈ Finset.range (l+1), bond h (l+2) j
noncomputable def collarA (l : ℕ) (A : Op d l) : Op d (l+2) :=
  intervalLift (l+2) l 1 (by omega) A
theorem collarLift (l : ℕ) (hl : l+2≤N) (A : Op d l) :
    localEmbed (window N (l+2) hl 0) (collarA l A)=localEmbed (window N l (by omega) 1) A := by
  unfold collarA
  simpa only [Nat.cast_one,zero_add] using intervalRingLift N (l+2) l 1 hl (by omega) 0 A
theorem excitationActionCollar (h : Mat (d × d)) (hp : h.PosSemidef) (ht : (1 : ZMod N)≠0)
    (l : ℕ) (hl : l+2≤N) (A : Op d l) (v : Config (ZMod N) d → ℂ)
    (hz : (LTI.PeriodicCertificate.total (periodicBond h 1 ht)).mulVec v=0) :
    let w := (localEmbed (window N l (by omega) 1) A).mulVec v
    (LTI.PeriodicCertificate.total (periodicBond h 1 ht)).mulVec w =
      (localEmbed (window N (l+2) hl 0) (collarH h l)).mulVec w := by
  dsimp only
  let w := (localEmbed (window N l (by omega) 1) A).mulVec v
  let B := periodicBond h 1 ht
  have hsum : LTI.PeriodicCertificate.total B=arcSum N B 0 (l+1)+arcSum N B ((l+1:ℕ):ZMod N) (N-(l+1)) := by
    rw [totalAsArc N B 0]
    have he : N=(l+1)+(N-(l+1)) := by omega
    calc
      _ = arcSum N B 0 ((l+1)+(N-(l+1))) := congrArg (arcSum N B 0) he
      _ = _ := by rw [arcSumAdd,zero_add]
  have hfar : (arcSum N B ((l+1:ℕ):ZMod N) (N-(l+1))).mulVec w=0 := by
    unfold arcSum
    apply sumAction
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [← Nat.cast_add]
    exact distantBondKilled N h hp ht l (l+1+j) hl (by omega) (by omega) A v hz
  rw [hsum,Matrix.add_mulVec,hfar,add_zero]
  rw [← ringArcLift N h ht (l+1) hl 0]
  rfl
theorem actualExcitationEnergy (h : Mat (d × d)) (hp : h.PosSemidef) (ht : (1 : ZMod N)≠0)
    (l : ℕ) (hl : l+2≤N) (A : Op d l) (v : Config (ZMod N) d → ℂ)
    (hz : (LTI.PeriodicCertificate.total (periodicBond h 1 ht)).mulVec v=0) :
    let w := (localEmbed (window N l (by omega) 1) A).mulVec v
    sesq (LTI.PeriodicCertificate.total (periodicBond h 1 ht)) w w =
      sesq (localEmbed (window N (l+2) hl 0) ((collarA l A).conjTranspose*collarH h l*collarA l A)) v v := by
  dsimp only
  have he := excitationActionCollar N h hp ht l hl A v hz
  change (LTI.PeriodicCertificate.total (periodicBond h 1 ht)).mulVec _ = _ at he
  unfold sesq
  rw [he]
  change sesq (localEmbed (window N (l+2) hl 0) (collarH h l))
    ((localEmbed (window N l (by omega) 1) A).mulVec v) ((localEmbed (window N l (by omega) 1) A).mulVec v)=_
  rw [← collarLift N l hl A,excitationSesq,localAdjoint,← LTI.PhysicalPeriodicBond.localMul,
    ← LTI.PhysicalPeriodicBond.localMul]
  rfl
theorem actualExcitationMass (l : ℕ) (hl : l≤N) (i : ZMod N) (A : Op d l)
    (v : Config (ZMod N) d → ℂ) :
    squaredMass ((localEmbed (window N l hl i) A).mulVec v)=
      (sesq (localEmbed (window N l hl i) (A.conjTranspose*A)) v v).re := by
  rw [excitationMass,localAdjoint,← LTI.PhysicalPeriodicBond.localMul]
end Ring
end LTI.PhysicalRayleighBridge

#print axioms LTI.PhysicalRayleighBridge.localAdjoint
#print axioms LTI.PhysicalRayleighBridge.disjointCommute
#print axioms LTI.PhysicalRayleighBridge.excitationSesq
#print axioms LTI.PhysicalRayleighBridge.excitationMass
#print axioms LTI.PhysicalRayleighBridge.scaleObservable
#print axioms LTI.PhysicalRayleighBridge.normalizeGround
#print axioms LTI.PhysicalRayleighBridge.sumAction
#print axioms LTI.PhysicalRayleighBridge.distantBondSites
#print axioms LTI.PhysicalRayleighBridge.distantBondKilled
#print axioms LTI.PhysicalRayleighBridge.collarLift
#print axioms LTI.PhysicalRayleighBridge.excitationActionCollar
#print axioms LTI.PhysicalRayleighBridge.actualExcitationEnergy
#print axioms LTI.PhysicalRayleighBridge.actualExcitationMass
