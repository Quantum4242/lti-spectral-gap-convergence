import LTI.RingHamiltonianGeometry
import LTI.ActualSewingBounds
import LTI.SewnWordGeometry
import LTI.SewingParentSupport

/-! Actual seam operator. Only 2m+2 boundary bonds enter the operator;
strictly internal buffer bonds are kept separate. -/
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.PhysicalSeamBounds
open LTI.Chain (Word Op bond)
open LTI.Transfer (Tensor wordTensor)
open LTI.SewnWordGeometry (seamSize seamWord)
open LTI.SewnBoundary (Window Output cycleLift cyclicTensor cycleOrder)
open LTI.PhysicalPeriodicBond (Config localEmbed localEntry)
open LTI.MPS (Annihilates)
variable {d D I : Type*} [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  [Fintype I] [DecidableEq I]
set_option maxHeartbeats 3000000
abbrev Mat (X : Type*) := Matrix X X ℂ

theorem embedOne {A G : Type*} [Fintype A] [Fintype G] [DecidableEq A] [DecidableEq G]
    (e : A ↪ G) : localEmbed e (1 : Mat (Config A d))=1 := by
  classical
  ext x y
  rw [localEntry]
  by_cases hxy : x=y
  · subst y
    simp only [Matrix.one_apply,if_true,forall_const]
  · by_cases ho : ∀ i : G, i ∉ Set.range e → x i=y i
    · have hi : (fun a => x (e a)) ≠ (fun a => y (e a)) := by
        intro h
        apply hxy
        funext i
        by_cases he : i ∈ Set.range e
        · obtain ⟨a,rfl⟩ := he
          exact congrFun h a
        · exact ho i he
      simp only [if_pos ho,Matrix.one_apply,if_neg hi,if_neg hxy]
    · simp only [if_neg ho,Matrix.one_apply,if_neg hxy]

theorem embedOrder {A G : Type*} [Fintype A] [Fintype G] [DecidableEq A] [DecidableEq G]
    (e : A ↪ G) (H K : Mat (Config A d)) (h : H ≤ K) :
    localEmbed e H ≤ localEmbed e K := by
  rw [Matrix.le_iff,← LTI.PeriodicSDPBridge.embedSub]
  exact LTI.PhysicalPeriodicBond.localPositive e _ (Matrix.le_iff.mp h)

theorem openBondCap (h : Mat (d × d)) (hc : h≤1) (n j : ℕ) (hj : j+1<n) :
    bond h n j≤1 := by
  let e := LTI.PeriodicSDPBridge.openPair n j hj
  let f := LTI.PhysicalPeriodicBond.boolConfig (d := d)
  have he := LTI.SewingParentSupport.reindexOrder f h (1 : Mat (d × d)) hc
  have h1 : (1 : Mat (d × d)).submatrix f f = 1 := by
    ext x y
    simp only [Matrix.submatrix_apply,Matrix.one_apply,f.injective.eq_iff]
  rw [h1] at he
  rw [LTI.PeriodicSDPBridge.openBondEmbed h n j hj,← embedOne e]
  exact embedOrder e _ _ he

noncomputable def seamOpen (h : Mat (d × d)) (m r : ℕ) : Op d (seamSize m 1 r) :=
  (∑ j ∈ Finset.range (m+1), bond h (seamSize m 1 r) j) +
    ∑ j ∈ Finset.range (m+1), bond h (seamSize m 1 r) (m+r+j)

noncomputable def seamOperator (h : Mat (d × d)) (m r : ℕ) :
    Mat (Window (Word d m) (Word d r) (Word d 1)) :=
  (seamOpen h m r).submatrix (seamWord m 1 r) (seamWord m 1 r)

theorem seamOpenPositive (h : Mat (d × d)) (hp : h.PosSemidef) (m r : ℕ) (hr : 1≤r) :
    (seamOpen h m r).PosSemidef := by
  unfold seamOpen
  apply Matrix.PosSemidef.add
  · apply Matrix.posSemidef_sum
    intro j hj
    apply LTI.PhysicalLTIMoments.physicalBondPSD h hp
    have := Finset.mem_range.mp hj
    unfold seamSize
    omega
  · apply Matrix.posSemidef_sum
    intro j hj
    apply LTI.PhysicalLTIMoments.physicalBondPSD h hp
    have := Finset.mem_range.mp hj
    unfold seamSize
    omega

theorem seamOpenCap (h : Mat (d × d)) (hc : h≤1) (m r : ℕ) (hr : 1≤r) :
    seamOpen h m r≤(((2*(m:ℝ)+2 : ℝ)) : ℂ) • (1 : Op d (seamSize m 1 r)) := by
  unfold seamOpen
  have hL : (∑ j ∈ Finset.range (m+1), bond h (seamSize m 1 r) j) ≤
      ∑ j ∈ Finset.range (m+1), (1 : Op d (seamSize m 1 r)) := by
    apply Finset.sum_le_sum
    intro j hj
    apply openBondCap h hc
    have := Finset.mem_range.mp hj
    unfold seamSize
    omega
  have hR : (∑ j ∈ Finset.range (m+1), bond h (seamSize m 1 r) (m+r+j)) ≤
      ∑ j ∈ Finset.range (m+1), (1 : Op d (seamSize m 1 r)) := by
    apply Finset.sum_le_sum
    intro j hj
    apply openBondCap h hc
    have := Finset.mem_range.mp hj
    unfold seamSize
    omega
  refine (add_le_add hL hR).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_range,← Nat.cast_smul_eq_nsmul ℂ,← add_smul]
  congr 1
  push_cast
  ring

theorem seamOperatorPositive (h : Mat (d × d)) (hp : h.PosSemidef) (m r : ℕ) (hr : 1≤r) :
    (seamOperator h m r).PosSemidef := (seamOpenPositive h hp m r hr).submatrix (seamWord m 1 r)

theorem seamOperatorCap (h : Mat (d × d)) (hc : h≤1) (m r : ℕ) (hr : 1≤r) :
    seamOperator h m r≤(((2*(m:ℝ)+2 : ℝ)) : ℂ) • (1 : Mat (Window (Word d m) (Word d r) (Word d 1))) := by
  have hh := LTI.SewingParentSupport.reindexOrder (seamWord (d := d) m 1 r) _ _ (seamOpenCap h hc m r hr)
  have he : ((((2*(m:ℝ)+2 : ℝ)) : ℂ) • (1 : Op d (seamSize m 1 r))).submatrix
      (seamWord m 1 r) (seamWord m 1 r) =
      (((2*(m:ℝ)+2 : ℝ)) : ℂ) • (1 : Mat (Window (Word d m) (Word d r) (Word d 1))) := by
    ext x y
    simp only [Matrix.submatrix_apply,Matrix.smul_apply,Matrix.one_apply,(seamWord m 1 r).injective.eq_iff]
  rw [he] at hh
  exact hh

theorem sumAnnihilation {P J : Type*} [Fintype P] (S : Finset J)
    (H : J → Mat P) (T : Tensor P D) (hz : ∀ j∈S, Annihilates (H j) T) :
    Annihilates (∑ j∈S, H j) T := by
  intro p a b
  simp only [Matrix.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero (fun j hj => hz j hj p a b)

theorem seamAnnihilates (A : Tensor d D) (h : Mat (d × d))
    (hh : Annihilates h (fun x : d × d => A x.1*A x.2)) (m r : ℕ) (hr : 1≤r) :
    Annihilates (seamOperator h m r) (cyclicTensor (wordTensor A m) (wordTensor A r) (wordTensor A 1)) := by
  let W := wordTensor A (seamSize m 1 r)
  have hL : Annihilates (∑ j ∈ Finset.range (m+1), bond h (seamSize m 1 r) j) W := by
    apply sumAnnihilation
    intro j hj
    apply LTI.BondContext.wordBondAnnihilation A h hh
    have := Finset.mem_range.mp hj
    unfold seamSize
    omega
  have hR : Annihilates (∑ j ∈ Finset.range (m+1), bond h (seamSize m 1 r) (m+r+j)) W := by
    apply sumAnnihilation
    intro j hj
    apply LTI.BondContext.wordBondAnnihilation A h hh
    have := Finset.mem_range.mp hj
    unfold seamSize
    omega
  have hz : Annihilates (seamOpen h m r) W := by
    intro p a b
    unfold seamOpen
    simp only [Matrix.add_apply,add_mul,Finset.sum_add_distrib,hL p a b,hR p a b,add_zero]
  have he := LTI.BondContext.reindexAnnihilation (seamWord (d := d) m 1 r) (seamOpen h m r) W hz
  have heq : (fun p : Window (Word d m) (Word d r) (Word d 1) => W (seamWord m 1 r p)) =
      cyclicTensor (wordTensor A m) (wordTensor A r) (wordTensor A 1) := by
    funext p
    exact LTI.SewnWordGeometry.seamWordTensor A m 1 r p
  change Annihilates (seamOperator h m r) (fun p => W (seamWord m 1 r p)) at he
  rw [heq] at he
  exact he

section Lift
variable {P Q U : Type*} [Fintype P] [Fintype Q] [Fintype U]
  [DecidableEq P] [DecidableEq Q] [DecidableEq U]

theorem cycleOne : cycleLift (I := I) (1 : Mat (Window P Q U))=1 := by
  classical
  ext x y
  unfold cycleLift
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  change (if (cycleOrder x).2=(cycleOrder y).2 then
    (1 : Mat (Window P Q U)) (cycleOrder x).1 (cycleOrder y).1 else 0) = (1 : Mat (Output P Q U I)) x y
  by_cases hxy : x=y
  · subst y
    simp only [if_true,Matrix.one_apply]
  · by_cases hi : (cycleOrder x).2=(cycleOrder y).2
    · have hw : (cycleOrder x).1≠(cycleOrder y).1 := by
        intro h
        apply hxy
        exact cycleOrder.injective (Prod.ext h hi)
      simp only [if_pos hi,Matrix.one_apply,if_neg hw,if_neg hxy]
    · simp only [if_neg hi,Matrix.one_apply,if_neg hxy]

theorem cycleScale (c : ℂ) (H : Mat (Window P Q U)) :
    cycleLift (I := I) (c • H)=c • cycleLift H := by
  classical
  ext x y
  unfold cycleLift
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  change (if (cycleOrder x).2=(cycleOrder y).2 then
    (c • H) (cycleOrder x).1 (cycleOrder y).1 else 0)=
      c*(if (cycleOrder x).2=(cycleOrder y).2 then H (cycleOrder x).1 (cycleOrder y).1 else 0)
  by_cases he : (cycleOrder x).2=(cycleOrder y).2
  · simp only [if_pos he,Matrix.smul_apply,smul_eq_mul]
  · simp only [if_neg he,mul_zero]

theorem cycleSub (H K : Mat (Window P Q U)) :
    cycleLift (I := I) (H-K)=cycleLift H-cycleLift K := by
  classical
  ext x y
  unfold cycleLift
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  change (if (cycleOrder x).2=(cycleOrder y).2 then (H-K) (cycleOrder x).1 (cycleOrder y).1 else 0)=
    (if (cycleOrder x).2=(cycleOrder y).2 then H (cycleOrder x).1 (cycleOrder y).1 else 0)-
    (if (cycleOrder x).2=(cycleOrder y).2 then K (cycleOrder x).1 (cycleOrder y).1 else 0)
  by_cases he : (cycleOrder x).2=(cycleOrder y).2
  · simp only [if_pos he,Matrix.sub_apply]
  · simp only [if_neg he,sub_zero]

theorem cycleOrderMono (H K : Mat (Window P Q U)) (h : H≤K) :
    cycleLift (I := I) H≤cycleLift K := by
  rw [Matrix.le_iff,← cycleSub]
  exact LTI.ActualSewingBounds.cycleLiftPositive _ (Matrix.le_iff.mp h)
end Lift

theorem physicalSeamCap {J : Type*} [Fintype J] [DecidableEq J]
    (h : Mat (d × d)) (hp : h.PosSemidef) (hc : h≤1)
    (m r : ℕ) (hr : 1≤r) :
    let H : Mat (Output (Word d m) (Word d r) (Word d 1) J) := cycleLift (I := J) (seamOperator h m r)
    let M := 2*(m:ℝ)+2
    H.PosSemidef ∧ H≤(M : ℂ) • (1 : Mat (Output (Word d m) (Word d r) (Word d 1) J)) ∧
      H*H≤((M^2 : ℝ) : ℂ) • (1 : Mat (Output (Word d m) (Word d r) (Word d 1) J)) := by
  dsimp only
  have hp' := LTI.ActualSewingBounds.cycleLiftPositive (I := J) _ (seamOperatorPositive h hp m r hr)
  have hc' := cycleOrderMono (I := J) _ _ (seamOperatorCap h hc m r hr)
  rw [cycleScale,cycleOne] at hc'
  exact ⟨hp',hc',LTI.RingHamiltonianGeometry.squareCap _ hp' _ (by positivity) hc'⟩
end LTI.PhysicalSeamBounds

#print axioms LTI.PhysicalSeamBounds.embedOne
#print axioms LTI.PhysicalSeamBounds.embedOrder
#print axioms LTI.PhysicalSeamBounds.openBondCap
#print axioms LTI.PhysicalSeamBounds.seamOpenPositive
#print axioms LTI.PhysicalSeamBounds.seamOpenCap
#print axioms LTI.PhysicalSeamBounds.seamOperatorPositive
#print axioms LTI.PhysicalSeamBounds.seamOperatorCap
#print axioms LTI.PhysicalSeamBounds.sumAnnihilation
#print axioms LTI.PhysicalSeamBounds.seamAnnihilates
#print axioms LTI.PhysicalSeamBounds.cycleOne
#print axioms LTI.PhysicalSeamBounds.cycleScale
#print axioms LTI.PhysicalSeamBounds.cycleSub
#print axioms LTI.PhysicalSeamBounds.cycleOrderMono
#print axioms LTI.PhysicalSeamBounds.physicalSeamCap
