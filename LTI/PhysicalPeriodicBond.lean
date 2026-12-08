import LTI.Chain
import LTI.SewingGauge
import LTI.PeriodicCertificate

/-! Local operators on actual configuration spaces. Use tensor products
and bijective reindexing, independent of the parent Hamiltonian proof. -/
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.PhysicalPeriodicBond
open LTI.MPS (tensorBlock)
variable {d A B G : Type*} [Fintype d] [DecidableEq d]
  [Fintype A] [Fintype B] [Fintype G] [DecidableEq A] [DecidableEq B] [DecidableEq G]
abbrev Config (S d : Type*) := S → d
abbrev Mat (S : Type*) := Matrix S S ℂ
set_option maxHeartbeats 1000000

abbrev Outside (e : A ↪ G) := {i : G // i ∉ Set.range e}

noncomputable instance outsideFintype (e : A ↪ G) : Fintype (Outside e) := Fintype.ofFinite _

noncomputable def splitSites (e : A ↪ G) : Config G d ≃ Config (Outside e) d × Config A d := by
  classical
  exact {
    toFun := fun x => (fun i => x i.val, fun a => x (e a))
    invFun := fun z i => if hi : i ∈ Set.range e then z.2 (Classical.choose hi) else z.1 ⟨i,hi⟩
    left_inv := by
      intro x
      funext i
      by_cases hi : i ∈ Set.range e
      · simp only [dif_pos hi]
        rw [Classical.choose_spec hi]
      · simp only [dif_neg hi]
    right_inv := by
      intro z
      apply Prod.ext
      · funext i
        simp only [dif_neg i.property]
      · funext a
        have hi : e a ∈ Set.range e := ⟨a,rfl⟩
        simp only [dif_pos hi]
        rw [e.injective (Classical.choose_spec hi)] }

noncomputable def localEmbed (e : A ↪ G) (H : Mat (Config A d)) : Mat (Config G d) := by
  classical
  exact Matrix.of fun x y => if ∀ i : G, i ∉ Set.range e → x i=y i then
    H (fun a => x (e a)) (fun a => y (e a)) else 0

theorem outsideIff (e : A ↪ G) (x y : Config G d) :
    (fun i : Outside e => x i.val) = (fun i : Outside e => y i.val) ↔
    ∀ i : G, i ∉ Set.range e → x i=y i := by
  constructor
  · intro h i hi
    exact congrFun h ⟨i,hi⟩
  · intro h
    funext i
    exact h i.val i.property

theorem localEntry (e : A ↪ G) (H : Mat (Config A d)) (x y : Config G d) :
    localEmbed e H x y = (by
      classical
      exact if ∀ i : G, i ∉ Set.range e → x i=y i then
        H (fun a => x (e a)) (fun a => y (e a)) else 0) := by
  classical
  unfold localEmbed
  by_cases h : ∀ i : G, i ∉ Set.range e → x i=y i <;> simp [h]

theorem tensorAdjoint {X Y : Type*} [Fintype X] [Fintype Y] (H : Mat X) (K : Mat Y) :
    (tensorBlock H K).conjTranspose=tensorBlock H.conjTranspose K.conjTranspose := by
  ext p q
  simp only [tensorBlock,Matrix.of_apply,Matrix.conjTranspose_apply,star_mul]
  exact mul_comm _ _

theorem tensorPositive {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (H : Mat X) (K : Mat Y) (hH : H.PosSemidef) (hK : K.PosSemidef) :
    (tensorBlock H K).PosSemidef := by
  obtain ⟨U,hU⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hH.nonneg
  obtain ⟨V,hV⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hK.nonneg
  rw [Matrix.star_eq_conjTranspose] at hU hV
  rw [hU,hV,LTI.SewingGauge.tensorBlockMul,← tensorAdjoint]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem embedAsTensor (e : A ↪ G) (H : Mat (Config A d)) :
    localEmbed e H = (by classical exact
      (tensorBlock (1 : Mat (Config (Outside e) d)) H).submatrix (splitSites e) (splitSites e)) := by
  classical
  ext x y
  rw [localEntry]
  change (if ∀ i : G, i ∉ Set.range e → x i=y i then H (fun a => x (e a)) (fun a => y (e a)) else 0) =
    (1 : Mat (Config (Outside e) d)) (fun i => x i.val) (fun i => y i.val) *
      H (fun a => x (e a)) (fun a => y (e a))
  by_cases ho : ∀ i : G, i ∉ Set.range e → x i=y i
  · have h := (outsideIff e x y).mpr ho
    simp only [if_pos ho, Matrix.one_apply, if_pos h, one_mul]
  · have h : (fun i : Outside e => x i.val) ≠ (fun i : Outside e => y i.val) :=
      fun h => ho ((outsideIff e x y).mp h)
    simp only [if_neg ho, Matrix.one_apply, if_neg h, zero_mul]

theorem localPositive (e : A ↪ G) (H : Mat (Config A d)) (hH : H.PosSemidef) :
    (localEmbed e H).PosSemidef := by
  classical
  rw [embedAsTensor]
  exact (tensorPositive (1 : Mat (Config (Outside e) d)) H Matrix.PosSemidef.one hH).submatrix (splitSites e)

theorem localMul (e : A ↪ G) (H K : Mat (Config A d)) :
    localEmbed e (H*K)=localEmbed e H*localEmbed e K := by
  classical
  rw [embedAsTensor,embedAsTensor e H,embedAsTensor e K,Matrix.submatrix_mul_equiv,
    ← LTI.SewingGauge.tensorBlockMul,Matrix.one_mul]

def unionEmbedding (e : A ↪ G) (f : B ↪ G) (hd : ∀ a b, e a ≠ f b) : A ⊕ B ↪ G where
  toFun := Sum.elim e f
  inj' := by
    intro u v h
    cases u with
    | inl a =>
      cases v with
      | inl b => exact congrArg Sum.inl (e.injective h)
      | inr b => exact (hd a b h).elim
    | inr a =>
      cases v with
      | inl b => exact (hd b a h.symm).elim
      | inr b => exact congrArg Sum.inr (f.injective h)

def sumConfigs : Config (A ⊕ B) d ≃ Config A d × Config B d where
  toFun x := (fun a => x (Sum.inl a),fun b => x (Sum.inr b))
  invFun x := Sum.elim x.1 x.2
  left_inv := by intro x; funext i; cases i <;> rfl
  right_inv := by intro x; cases x; rfl

noncomputable def splitDisjoint (e : A ↪ G) (f : B ↪ G) (hd : ∀ a b, e a ≠ f b) :
    Config G d ≃ Config (Outside (unionEmbedding e f hd)) d × (Config A d × Config B d) :=
  (splitSites (unionEmbedding e f hd)).trans (Equiv.prodCongr (Equiv.refl _) sumConfigs)

theorem outsideLeft (e : A ↪ G) (f : B ↪ G) (hd : ∀ a b, e a ≠ f b)
    (x y : Config G d) :
    (∀ i : G, i ∉ Set.range e → x i=y i) ↔
      (∀ i : G, i ∉ Set.range (unionEmbedding e f hd) → x i=y i) ∧
      (fun b : B => x (f b)) = (fun b : B => y (f b)) := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro i hi
      apply h i
      rintro ⟨a,rfl⟩
      exact hi ⟨Sum.inl a,rfl⟩
    · funext b
      apply h (f b)
      rintro ⟨a,ha⟩
      exact hd a b ha
  · rintro ⟨hO,hB⟩ i hi
    by_cases h : i ∈ Set.range f
    · obtain ⟨b,rfl⟩ := h
      exact congrFun hB b
    · apply hO i
      rintro ⟨z,rfl⟩
      cases z with
      | inl a => exact hi ⟨a,rfl⟩
      | inr b => exact h ⟨b,rfl⟩

theorem outsideRight (e : A ↪ G) (f : B ↪ G) (hd : ∀ a b, e a ≠ f b)
    (x y : Config G d) :
    (∀ i : G, i ∉ Set.range f → x i=y i) ↔
      (∀ i : G, i ∉ Set.range (unionEmbedding e f hd) → x i=y i) ∧
      (fun a : A => x (e a)) = (fun a : A => y (e a)) := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro i hi
      apply h i
      rintro ⟨b,rfl⟩
      exact hi ⟨Sum.inr b,rfl⟩
    · funext a
      apply h (e a)
      rintro ⟨b,hb⟩
      exact hd a b hb.symm
  · rintro ⟨hO,hA⟩ i hi
    by_cases h : i ∈ Set.range e
    · obtain ⟨a,rfl⟩ := h
      exact congrFun hA a
    · apply hO i
      rintro ⟨z,rfl⟩
      cases z with
      | inl a => exact h ⟨a,rfl⟩
      | inr b => exact hi ⟨b,rfl⟩

noncomputable def jointEmbed (e : A ↪ G) (f : B ↪ G) (hd : ∀ a b, e a ≠ f b)
    (T : Mat (Config A d × Config B d)) : Mat (Config G d) := by
  classical
  exact (tensorBlock (1 : Mat (Config (Outside (unionEmbedding e f hd)) d)) T).submatrix
    (splitDisjoint e f hd) (splitDisjoint e f hd)

theorem disjointLeft (e : A ↪ G) (f : B ↪ G) (hd : ∀ a b, e a ≠ f b)
    (H : Mat (Config A d)) :
    localEmbed e H = jointEmbed e f hd (tensorBlock H (1 : Mat (Config B d))) := by
  classical
  ext x y
  rw [localEntry]
  change (if ∀ i : G, i ∉ Set.range e → x i=y i then
    H (fun a => x (e a)) (fun a => y (e a)) else 0) =
    (1 : Mat (Config (Outside (unionEmbedding e f hd)) d)) (fun i => x i.val) (fun i => y i.val) *
      (H (fun a => x (e a)) (fun a => y (e a)) *
        (1 : Mat (Config B d)) (fun b => x (f b)) (fun b => y (f b)))
  by_cases hO : ∀ i : G, i ∉ Set.range (unionEmbedding e f hd) → x i=y i
  · have ho := (outsideIff (unionEmbedding e f hd) x y).mpr hO
    by_cases hB : (fun b : B => x (f b))=(fun b : B => y (f b))
    · have he := (outsideLeft e f hd x y).mpr ⟨hO,hB⟩
      simp only [if_pos he, if_pos ho, if_pos hB, Matrix.one_apply, one_mul, mul_one]
    · have he : ¬ (∀ i : G, i ∉ Set.range e → x i=y i) :=
        fun he => hB ((outsideLeft e f hd x y).mp he).2
      simp only [if_neg he, if_pos ho, if_neg hB, Matrix.one_apply, one_mul, mul_zero]
  · have ho : (fun i : Outside (unionEmbedding e f hd) => x i.val) ≠
        (fun i : Outside (unionEmbedding e f hd) => y i.val) :=
      fun h => hO ((outsideIff _ x y).mp h)
    have he : ¬ (∀ i : G, i ∉ Set.range e → x i=y i) :=
      fun he => hO ((outsideLeft e f hd x y).mp he).1
    simp only [if_neg he, if_neg ho, Matrix.one_apply, zero_mul]

theorem disjointRight (e : A ↪ G) (f : B ↪ G) (hd : ∀ a b, e a ≠ f b)
    (K : Mat (Config B d)) :
    localEmbed f K = jointEmbed e f hd (tensorBlock (1 : Mat (Config A d)) K) := by
  classical
  ext x y
  rw [localEntry]
  change (if ∀ i : G, i ∉ Set.range f → x i=y i then
    K (fun b => x (f b)) (fun b => y (f b)) else 0) =
    (1 : Mat (Config (Outside (unionEmbedding e f hd)) d)) (fun i => x i.val) (fun i => y i.val) *
      ((1 : Mat (Config A d)) (fun a => x (e a)) (fun a => y (e a)) *
        K (fun b => x (f b)) (fun b => y (f b)))
  by_cases hO : ∀ i : G, i ∉ Set.range (unionEmbedding e f hd) → x i=y i
  · have ho := (outsideIff (unionEmbedding e f hd) x y).mpr hO
    by_cases hA : (fun a : A => x (e a))=(fun a : A => y (e a))
    · have he := (outsideRight e f hd x y).mpr ⟨hO,hA⟩
      simp only [if_pos he, if_pos ho, if_pos hA, Matrix.one_apply, one_mul, mul_one]
    · have he : ¬ (∀ i : G, i ∉ Set.range f → x i=y i) :=
        fun he => hA ((outsideRight e f hd x y).mp he).2
      simp only [if_neg he, if_pos ho, if_neg hA, Matrix.one_apply, one_mul, zero_mul]
  · have ho : (fun i : Outside (unionEmbedding e f hd) => x i.val) ≠
        (fun i : Outside (unionEmbedding e f hd) => y i.val) :=
      fun h => hO ((outsideIff _ x y).mp h)
    have he : ¬ (∀ i : G, i ∉ Set.range f → x i=y i) :=
      fun he => hO ((outsideRight e f hd x y).mp he).1
    simp only [if_neg he, if_neg ho, Matrix.one_apply, zero_mul]

theorem jointMul (e : A ↪ G) (f : B ↪ G) (hd : ∀ a b, e a ≠ f b)
    (T U : Mat (Config A d × Config B d)) :
    jointEmbed e f hd (T*U)=jointEmbed e f hd T*jointEmbed e f hd U := by
  classical
  unfold jointEmbed
  rw [Matrix.submatrix_mul_equiv,← LTI.SewingGauge.tensorBlockMul,Matrix.one_mul]

theorem disjointProduct (e : A ↪ G) (f : B ↪ G) (hd : ∀ a b, e a ≠ f b)
    (H : Mat (Config A d)) (K : Mat (Config B d)) :
    localEmbed e H*localEmbed f K = jointEmbed e f hd (tensorBlock H K) := by
  classical
  rw [disjointLeft e f hd H,disjointRight e f hd K,← jointMul,
    ← LTI.SewingGauge.tensorBlockMul,Matrix.mul_one,Matrix.one_mul]

theorem disjointPositive (e : A ↪ G) (f : B ↪ G) (hd : ∀ a b, e a ≠ f b)
    (H : Mat (Config A d)) (K : Mat (Config B d)) (hH : H.PosSemidef) (hK : K.PosSemidef) :
    (localEmbed e H*localEmbed f K).PosSemidef := by
  classical
  rw [disjointProduct e f hd H K]
  unfold jointEmbed
  exact (tensorPositive _ _ Matrix.PosSemidef.one (tensorPositive H K hH hK)).submatrix
    (splitDisjoint e f hd)

section Cyclic
variable [AddCommGroup G]

def bondSites (i t : G) (ht : t ≠ 0) : Bool ↪ G where
  toFun b := if b then i+t else i
  inj' := by
    intro b c h
    cases b <;> cases c <;> simp_all

def boolConfig : Config Bool d ≃ d × d where
  toFun x := (x false,x true)
  invFun x := fun b => if b then x.2 else x.1
  left_inv := by intro x; funext b; cases b <;> rfl
  right_inv := by intro x; cases x; rfl

noncomputable def periodicBond (h : Mat (d × d)) (t : G) (ht : t ≠ 0) (i : G) : Mat (Config G d) :=
  localEmbed (bondSites i t ht) (h.submatrix boolConfig boolConfig)

theorem periodicBondPositive (h : Mat (d × d)) (hp : h.PosSemidef) (t : G) (ht : t ≠ 0) (i : G) :
    (periodicBond h t ht i).PosSemidef :=
  localPositive _ _ (hp.submatrix boolConfig)

theorem disjointBondSites (i s t : G) (ht : t ≠ 0) (hs0 : s ≠ 0)
    (hs1 : s ≠ t) (hs2 : s ≠ -t) :
    ∀ a b : Bool, bondSites i t ht a ≠ bondSites (i+s) t ht b := by
  intro a b hab
  cases a <;> cases b
  · change i=i+s at hab
    exact hs0 (by have h := congrArg (fun x => -i+x) hab; simpa [add_assoc] using h.symm)
  · change i=i+s+t at hab
    have he : 0=s+t := by
      have h := congrArg (fun x => -i+x) hab
      simpa [add_assoc] using h
    apply hs2
    calc
      s = (s+t)+(-t) := by simp
      _ = -t := by rw [← he,zero_add]
  · change i+t=i+s at hab
    apply hs1
    have h := congrArg (fun x => -i+x) hab
    simpa [add_assoc] using h.symm
  · change i+t=i+s+t at hab
    have h := add_right_cancel hab
    exact hs0 (by have h' := congrArg (fun x => -i+x) h; simpa [add_assoc] using h'.symm)

theorem omittedCorrelationPositive (h : Mat (d × d)) (hp : h.PosSemidef)
    (t : G) (ht : t ≠ 0) (s : G) (hs0 : s ≠ 0) (hs1 : s ≠ t) (hs2 : s ≠ -t) :
    (LTI.PeriodicCertificate.correlation (periodicBond h t ht) s).PosSemidef := by
  classical
  unfold LTI.PeriodicCertificate.correlation
  apply Matrix.posSemidef_sum
  intro i _
  exact disjointPositive (bondSites i t ht) (bondSites (i+s) t ht)
    (disjointBondSites i s t ht hs0 hs1 hs2) _ _ (hp.submatrix boolConfig) (hp.submatrix boolConfig)

theorem physicalSquareCertificate (h : Mat (d × d)) (hp : h.PosSemidef)
    (t : G) (ht : t ≠ 0) (S : Finset G) (htS : t ∈ S)
    (hzero : (0 : G) ∉ S) (hdisj : Disjoint S (S.image fun s => -s))
    (Y : G → Mat (Config G d)) (γ : ℝ)
    (hlocal : ∀ i, (LTI.PeriodicCertificate.localSquare (periodicBond h t ht) S i -
      (γ : ℂ) • periodicBond h t ht i + Y (i+t)-Y i).PosSemidef) :
    let H := LTI.PeriodicCertificate.total (periodicBond h t ht)
    (H*H-(γ : ℂ) • H).PosSemidef := by
  dsimp only
  apply LTI.PeriodicCertificate.squareCertificate _ Y S γ t hzero hdisj hlocal
  intro s hs
  have hn := (Finset.mem_sdiff.mp hs).2
  apply omittedCorrelationPositive h hp t ht s
  · intro he
    subst s
    exact hn (Finset.mem_insert_self _ _)
  · intro he
    subst s
    exact hn (Finset.mem_insert_of_mem (Finset.mem_union_left _ htS))
  · intro he
    subst s
    exact hn (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t,htS,rfl⟩)))
end Cyclic
end LTI.PhysicalPeriodicBond

#print axioms LTI.PhysicalPeriodicBond.outsideIff
#print axioms LTI.PhysicalPeriodicBond.localEntry
#print axioms LTI.PhysicalPeriodicBond.tensorAdjoint
#print axioms LTI.PhysicalPeriodicBond.tensorPositive
#print axioms LTI.PhysicalPeriodicBond.embedAsTensor
#print axioms LTI.PhysicalPeriodicBond.localPositive
#print axioms LTI.PhysicalPeriodicBond.localMul
#print axioms LTI.PhysicalPeriodicBond.outsideLeft
#print axioms LTI.PhysicalPeriodicBond.outsideRight
#print axioms LTI.PhysicalPeriodicBond.disjointLeft
#print axioms LTI.PhysicalPeriodicBond.disjointRight
#print axioms LTI.PhysicalPeriodicBond.jointMul
#print axioms LTI.PhysicalPeriodicBond.disjointProduct
#print axioms LTI.PhysicalPeriodicBond.disjointPositive
#print axioms LTI.PhysicalPeriodicBond.periodicBondPositive
#print axioms LTI.PhysicalPeriodicBond.disjointBondSites
#print axioms LTI.PhysicalPeriodicBond.omittedCorrelationPositive
#print axioms LTI.PhysicalPeriodicBond.physicalSquareCertificate
