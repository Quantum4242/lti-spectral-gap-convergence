import LTI.PhysicalPeriodicBond
import LTI.RelativeSelection
import LTI.PeriodicRingIndex

/-! Physical nested embeddings and their pointwise algebra.
Independent of the finite-parent and SDP modules. -/
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.PeriodicSDPBridge
open LTI.PhysicalPeriodicBond (Config Mat localEmbed localEntry bondSites boolConfig periodicBond)
open LTI.Chain (Op Word bond liftAlong)
open LTI.PeriodicRingIndex (window firstSites lastSites offsets)
variable {d A B G : Type*} [Fintype d] [DecidableEq d]
  [Fintype A] [Fintype B] [Fintype G] [DecidableEq A] [DecidableEq B] [DecidableEq G]
set_option maxHeartbeats 1000000

theorem embedAdd (e : A ↪ G) (H K : Mat (Config A d)) :
    localEmbed e (H+K)=localEmbed e H+localEmbed e K := by
  classical
  ext x y
  simp only [Matrix.add_apply,localEntry]
  by_cases h : ∀ i : G, i ∉ Set.range e → x i=y i
  · simp only [if_pos h,Matrix.add_apply]
  · simp only [if_neg h,add_zero]

theorem embedSub (e : A ↪ G) (H K : Mat (Config A d)) :
    localEmbed e (H-K)=localEmbed e H-localEmbed e K := by
  classical
  ext x y
  simp only [Matrix.sub_apply,localEntry]
  by_cases h : ∀ i : G, i ∉ Set.range e → x i=y i
  · simp only [if_pos h,Matrix.sub_apply]
  · simp only [if_neg h,sub_zero]

theorem embedScale (e : A ↪ G) (c : ℂ) (H : Mat (Config A d)) :
    localEmbed e (c • H)=c • localEmbed e H := by
  classical
  ext x y
  simp only [Matrix.smul_apply,localEntry]
  by_cases h : ∀ i : G, i ∉ Set.range e → x i=y i
  · simp only [if_pos h,Matrix.smul_apply]
  · simp only [if_neg h,smul_zero]

theorem embedZero (e : A ↪ G) : localEmbed e (0 : Mat (Config A d))=0 := by
  classical
  ext x y
  rw [localEntry]
  simp

theorem embedSum {J : Type*} (e : A ↪ G) (S : Finset J) (H : J → Mat (Config A d)) :
    localEmbed e (∑ j ∈ S, H j)=∑ j ∈ S, localEmbed e (H j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [embedZero]
  | insert j S hj ih => rw [Finset.sum_insert hj,embedAdd,ih,Finset.sum_insert hj]

theorem nestedOutside (e : A ↪ G) (f : B ↪ A) (x y : Config G d) :
    ((∀ i : G, i ∉ Set.range e → x i=y i) ∧
      (∀ a : A, a ∉ Set.range f → x (e a)=y (e a))) ↔
    (∀ i : G, i ∉ Set.range (f.trans e) → x i=y i) := by
  constructor
  · rintro ⟨ho,hi⟩ i h
    by_cases he : i ∈ Set.range e
    · obtain ⟨a,rfl⟩ := he
      apply hi a
      rintro ⟨b,rfl⟩
      exact h ⟨b,rfl⟩
    · exact ho i he
  · intro h
    constructor
    · intro i hi
      apply h i
      rintro ⟨b,rfl⟩
      exact hi ⟨f b,rfl⟩
    · intro a ha
      apply h (e a)
      rintro ⟨b,hb⟩
      exact ha ⟨b,e.injective hb⟩

theorem embedCompose (e : A ↪ G) (f : B ↪ A) (H : Mat (Config B d)) :
    localEmbed e (localEmbed f H)=localEmbed (f.trans e) H := by
  classical
  ext x y
  rw [localEntry e (localEmbed f H),localEntry (f.trans e) H,localEntry f H]
  have he := nestedOutside e f x y
  by_cases ho : ∀ i : G, i ∉ Set.range e → x i=y i
  · by_cases hi : ∀ a : A, a ∉ Set.range f → x (e a)=y (e a)
    · have h := he.mp ⟨ho,hi⟩
      simp only [if_pos ho,if_pos hi,if_pos h]
      <;> rfl
    · have h : ¬ (∀ i : G, i ∉ Set.range (f.trans e) → x i=y i) := fun h => hi (he.mpr h).2
      simp only [if_pos ho,if_neg hi,if_neg h]
  · have h : ¬ (∀ i : G, i ∉ Set.range (f.trans e) → x i=y i) := fun h => ho (he.mpr h).1
    simp only [if_neg ho,if_neg h]

def openPair (n j : ℕ) (hj : j+1<n) : Bool ↪ Fin n where
  toFun b := if b then ⟨j+1,hj⟩ else ⟨j,by omega⟩
  inj' := by
    intro b c h
    cases b <;> cases c <;> simp_all

theorem openPairOutside (n j : ℕ) (hj : j+1<n) (i : Fin n) :
    i ∉ Set.range (openPair n j hj) ↔ i.val≠j ∧ i.val≠j+1 := by
  constructor
  · intro h
    constructor
    · intro he
      apply h
      exact ⟨false,Fin.ext he.symm⟩
    · intro he
      apply h
      exact ⟨true,Fin.ext he.symm⟩
  · rintro ⟨h0,h1⟩ ⟨b,rfl⟩
    cases b
    · exact h0 rfl
    · exact h1 rfl

theorem openBondEmbed (h : Mat (d × d)) (n j : ℕ) (hj : j+1<n) :
    bond h n j = localEmbed (openPair n j hj) (h.submatrix boolConfig boolConfig) := by
  classical
  ext x y
  rw [LTI.RelativeSelection.bondEntry h n j hj,localEntry]
  have hp : (∀ i : Fin n, i.val≠j → i.val≠j+1 → x i=y i) ↔
      (∀ i : Fin n, i ∉ Set.range (openPair n j hj) → x i=y i) := by
    constructor
    · intro hh i hi
      obtain ⟨h0,h1⟩ := (openPairOutside n j hj i).mp hi
      exact hh i h0 h1
    · intro hh i h0 h1
      exact hh i ((openPairOutside n j hj i).mpr ⟨h0,h1⟩)
  by_cases ho : ∀ i : Fin n, i.val≠j → i.val≠j+1 → x i=y i
  · rw [if_pos ho,if_pos (hp.mp ho)]
    <;> rfl
  · rw [if_neg ho,if_neg (fun h => ho (hp.mpr h))]

theorem firstOutside (n : ℕ) (x y : Word d (n+1)) :
    (∀ i : Fin (n+1), i ∉ Set.range (firstSites n) → x i=y i) ↔ x 0=y 0 := by
  constructor
  · intro h
    apply h 0
    rintro ⟨i,hi⟩
    have he := congrArg (fun x : Fin (n+1) => x.val) hi
    change i.val+1=0 at he
    omega
  · intro h i
    refine Fin.cases (fun _ => h) (fun a ha => ?_) i
    exact (ha ⟨a,rfl⟩).elim

theorem lastOutside (n : ℕ) (x y : Word d (n+1)) :
    (∀ i : Fin (n+1), i ∉ Set.range (lastSites n) → x i=y i) ↔ x (Fin.last n)=y (Fin.last n) := by
  constructor
  · intro h
    apply h (Fin.last n)
    rintro ⟨i,hi⟩
    have he := congrArg (fun x : Fin (n+1) => x.val) hi
    change i.val=n at he
    exact (Nat.ne_of_lt i.isLt) he
  · intro h i
    refine Fin.lastCases (fun _ => h) (fun a ha => ?_) i
    exact (ha ⟨a,rfl⟩).elim

section Ring
variable (N : ℕ) [NeZero N]

theorem windowPair (n j : ℕ) (hn : n≤N) (hj : j+1<n) (ht : (1 : ZMod N)≠0) (i : ZMod N) :
    (openPair n j hj).trans (window N n hn i)=bondSites (i+(j : ZMod N)) 1 ht := by
  ext b
  cases b
  · rfl
  · change i+((j+1 : ℕ) : ZMod N)=i+(j : ZMod N)+1
    push_cast
    abel

theorem embedBond (h : Mat (d × d)) (n j : ℕ) (hn : n≤N) (hj : j+1<n)
    (ht : (1 : ZMod N)≠0) (i : ZMod N) :
    localEmbed (window N n hn i) (bond h n j)=periodicBond h 1 ht (i+(j : ZMod N)) := by
  rw [openBondEmbed h n j hj,embedCompose,windowPair N n j hn hj ht]
  <;> rfl
end Ring
end LTI.PeriodicSDPBridge

#print axioms LTI.PeriodicSDPBridge.embedAdd
#print axioms LTI.PeriodicSDPBridge.embedSub
#print axioms LTI.PeriodicSDPBridge.embedScale
#print axioms LTI.PeriodicSDPBridge.embedZero
#print axioms LTI.PeriodicSDPBridge.embedSum
#print axioms LTI.PeriodicSDPBridge.nestedOutside
#print axioms LTI.PeriodicSDPBridge.embedCompose
#print axioms LTI.PeriodicSDPBridge.openPairOutside
#print axioms LTI.PeriodicSDPBridge.openBondEmbed
#print axioms LTI.PeriodicSDPBridge.firstOutside
#print axioms LTI.PeriodicSDPBridge.lastOutside
#print axioms LTI.PeriodicSDPBridge.windowPair
#print axioms LTI.PeriodicSDPBridge.embedBond
