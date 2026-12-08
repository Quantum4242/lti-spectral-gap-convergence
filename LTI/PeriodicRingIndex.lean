import Mathlib
import LTI.PeriodicCertificate

/-! Exact cutoff arithmetic on the actual finite cyclic ring.
The index n corresponds to an SDP window of n+1 sites. -/
open scoped BigOperators
namespace LTI.PeriodicRingIndex
variable (N : ℕ) [NeZero N]

def window (n : ℕ) (hn : n ≤ N) (i : ZMod N) : Fin n ↪ ZMod N where
  toFun a := i+(a.val : ZMod N)
  inj' := by
    intro a b h
    have he := congrArg ZMod.val (add_left_cancel h)
    rw [ZMod.val_natCast_of_lt (a.isLt.trans_le hn),ZMod.val_natCast_of_lt (b.isLt.trans_le hn)] at he
    exact Fin.ext he

def firstSites (n : ℕ) : Fin n ↪ Fin (n+1) := ⟨Fin.succ,by
  intro a b h
  apply Fin.ext
  have he := congrArg Fin.val h
  simp only [Fin.val_succ] at he
  omega⟩

def lastSites (n : ℕ) : Fin n ↪ Fin (n+1) := ⟨Fin.castSucc,by
  intro a b h
  apply Fin.ext
  exact congrArg (fun x : Fin (n+1) => x.val) h⟩

theorem windowFirst (n : ℕ) (hn : n+1 ≤ N) (i : ZMod N) :
    (firstSites n).trans (window N (n+1) hn i)=window N n (by omega) (i+1) := by
  ext a
  change i+((a.val+1 : ℕ) : ZMod N)=(i+1)+(a.val : ZMod N)
  push_cast
  abel

theorem windowLast (n : ℕ) (hn : n+1 ≤ N) (i : ZMod N) :
    (lastSites n).trans (window N (n+1) hn i)=window N n (by omega) i := by
  ext a
  rfl

def offsets (n : ℕ) : Finset (ZMod N) :=
  (Finset.Icc 1 (n-2)).image (fun s : ℕ => (s : ZMod N))

theorem offsetOne (n : ℕ) (hn : 3 ≤ n) : (1 : ZMod N) ∈ offsets N n := by
  exact Finset.mem_image.mpr ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩,by simp⟩

theorem offsetInjective (n : ℕ) (hn : n+1 ≤ N) :
    Set.InjOn (fun s : ℕ => (s : ZMod N)) (↑(Finset.Icc 1 (n-2)) : Set ℕ) := by
  intro a ha b hb he
  have ha' := (Finset.mem_Icc.mp ha).2
  have hb' := (Finset.mem_Icc.mp hb).2
  have h := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (by omega : a < N),ZMod.val_natCast_of_lt (by omega : b < N)] at h
  exact h

theorem offsetZero (n : ℕ) (hn : n+1 ≤ N) : (0 : ZMod N) ∉ offsets N n := by
  intro h
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp h
  obtain ⟨ha1,ha2⟩ := Finset.mem_Icc.mp ha
  have hval := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (by omega : a < N),ZMod.val_zero] at hval
  omega

theorem offsetDisjoint (n : ℕ) (hn : 2*n+1 ≤ N) :
    Disjoint (offsets N n) ((offsets N n).image fun s => -s) := by
  apply Finset.disjoint_left.mpr
  intro s hs hneg
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hneg
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨ha1,ha2⟩ := Finset.mem_Icc.mp ha
  obtain ⟨hb1,hb2⟩ := Finset.mem_Icc.mp hb
  have heq : ((a+b : ℕ) : ZMod N)=0 := by
    push_cast
    rw [← he]
    simp
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt (by omega : a+b < N),ZMod.val_zero] at hval
  omega

theorem stepNonzero (hN : 2 ≤ N) : (1 : ZMod N) ≠ 0 := by
  intro h
  have he : ((1 : ℕ) : ZMod N) = 0 := by simpa only [Nat.cast_one] using h
  have hv := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (by omega : 1 < N),ZMod.val_zero] at hv
  omega
end LTI.PeriodicRingIndex

#print axioms LTI.PeriodicRingIndex.windowFirst
#print axioms LTI.PeriodicRingIndex.windowLast
#print axioms LTI.PeriodicRingIndex.offsetOne
#print axioms LTI.PeriodicRingIndex.offsetInjective
#print axioms LTI.PeriodicRingIndex.offsetZero
#print axioms LTI.PeriodicRingIndex.offsetDisjoint
#print axioms LTI.PeriodicRingIndex.stepNonzero
