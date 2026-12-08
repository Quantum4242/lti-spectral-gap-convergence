import LTI.IntervalGeometry
import LTI.PhysicalLTIMoments
import LTI.PeriodicSDPBridge
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Actual periodic Hamiltonian and exact interior, seam and buffer partition. -/
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.RingHamiltonianGeometry
open LTI.Chain (Word Op bond)
open LTI.PhysicalPeriodicBond (Config Mat localEmbed localEntry periodicBond)
open LTI.IntervalGeometry (intervalSites intervalLift)
open LTI.PeriodicRingIndex (window)
variable {d : Type*} [Fintype d] [DecidableEq d]
set_option maxHeartbeats 2000000

section Ring
variable (N : ℕ) [NeZero N]

def siteChart (i : ZMod N) : Fin N ≃ ZMod N where
  toFun a := i+(a.val : ZMod N)
  invFun j := ⟨(j-i).val,ZMod.val_lt _⟩
  left_inv := by
    intro a
    apply Fin.ext
    change (i+(a.val : ZMod N)-i).val=a.val
    rw [show i+(a.val : ZMod N)-i=(a.val : ZMod N) by abel,
      ZMod.val_natCast_of_lt a.isLt]
  right_inv := by
    intro j
    change i+((j-i).val : ZMod N)=j
    rw [ZMod.natCast_zmod_val]
    abel

def wordChart (i : ZMod N) : Config (ZMod N) d ≃ Word d N where
  toFun x := fun a => x (siteChart N i a)
  invFun w := fun j => w ((siteChart N i).symm j)
  left_inv := by
    intro x
    funext j
    change x (siteChart N i ((siteChart N i).symm j))=x j
    rw [Equiv.apply_symm_apply]
  right_inv := by
    intro w
    funext a
    change w ((siteChart N i).symm (siteChart N i a))=w a
    rw [Equiv.symm_apply_apply]

theorem chartWindow (i : ZMod N) : (siteChart N i).toEmbedding = window N N le_rfl i := by
  ext a
  rfl

theorem fullWindowReindex (i : ZMod N) (H : Op d N) :
    localEmbed (window N N le_rfl i) H = H.submatrix (wordChart N i) (wordChart N i) := by
  classical
  ext x y
  rw [localEntry]
  have ho : ∀ j : ZMod N, j ∉ Set.range (window N N le_rfl i) → x j=y j := by
    intro j hj
    obtain ⟨a,ha⟩ := (siteChart N i).surjective j
    exact (hj ⟨a,ha⟩).elim
  rw [if_pos ho]
  rfl

theorem windowInterval (n l j : ℕ) (hn : n≤N) (hj : j+l≤n) (i : ZMod N) :
    (intervalSites n l j hj).trans (window N n hn i)=window N l (by omega) (i+(j : ZMod N)) := by
  ext a
  change i+((j+a.val : ℕ) : ZMod N)=(i+(j : ZMod N))+(a.val : ZMod N)
  push_cast
  abel

theorem intervalRingLift (n l j : ℕ) (hn : n≤N) (hj : j+l≤n)
    (i : ZMod N) (H : Op d l) :
    localEmbed (window N n hn i) (intervalLift n l j hj H) =
      localEmbed (window N l (by omega) (i+(j : ZMod N))) H := by
  unfold intervalLift
  rw [LTI.PeriodicSDPBridge.embedCompose,windowInterval]

noncomputable def arcSum (H : ZMod N → Mat (Config (ZMod N) d)) (i : ZMod N) (l : ℕ) :=
  ∑ j ∈ Finset.range l, H (i+(j : ZMod N))

theorem totalAsArc (H : ZMod N → Mat (Config (ZMod N) d)) (i : ZMod N) :
    LTI.PeriodicCertificate.total H=arcSum N H i N := by
  unfold LTI.PeriodicCertificate.total arcSum
  calc
    _ = ∑ j : Fin N, H (siteChart N i j) := ((siteChart N i).sum_comp H).symm
    _ = _ := (Finset.sum_range (fun j : ℕ => H (i+(j : ZMod N)))).symm

theorem arcSumAdd (H : ZMod N → Mat (Config (ZMod N) d)) (i : ZMod N) (l r : ℕ) :
    arcSum N H i (l+r)=arcSum N H i l+arcSum N H (i+(l : ZMod N)) r := by
  unfold arcSum
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  push_cast
  abel

theorem arcSumPSD (H : ZMod N → Mat (Config (ZMod N) d)) (hH : ∀ i, (H i).PosSemidef)
    (i : ZMod N) (l : ℕ) : (arcSum N H i l).PosSemidef := by
  unfold arcSum
  exact Matrix.posSemidef_sum _ (fun j _ => hH _)

theorem ringArcLift (h : Mat (d × d)) (ht : (1 : ZMod N)≠0)
    (l : ℕ) (hl : l+1≤N) (i : ZMod N) :
    localEmbed (window N (l+1) hl i) (∑ j ∈ Finset.range l, bond h (l+1) j)=
      arcSum N (periodicBond h 1 ht) i l := by
  rw [LTI.PeriodicSDPBridge.embedSum]
  unfold arcSum
  apply Finset.sum_congr rfl
  intro j hj
  exact LTI.PeriodicSDPBridge.embedBond N h (l+1) j hl
    (by have := Finset.mem_range.mp hj; omega) ht i

theorem physicalRingPartition (h : Mat (d × d)) (ht : (1 : ZMod N)≠0)
    (n m r : ℕ) (hr : 1≤r) (hn : 2*m+1≤n) (hN : N=n+r) :
    let H := periodicBond h 1 ht
    let L := n-2*m-1
    LTI.PeriodicCertificate.total H =
      arcSum N H (m : ZMod N) L +
      (arcSum N H ((n-m-1 : ℕ) : ZMod N) (m+1) +
        arcSum N H ((N-1 : ℕ) : ZMod N) (m+1)) +
      arcSum N H (n : ZMod N) (r-1) := by
  dsimp only
  let H := periodicBond h 1 ht
  let L := n-2*m-1
  have hlen : N=L+(m+1)+(r-1)+(m+1) := by dsimp [L]; omega
  have h1 : ((m : ZMod N)+(L : ZMod N))=((n-m-1 : ℕ) : ZMod N) := by
    rw [← Nat.cast_add]
    congr 1
    dsimp [L]
    omega
  have h2 : ((m : ZMod N)+((L+(m+1) : ℕ) : ZMod N))=(n : ZMod N) := by
    rw [← Nat.cast_add]
    congr 1
    dsimp [L]
    omega
  have h3 : ((m : ZMod N)+((L+(m+1)+(r-1) : ℕ) : ZMod N))=((N-1 : ℕ) : ZMod N) := by
    rw [← Nat.cast_add]
    congr 1
    dsimp [L]
    omega
  calc
    LTI.PeriodicCertificate.total H = arcSum N H (m : ZMod N) N := totalAsArc N H _
    _ = arcSum N H (m : ZMod N) (L+(m+1)+(r-1)+(m+1)) :=
      congrArg (arcSum N H (m : ZMod N)) hlen
    _ = _ := by
      rw [arcSumAdd N H _ (L+(m+1)+(r-1)) (m+1),h3,
        arcSumAdd N H _ (L+(m+1)) (r-1),h2,arcSumAdd N H _ L (m+1),h1]
      abel
end Ring

theorem intervalBond (h : Mat (d × d)) (n l j k : ℕ) (hj : j+l≤n) (hk : k+1<l) :
    intervalLift n l j hj (bond h l k)=bond h n (j+k) := by
  unfold intervalLift
  rw [LTI.PeriodicSDPBridge.openBondEmbed h l k hk,
    LTI.PeriodicSDPBridge.embedCompose,
    LTI.PeriodicSDPBridge.openBondEmbed h n (j+k) (by omega)]
  have he : (LTI.PeriodicSDPBridge.openPair l k hk).trans (intervalSites n l j hj)=
      LTI.PeriodicSDPBridge.openPair n (j+k) (by omega) := by
    ext b
    cases b
    · rfl
    · change j+(k+1)=j+k+1
      omega
  rw [he]

theorem intervalBondSum (h : Mat (d × d)) (n l j : ℕ) (hj : j+l+1≤n) :
    intervalLift n (l+1) j (by omega) (∑ k ∈ Finset.range l, bond h (l+1) k)=
      ∑ k ∈ Finset.range l, bond h n (j+k) := by
  have he := LTI.PeriodicSDPBridge.embedSum (intervalSites n (l+1) j (by omega))
    (Finset.range l) (bond h (l+1))
  change intervalLift n (l+1) j (by omega) (∑ k ∈ Finset.range l, bond h (l+1) k) =
    ∑ k ∈ Finset.range l, intervalLift n (l+1) j (by omega) (bond h (l+1) k) at he
  rw [he]
  apply Finset.sum_congr rfl
  intro k hk
  exact intervalBond h n (l+1) j k (by omega) (by have := Finset.mem_range.mp hk; omega)

section Cap
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem squareCap (H : Mat I) (hH : H.PosSemidef) (M : ℝ) (hM : 0≤M)
    (hcap : H≤(M : ℂ) • (1 : Mat I)) :
    H*H≤((M^2 : ℝ) : ℂ) • (1 : Mat I) := by
  have hscalar (r : ℝ) : algebraMap ℝ (Mat I) r = (r : ℂ) • (1 : Mat I) := by
    rw [Algebra.algebraMap_eq_smul_one]
    ext x y
    simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
  have ha : H≤algebraMap ℝ (Mat I) M := by
    rw [hscalar]
    exact hcap
  have hn := (CStarAlgebra.norm_le_iff_le_algebraMap H hM hH.nonneg).2 ha
  have hs : (H*H).PosSemidef := by
    have hp := Matrix.posSemidef_conjTranspose_mul_self H
    rwa [hH.isHermitian.eq] at hp
  have hb : ‖H*H‖≤M^2 := by
    calc
      _ ≤ ‖H‖*‖H‖ := norm_mul_le _ _
      _ ≤ M*M := mul_le_mul hn hn (norm_nonneg _) hM
      _ = M^2 := by ring
  have hc := (CStarAlgebra.norm_le_iff_le_algebraMap (H*H) (sq_nonneg M) hs.nonneg).1 hb
  rw [hscalar] at hc
  exact hc
end Cap
end LTI.RingHamiltonianGeometry

#print axioms LTI.RingHamiltonianGeometry.chartWindow
#print axioms LTI.RingHamiltonianGeometry.fullWindowReindex
#print axioms LTI.RingHamiltonianGeometry.windowInterval
#print axioms LTI.RingHamiltonianGeometry.intervalRingLift
#print axioms LTI.RingHamiltonianGeometry.totalAsArc
#print axioms LTI.RingHamiltonianGeometry.arcSumAdd
#print axioms LTI.RingHamiltonianGeometry.arcSumPSD
#print axioms LTI.RingHamiltonianGeometry.ringArcLift
#print axioms LTI.RingHamiltonianGeometry.physicalRingPartition
#print axioms LTI.RingHamiltonianGeometry.intervalBond
#print axioms LTI.RingHamiltonianGeometry.intervalBondSum
#print axioms LTI.RingHamiltonianGeometry.squareCap
