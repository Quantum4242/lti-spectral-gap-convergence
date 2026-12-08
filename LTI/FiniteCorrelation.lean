import LTI.SewingEnergyAssembly
import LTI

/-! Exact finite-volume second moments from translation-invariant
correlations. Distance one is the only potentially negative term. -/
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.FiniteCorrelation
open LTI.Kraus (energy energyMono energyNonneg)
open LTI.SewingEnergyAssembly (energyAdd)
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Mat := Matrix I I ℂ
set_option maxHeartbeats 1000000

def pairValue (rho A B : Mat (I := I)) : ℝ := energy rho (A*B+B*A)

theorem adjacentLower (rho A B : Mat (I := I)) (hrho : rho.PosSemidef)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (heq : energy rho (A*A)=energy rho (B*B))
    (hcap : energy rho (A*A) ≤ 1) :
    -2 ≤ pairValue rho A B := by
  have hp : ((A+B)*(A+B)).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (A+B)
    rwa [(hA.add hB).eq] at h
  have he := energyNonneg rho _ hrho hp
  simp only [Matrix.add_mul, Matrix.mul_add, energyAdd] at he
  unfold pairValue
  rw [energyAdd]
  linarith

theorem objectiveLower (rho : Mat (I := I)) (H : ℕ → Mat (I := I))
    (c : ℕ) (hc : 1 ≤ c) (hrho : rho.PosSemidef)
    (h0 : (H 0).IsHermitian) (h1 : (H 1).IsHermitian)
    (heq : energy rho (H 0*H 0)=energy rho (H 1*H 1))
    (hcap : energy rho (H 0*H 0)≤1)
    (hnon : ∀ s : ℕ, 2 ≤ s → s ≤ c → 0 ≤ pairValue rho (H 0) (H s)) :
    -1 ≤ energy rho (H 0*H 0) + ∑ s ∈ Finset.Icc 1 c, pairValue rho (H 0) (H s) := by
  have hp : ((H 0+H 1)*(H 0+H 1)).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (H 0+H 1)
    rwa [(h0.add h1).eq] at h
  have he := energyNonneg rho _ hrho hp
  simp only [Matrix.add_mul, Matrix.mul_add, energyAdd] at he
  have ht : Finset.Icc 1 c = insert 1 (Finset.Icc 2 c) := by
    ext s
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hn : (1 : ℕ) ∉ Finset.Icc 2 c := by simp
  rw [ht,Finset.sum_insert hn]
  have hsum : 0 ≤ ∑ s ∈ Finset.Icc 2 c, pairValue rho (H 0) (H s) :=
    Finset.sum_nonneg (fun s hs => hnon s (Finset.mem_Icc.mp hs).1 (Finset.mem_Icc.mp hs).2)
  unfold pairValue at *
  rw [energyAdd]
  linarith

theorem energySum (rho : Mat (I := I)) {J : Type*} (S : Finset J) (A : J → Mat (I := I)) :
    energy rho (∑ j ∈ S, A j)=∑ j ∈ S, energy rho (A j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [energy]
  | insert j S hj ih => rw [Finset.sum_insert hj, energyAdd, ih, Finset.sum_insert hj]

theorem extendSquare (rho : Mat (I := I)) (H : ℕ → Mat (I := I)) (n : ℕ) :
    energy rho ((∑ i ∈ Finset.range (n+1), H i)*(∑ i ∈ Finset.range (n+1), H i)) =
      energy rho ((∑ i ∈ Finset.range n, H i)*(∑ i ∈ Finset.range n, H i)) +
      energy rho (H n*H n) + ∑ i ∈ Finset.range n, pairValue rho (H i) (H n) := by
  rw [Finset.sum_range_succ]
  simp only [Matrix.add_mul, Matrix.mul_add, energyAdd, Matrix.sum_mul, Matrix.mul_sum, energySum,
    pairValue, Finset.sum_add_distrib]
  ring

theorem squareTriangleCount (rho : Mat (I := I)) (H : ℕ → Mat (I := I)) (n : ℕ)
    (e0 : ℝ) (e : ℕ → ℝ)
    (hdiag : ∀ i < n, energy rho (H i*H i)=e0)
    (hoff : ∀ i j, i<j → j<n → pairValue rho (H i) (H j)=e (j-i)) :
    energy rho ((∑ i ∈ Finset.range n, H i)*(∑ i ∈ Finset.range n, H i)) =
      (n : ℝ)*e0 + ∑ j ∈ Finset.range n, ∑ s ∈ Finset.range j, e (s+1) := by
  induction n with
  | zero => simp [energy]
  | succ n ih =>
    have hd : ∀ i<n, energy rho (H i*H i)=e0 := fun i hi => hdiag i (by omega)
    have ho : ∀ i j, i<j → j<n → pairValue rho (H i) (H j)=e (j-i) :=
      fun i j hij hj => hoff i j hij (by omega)
    rw [extendSquare,ih hd ho,hdiag n (by omega),Finset.sum_range_succ]
    have hrow : (∑ i ∈ Finset.range n, pairValue rho (H i) (H n)) =
        ∑ s ∈ Finset.range n, e (s+1) := by
      calc
        _ = ∑ i ∈ Finset.range n, e (n-i) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hoff i n (Finset.mem_range.mp hi) (by omega)
        _ = ∑ i ∈ Finset.range n, e ((n-1-i)+1) := by
          apply Finset.sum_congr rfl
          intro i hi
          congr 1
          have := Finset.mem_range.mp hi
          omega
        _ = _ := Finset.sum_range_reflect (fun s => e (s+1)) n
    rw [hrow]
    push_cast
    ring

theorem triangleWeights (e : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), ∑ s ∈ Finset.range j, e (s+1)) =
      ∑ s ∈ Finset.range n, ((n-s : ℕ) : ℝ)*e (s+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Finset.sum_range_succ (f := fun s => ((n+1-s : ℕ) : ℝ)*e (s+1)),
      Finset.sum_range_succ (f := fun s => e (s+1))]
    have h : (∑ s ∈ Finset.range n, ((n+1-s : ℕ) : ℝ)*e (s+1)) =
        (∑ s ∈ Finset.range n, ((n-s : ℕ) : ℝ)*e (s+1)) +
        ∑ s ∈ Finset.range n, e (s+1) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s hs
      have hn := Finset.mem_range.mp hs
      have hh : n+1-s=(n-s)+1 := by omega
      rw [hh,Nat.cast_add,Nat.cast_one]
      ring
    rw [h,show n+1-n=1 by omega,Nat.cast_one,one_mul]
    ring

theorem interiorSecondMoment (rho : Mat (I := I)) (H : ℕ → Mat (I := I))
    (n c : ℕ) (hn : 1 ≤ n) (hc : n ≤ c) (e0 : ℝ) (e : ℕ → ℝ)
    (hdiag : ∀ i<n+1, energy rho (H i*H i)=e0)
    (hoff : ∀ i j, i<j → j<n+1 → pairValue rho (H i) (H j)=e (j-i))
    (hfirst : -2 ≤ e 1) (hrest : ∀ s : ℕ, 2 ≤ s → s ≤ c → 0 ≤ e s) :
    energy rho ((∑ i ∈ Finset.range (n+1), H i)*(∑ i ∈ Finset.range (n+1), H i)) ≤
      ((n+1 : ℕ) : ℝ)*(e0+∑ s ∈ Finset.range c, e (s+1))+2 := by
  rw [squareTriangleCount rho H (n+1) e0 e hdiag hoff,triangleWeights]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h1 : (∑ s ∈ Finset.range (k+1), ((k+1-s : ℕ) : ℝ)*e (s+1)) =
      ((k+1 : ℕ) : ℝ)*e 1 + ∑ s ∈ Finset.range k, ((k-s : ℕ) : ℝ)*e (s+2) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero]
    have hh : (∑ s ∈ Finset.range k, ((k+1-(s+1) : ℕ) : ℝ)*e (s+1+1)) =
      ∑ s ∈ Finset.range k, ((k-s : ℕ) : ℝ)*e (s+2) := by
      apply Finset.sum_congr rfl
      intro s _
      congr 2 <;> omega
    rw [hh]
    ring
  rw [h1]
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
  have h2 : (∑ s ∈ Finset.range (l+1), e (s+1)) = e 1 + ∑ s ∈ Finset.range l, e (s+2) := by
    rw [Finset.sum_range_succ']
    ring
  rw [h2]
  have hsum : (∑ s ∈ Finset.range k, ((k-s : ℕ) : ℝ)*e (s+2)) ≤
      ((k+1+1 : ℕ) : ℝ)*∑ s ∈ Finset.range l, e (s+2) := by
    rw [Finset.mul_sum]
    have hsub : Finset.range k ⊆ Finset.range l := Finset.range_mono (by omega)
    calc
      _ ≤ ∑ s ∈ Finset.range l, ((k-s : ℕ) : ℝ)*e (s+2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s hs _ =>
          mul_nonneg (by positivity) (hrest (s+2) (by omega) (by have := Finset.mem_range.mp hs; omega)))
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_right
        · exact_mod_cast (show k-s ≤ k+1+1 by omega)
        · exact hrest (s+2) (by omega) (by have := Finset.mem_range.mp hs; omega)
  push_cast at hsum ⊢
  nlinarith only [hsum,hfirst]
end LTI.FiniteCorrelation

#print axioms LTI.FiniteCorrelation.adjacentLower
#print axioms LTI.FiniteCorrelation.objectiveLower
#print axioms LTI.FiniteCorrelation.energySum
#print axioms LTI.FiniteCorrelation.extendSquare
#print axioms LTI.FiniteCorrelation.squareTriangleCount
#print axioms LTI.FiniteCorrelation.triangleWeights
#print axioms LTI.FiniteCorrelation.interiorSecondMoment
