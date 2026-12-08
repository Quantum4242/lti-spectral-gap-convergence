import LTI.LocalEmbedding
import LTI.ExactSDP
import LTI.FiniteCorrelation

/-! Actual LTI moment bounds at the exact cutoff. -/
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.PhysicalLTIMoments
open LTI.Chain (Op Word bond expectation expectationTrace LocallyTI traceFirst traceLast)
open LTI.ParentHamiltonian (liftFirst liftLast)
open LTI.Kraus (energy energyNonneg energyMono)
open LTI.FiniteCorrelation (pairValue)
variable {d : Type*} [Fintype d] [DecidableEq d]
set_option maxHeartbeats 4000000
abbrev Interaction (d : Type*) := Matrix (d × d) (d × d) ℂ

theorem firstBondLift (h : Interaction d) (n j : ℕ) (hj : j+1<n) :
    liftFirst (bond h n j)=bond h (n+1) (j+1) := by
  classical
  let e : d × Word d n ≃ Word d (n+1) := Fin.consEquiv (fun _ => d)
  ext x y
  obtain ⟨⟨a,u⟩,rfl⟩ := e.surjective x
  obtain ⟨⟨b,v⟩,rfl⟩ := e.surjective y
  change LTI.Chain.liftAlong e (bond h n j) (e (a,u)) (e (b,v)) = _
  simp only [LTI.Chain.liftAlong,Matrix.of_apply,Equiv.symm_apply_apply]
  exact (LTI.RelativeSelection.consBond h n j hj a b u v).symm

theorem lastBondLift (h : Interaction d) (n j : ℕ) (hj : j+1<n) :
    liftLast (bond h n j)=bond h (n+1) j := by
  classical
  let e : d × Word d n ≃ Word d (n+1) := Fin.snocEquiv (fun _ => d)
  ext x y
  obtain ⟨⟨a,u⟩,rfl⟩ := e.surjective x
  obtain ⟨⟨b,v⟩,rfl⟩ := e.surjective y
  change LTI.Chain.liftAlong e (bond h n j) (e (a,u)) (e (b,v)) = _
  simp only [LTI.Chain.liftAlong,Matrix.of_apply,Equiv.symm_apply_apply]
  exact (LTI.RelativeSelection.snocBond h n j hj a b u v).symm

theorem firstProductLift (h : Interaction d) (n i j : ℕ) (hi : i+1<n) (hj : j+1<n) :
    liftFirst (bond h n i*bond h n j)=bond h (n+1) (i+1)*bond h (n+1) (j+1) := by
  have hm := LTI.ParentWindowGap.liftMul (Fin.consEquiv (fun _ : Fin (n+1) => d)) (bond h n i) (bond h n j)
  change liftFirst (bond h n i*bond h n j)=liftFirst (bond h n i)*liftFirst (bond h n j) at hm
  rw [hm,firstBondLift _ _ _ hi,firstBondLift _ _ _ hj]

theorem lastProductLift (h : Interaction d) (n i j : ℕ) (hi : i+1<n) (hj : j+1<n) :
    liftLast (bond h n i*bond h n j)=bond h (n+1) i*bond h (n+1) j := by
  have hm := LTI.ParentWindowGap.liftMul (Fin.snocEquiv (fun _ : Fin (n+1) => d)) (bond h n i) (bond h n j)
  change liftLast (bond h n i*bond h n j)=liftLast (bond h n i)*liftLast (bond h n j) at hm
  rw [hm,lastBondLift _ _ _ hi,lastBondLift _ _ _ hj]

theorem productShift (h : Interaction d) (n i j : ℕ) (ρ : Op d (n+1))
    (hti : LocallyTI ρ) (hi : i+1<n) (hj : j+1<n) :
    energy ρ (bond h (n+1) (i+1)*bond h (n+1) (j+1))=
      energy ρ (bond h (n+1) i*bond h (n+1) j) := by
  change expectation ρ _ = expectation ρ _
  rw [← firstProductLift h n i j hi hj,LTI.ParentWindowGap.firstExpectation,
    show traceFirst ρ=traceLast ρ from hti,← LTI.ParentWindowGap.lastExpectation,
    lastProductLift h n i j hi hj]

theorem productDistance (h : Interaction d) (n i s : ℕ) (ρ : Op d (n+1))
    (hti : LocallyTI ρ) (his : i+s+1<n+1) :
    energy ρ (bond h (n+1) i*bond h (n+1) (i+s))=
      energy ρ (bond h (n+1) 0*bond h (n+1) s) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := productShift h n i (i+s) ρ hti (by omega) (by omega)
    rw [show i+1+s=i+s+1 by omega,h]
    exact ih (by omega)

theorem reverseProductDistance (h : Interaction d) (n i s : ℕ) (ρ : Op d (n+1))
    (hti : LocallyTI ρ) (his : i+s+1<n+1) :
    energy ρ (bond h (n+1) (i+s)*bond h (n+1) i)=
      energy ρ (bond h (n+1) s*bond h (n+1) 0) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := productShift h n (i+s) i ρ hti (by omega) (by omega)
    rw [show i+1+s=i+s+1 by omega,h]
    exact ih (by omega)

theorem diagonalValue (h : Interaction d) (n i : ℕ) (ρ : Op d (n+1))
    (hti : LocallyTI ρ) (hi : i+1<n+1) :
    energy ρ (bond h (n+1) i*bond h (n+1) i)=
      energy ρ (bond h (n+1) 0*bond h (n+1) 0) := by
  simpa only [add_zero] using productDistance h n i 0 ρ hti (by omega)

theorem pairDistance (h : Interaction d) (n i j : ℕ) (ρ : Op d (n+1))
    (hti : LocallyTI ρ) (hij : i≤j) (hj : j+1<n+1) :
    pairValue ρ (bond h (n+1) i) (bond h (n+1) j)=
      pairValue ρ (bond h (n+1) 0) (bond h (n+1) (j-i)) := by
  unfold pairValue
  simp only [LTI.SewingEnergyAssembly.energyAdd]
  have he : i+(j-i)=j := by omega
  have h1 := productDistance h n i (j-i) ρ hti (by omega)
  have h2 := reverseProductDistance h n i (j-i) ρ hti (by omega)
  rw [he] at h1 h2
  rw [h1,h2]

theorem physicalBondPSD (h : Interaction d) (hp : h.PosSemidef) (n j : ℕ) (hj : j+1<n) :
    (bond h n j).PosSemidef := by
  rw [LTI.PeriodicSDPBridge.openBondEmbed h n j hj]
  exact LTI.PhysicalPeriodicBond.localPositive _ _ (hp.submatrix LTI.PhysicalPeriodicBond.boolConfig)

theorem openDisjointSites (n i j : ℕ) (hi : i+1<n) (hj : j+1<n) (hij : i+1<j) :
    ∀ a b : Bool, LTI.PeriodicSDPBridge.openPair n i hi a ≠ LTI.PeriodicSDPBridge.openPair n j hj b := by
  intro a b hab
  have he := congrArg (fun x : Fin n => x.val) hab
  cases a <;> cases b
  · change i=j at he
    omega
  · change i=j+1 at he
    omega
  · change i+1=j at he
    omega
  · change i+1=j+1 at he
    omega

theorem disjointBondProduct (h : Interaction d) (hp : h.PosSemidef) (n i j : ℕ)
    (hi : i+1<n) (hj : j+1<n) (hij : i+1<j) : (bond h n i*bond h n j).PosSemidef := by
  rw [LTI.PeriodicSDPBridge.openBondEmbed h n i hi,LTI.PeriodicSDPBridge.openBondEmbed h n j hj]
  exact LTI.PhysicalPeriodicBond.disjointPositive _ _ (openDisjointSites n i j hi hj hij) _ _
    (hp.submatrix LTI.PhysicalPeriodicBond.boolConfig) (hp.submatrix LTI.PhysicalPeriodicBond.boolConfig)

theorem disjointPairNonneg (h : Interaction d) (hp : h.PosSemidef) (n i j : ℕ)
    (ρ : Op d n) (hρ : ρ.PosSemidef) (hi : i+1<n) (hj : j+1<n) (hij : i+1<j) :
    0 ≤ pairValue ρ (bond h n i) (bond h n j) := by
  have hprod := disjointBondProduct h hp n i j hi hj hij
  have hrev : (bond h n j*bond h n i).PosSemidef := by
    have he := hprod.isHermitian.eq
    rw [Matrix.conjTranspose_mul,(physicalBondPSD h hp n j hj).isHermitian.eq,
      (physicalBondPSD h hp n i hi).isHermitian.eq] at he
    rw [he]
    exact hprod
  exact energyNonneg _ _ hρ (hprod.add hrev)

theorem bondSquareCap (h : Interaction d) (hcap : h*h≤h) (n j : ℕ) (hj : j+1<n) :
    bond h n j*bond h n j≤bond h n j := by
  classical
  let e := LTI.PeriodicSDPBridge.openPair n j hj
  let f := LTI.PhysicalPeriodicBond.boolConfig (d := d)
  have hsub : (h-h*h).PosSemidef := Matrix.le_iff.mp hcap
  have hh := LTI.PhysicalPeriodicBond.localPositive e _ (hsub.submatrix f)
  have he : (h-h*h).submatrix f f = h.submatrix f f-(h*h).submatrix f f := rfl
  have hmul : (h*h).submatrix f f = h.submatrix f f*h.submatrix f f :=
    (Matrix.submatrix_mul_equiv h h f f f).symm
  rw [he,LTI.PeriodicSDPBridge.embedSub,hmul,
    LTI.PhysicalPeriodicBond.localMul] at hh
  rw [LTI.PeriodicSDPBridge.openBondEmbed h n j hj]
  exact Matrix.le_iff.mpr hh

theorem objectiveLowerActual (h : Interaction d) (hp : h.PosSemidef) (hcap : h*h≤h)
    (n : ℕ) (hn : 3≤n) (ρ : Op d (n+1)) (hρ : LTI.ExactSDP.DualFeasible h n ρ) :
    -1 ≤ expectation ρ (LTI.ExactSDP.objective h n) := by
  let H : ℕ → Op d (n+1) := bond h (n+1)
  have h0 := physicalBondPSD h hp (n+1) 0 (by omega)
  have h1 := physicalBondPSD h hp (n+1) 1 (by omega)
  have heq := (diagonalValue h n 1 ρ hρ.2.1 (by omega)).symm
  have hnorm : energy ρ (H 0)=1 := hρ.2.2
  have he := energyMono ρ (H 0*H 0) (H 0) hρ.1 (bondSquareCap h hcap (n+1) 0 (by omega))
  rw [hnorm] at he
  have hrest (s : ℕ) (hs : 2 ≤ s) (hsc : s ≤ n-2) : 0 ≤ pairValue ρ (H 0) (H s) :=
    disjointPairNonneg h hp (n+1) 0 s ρ hρ.1 (by omega) (by omega) (by omega)
  have hlow := LTI.FiniteCorrelation.objectiveLower ρ H (n-2) (by omega) hρ.1
    h0.isHermitian h1.isHermitian heq he hrest
  change -1 ≤ energy ρ (LTI.ExactSDP.objective h n)
  unfold LTI.ExactSDP.objective
  rw [LTI.SewingEnergyAssembly.energyAdd,LTI.FiniteCorrelation.energySum]
  exact hlow

theorem cutoffRange (c : ℕ) (f : ℕ → ℝ) :
    (∑ s ∈ Finset.Icc 1 c, f s) = ∑ s ∈ Finset.range c, f (s+1) := by
  have he : Finset.Icc 1 c = (Finset.range c).image (fun s : ℕ => s+1) := by
    ext s
    simp only [Finset.mem_Icc,Finset.mem_image,Finset.mem_range]
    constructor
    · rintro ⟨hs,ht⟩
      exact ⟨s-1,by omega,by omega⟩
    · rintro ⟨t,ht,rfl⟩
      omega
  rw [he,Finset.sum_image]
  <;> aesop

theorem actualInteriorFirstMoment (h : Interaction d) (n m L : ℕ)
    (hvol : m+L ≤ n) (ρ : Op d (n+1)) (hρ : LTI.ExactSDP.DualFeasible h n ρ) :
    energy ρ (∑ i ∈ Finset.range L, bond h (n+1) (m+i)) = (L : ℝ) := by
  rw [LTI.FiniteCorrelation.energySum]
  calc
    _ = ∑ i ∈ Finset.range L, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hvalid : m+i+1 < n+1 := by have := Finset.mem_range.mp hi; omega
      change expectation ρ (bond h (n+1) (m+i)) = 1
      rw [LTI.RelativeSelection.uniformBondValue h n (m+i) ρ hρ.2.1 hvalid]
      exact hρ.2.2
    _ = _ := by simp

theorem actualInteriorSecondMoment (h : Interaction d) (hp : h.PosSemidef) (hcap : h*h≤h)
    (n m L : ℕ) (hn : 3≤n) (hL : 2≤L) (hc : L-1≤n-2) (hvol : m+L≤n)
    (ρ : Op d (n+1)) (hρ : LTI.ExactSDP.DualFeasible h n ρ) :
    energy ρ ((∑ i ∈ Finset.range L, bond h (n+1) (m+i)) *
      (∑ i ∈ Finset.range L, bond h (n+1) (m+i))) ≤
      (L : ℝ)*expectation ρ (LTI.ExactSDP.objective h n)+2 := by
  let H : ℕ → Op d (n+1) := fun i => bond h (n+1) (m+i)
  let e0 := energy ρ (bond h (n+1) 0*bond h (n+1) 0)
  let e : ℕ → ℝ := fun s => pairValue ρ (bond h (n+1) 0) (bond h (n+1) s)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  have hk' : L=k+1 := hk
  have hd (i : ℕ) (hi : i<k+1) : energy ρ (H i*H i)=e0 :=
    diagonalValue h n (m+i) ρ hρ.2.1 (by omega)
  have ho (i j : ℕ) (hij : i<j) (hj : j<k+1) : pairValue ρ (H i) (H j)=e (j-i) := by
    have hdist := pairDistance h n (m+i) (m+j) ρ hρ.2.1 (by omega) (by omega)
    simpa only [H,e,show m+j-(m+i)=j-i by omega] using hdist
  have h0 := physicalBondPSD h hp (n+1) 0 (by omega)
  have h1 := physicalBondPSD h hp (n+1) 1 (by omega)
  have hnorm : energy ρ (bond h (n+1) 0)=1 := hρ.2.2
  have hsq := energyMono ρ (bond h (n+1) 0*bond h (n+1) 0) (bond h (n+1) 0) hρ.1 (bondSquareCap h hcap (n+1) 0 (by omega))
  rw [hnorm] at hsq
  have hfirst : -2 ≤ e 1 := LTI.FiniteCorrelation.adjacentLower ρ _ _ hρ.1
    h0.isHermitian h1.isHermitian (diagonalValue h n 1 ρ hρ.2.1 (by omega)).symm hsq
  have hrest (s : ℕ) (hs : 2 ≤ s) (hsc : s ≤ n-2) : 0 ≤ e s :=
    disjointPairNonneg h hp (n+1) 0 s ρ hρ.1 (by omega) (by omega) (by omega)
  have hmoment := LTI.FiniteCorrelation.interiorSecondMoment ρ H k (n-2)
    (by omega) (by omega) e0 e hd ho hfirst hrest
  have hF : expectation ρ (LTI.ExactSDP.objective h n)=e0+∑ s ∈ Finset.range (n-2), e (s+1) := by
    change energy ρ (LTI.ExactSDP.objective h n)=_
    unfold LTI.ExactSDP.objective
    rw [LTI.SewingEnergyAssembly.energyAdd,LTI.FiniteCorrelation.energySum]
    change e0+(∑ s ∈ Finset.Icc 1 (n-2), e s)=_
    rw [cutoffRange]
  rw [hF,hk']
  exact hmoment

theorem actualDualBounded (h : Interaction d) (hp : h.PosSemidef) (hcap : h*h≤h)
    (n : ℕ) (hn : 3≤n) :
    BddBelow {x : ℝ | ∃ ρ : Op d (n+1), LTI.ExactSDP.DualFeasible h n ρ ∧
      x=expectation ρ (LTI.ExactSDP.objective h n)} := by
  refine ⟨-1,?_⟩
  rintro x ⟨ρ,hρ,rfl⟩
  exact objectiveLowerActual h hp hcap n hn ρ hρ
end LTI.PhysicalLTIMoments

#print axioms LTI.PhysicalLTIMoments.firstBondLift
#print axioms LTI.PhysicalLTIMoments.lastBondLift
#print axioms LTI.PhysicalLTIMoments.firstProductLift
#print axioms LTI.PhysicalLTIMoments.lastProductLift
#print axioms LTI.PhysicalLTIMoments.productShift
#print axioms LTI.PhysicalLTIMoments.productDistance
#print axioms LTI.PhysicalLTIMoments.reverseProductDistance
#print axioms LTI.PhysicalLTIMoments.diagonalValue
#print axioms LTI.PhysicalLTIMoments.pairDistance
#print axioms LTI.PhysicalLTIMoments.physicalBondPSD
#print axioms LTI.PhysicalLTIMoments.openDisjointSites
#print axioms LTI.PhysicalLTIMoments.disjointBondProduct
#print axioms LTI.PhysicalLTIMoments.disjointPairNonneg
#print axioms LTI.PhysicalLTIMoments.bondSquareCap
#print axioms LTI.PhysicalLTIMoments.objectiveLowerActual
#print axioms LTI.PhysicalLTIMoments.cutoffRange
#print axioms LTI.PhysicalLTIMoments.actualInteriorFirstMoment
#print axioms LTI.PhysicalLTIMoments.actualInteriorSecondMoment
#print axioms LTI.PhysicalLTIMoments.actualDualBounded
