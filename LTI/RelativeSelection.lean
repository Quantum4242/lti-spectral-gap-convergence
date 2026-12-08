import LTI.Chain

/-! Actual finite LTI restrictions, normalized bad-state selection,
and translation of local nearest-neighbor expectations. -/
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open LTI.Chain
namespace LTI.RelativeSelection
variable {d : Type*} [Fintype d] [DecidableEq d]
set_option maxHeartbeats 1000000

theorem traceEndsCommute (n : ℕ) (rho : Op d (n+2)) :
    traceFirst (traceLast rho) = traceLast (traceFirst rho) := by
  ext x y
  simp only [traceFirst, traceLast, Fin.cons_snoc_eq_snoc_cons]
  exact Finset.sum_comm

theorem traceFirstLTI (n : ℕ) (rho : Op d (n+2)) (h : LocallyTI rho) :
    LocallyTI (traceFirst rho) := by
  change traceFirst rho = traceLast rho at h
  change traceFirst (traceFirst rho) = traceLast (traceFirst rho)
  calc
    _ = traceFirst (traceLast rho) := congrArg (fun x : Op d (n+1) => traceFirst x) h
    _ = _ := traceEndsCommute n rho

theorem traceLastLTI (n : ℕ) (rho : Op d (n+2)) (h : LocallyTI rho) :
    LocallyTI (traceLast rho) := by
  change traceFirst rho = traceLast rho at h
  rw [← h]
  exact traceFirstLTI n rho h

theorem centerTraceTwo (m : ℕ) (rho : Op d (2*(m+1)+1)) :
    centerTrace m rho = traceLast (traceFirst rho) := by
  ext x y
  simp only [centerTrace, Matrix.of_apply, traceLast, traceFirst]
  exact Finset.sum_comm

theorem centerTraceLTI (m : ℕ) (rho : Op d (2*(m+1)+1)) (h : LocallyTI rho) :
    LocallyTI (centerTrace m rho) := by
  rw [centerTraceTwo]
  exact traceLastLTI (2*m) (traceFirst rho) (traceFirstLTI (2*m+1) rho h)

theorem centeredRestrictionLTI (N m : ℕ) (rho : Op d (2*N+1))
    (h : LocallyTI rho) (hm : m ≤ N) :
    LocallyTI (centeredRestriction N rho m) := by
  induction N generalizing m with
  | zero =>
    have he : m = 0 := by omega
    subst m
    rw [centeredRestrictionTop]
    exact h
  | succ N ih =>
    by_cases he : m = N+1
    · subst m
      rw [centeredRestrictionTop]
      exact h
    · rw [centeredRestrictionBelow N m rho (by omega)]
      exact ih m (centerTrace N rho) (centerTraceLTI N rho h) (by omega)

theorem centeredRestrictionCompose (N m k : ℕ) (rho : Op d (2*N+1))
    (hk : k ≤ m) (hm : m ≤ N) :
    centeredRestriction m (centeredRestriction N rho m) k =
      centeredRestriction N rho k := by
  induction N generalizing m with
  | zero =>
    have he : m = 0 := by omega
    subst m
    rw [centeredRestrictionTop]
  | succ N ih =>
    by_cases he : m = N+1
    · subst m
      rw [centeredRestrictionTop]
    · rw [centeredRestrictionBelow N m rho (by omega),
          centeredRestrictionBelow N k rho (by omega)]
      exact ih m (centerTrace N rho) hk (by omega)

theorem locallyTIScale (N : ℕ) (rho : Op d (N+1)) (h : LocallyTI rho) (c : ℂ) :
    LocallyTI (c • rho) := by
  have h1 : traceFirst (c • rho) = c • traceFirst rho := by
    ext x y
    simp [traceFirst, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  have h2 : traceLast (c • rho) = c • traceLast rho := by
    ext x y
    simp [traceLast, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  change traceFirst (c • rho) = traceLast (c • rho)
  change traceFirst rho = traceLast rho at h
  rw [h1,h2,h]

def admissible (N : ℕ) (rho : Op d (2*N+1)) : Prop :=
  Positive rho ∧ LocallyTI rho

noncomputable def localValue (N k : ℕ) (rho : Op d (2*N+1)) (A : Op d (2*k+1)) : ℝ :=
  expectation (centeredRestriction N rho k) A

theorem localValueScale (N k : ℕ) (rho : Op d (2*N+1)) (A : Op d (2*k+1))
    (a : ℝ) (hk : k ≤ N) :
    localValue N k ((a : ℂ) • rho) A = a * localValue N k rho A := by
  unfold localValue
  rw [centeredRestrictionExpectation N k _ A hk,
      centeredRestrictionExpectation N k rho A hk, expectationRealScale]

theorem comparisonPropagates (m k l : ℕ) (A : Op d (2*k+1)) (B : Op d (2*l+1))
    (hk : k ≤ m) (hl : l ≤ m) (C : ℝ)
    (hc : ∀ rho : Op d (2*m+1), admissible m rho →
      localValue m k rho A ≤ C * localValue m l rho B) :
    ∀ N : ℕ, m ≤ N → ∀ rho : Op d (2*N+1), admissible N rho →
      localValue N k rho A ≤ C * localValue N l rho B := by
  intro N hm rho hr
  have hs : admissible m (centeredRestriction N rho m) :=
    ⟨(centeredRestrictionState N m rho hr.1 hm).1,
      centeredRestrictionLTI N m rho hr.2 hm⟩
  have hh := hc (centeredRestriction N rho m) hs
  unfold localValue at hh ⊢
  rw [centeredRestrictionCompose N m k rho hk hm,
      centeredRestrictionCompose N m l rho hl hm] at hh
  exact hh

theorem violationAtLevel (k l : ℕ) (A : Op d (2*k+1)) (B : Op d (2*l+1))
    (hno : ¬ ∃ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, m ≤ N →
      ∀ rho : Op d (2*N+1), admissible N rho →
        localValue N k rho A ≤ C * localValue N l rho B)
    (N : ℕ) (hk : k ≤ N) (hl : l ≤ N) (C : ℝ) (hC : 0 < C) :
    ∃ rho : Op d (2*N+1), admissible N rho ∧
      C * localValue N l rho B < localValue N k rho A := by
  classical
  by_contra hn
  have hb : ∀ rho : Op d (2*N+1), admissible N rho →
      localValue N k rho A ≤ C * localValue N l rho B := by
    intro rho hr
    by_contra hh
    exact hn ⟨rho,hr,lt_of_not_ge hh⟩
  exact hno ⟨N,C,hC,comparisonPropagates N k l A B hk hl C hb⟩

theorem normalizeViolation (N k l : ℕ) (A : Op d (2*k+1)) (B : Op d (2*l+1))
    (hk : k ≤ N) (hl : l ≤ N) (C : ℝ) (hC : 0 < C)
    (rho : Op d (2*N+1)) (hr : admissible N rho)
    (he : 0 ≤ localValue N l rho B)
    (hv : C * localValue N l rho B < localValue N k rho A) :
    ∃ tau : Op d (2*N+1), admissible N tau ∧
      localValue N k tau A = 1 ∧
      0 ≤ localValue N l tau B ∧ localValue N l tau B < C⁻¹ := by
  let p := localValue N k rho A
  have hp : 0 < p := lt_of_le_of_lt (mul_nonneg hC.le he) hv
  let tau : Op d (2*N+1) := ((p⁻¹ : ℝ) : ℂ) • rho
  refine ⟨tau,⟨positiveRealScale rho hr.1 p⁻¹ (inv_nonneg.mpr hp.le),
    locallyTIScale (2*N) rho hr.2 _⟩, ?_, ?_, ?_⟩
  · change localValue N k (((p⁻¹ : ℝ) : ℂ) • rho) A = 1
    rw [localValueScale N k rho A p⁻¹ hk]
    exact inv_mul_cancel₀ (ne_of_gt hp)
  · change 0 ≤ localValue N l (((p⁻¹ : ℝ) : ℂ) • rho) B
    rw [localValueScale N l rho B p⁻¹ hl]
    exact mul_nonneg (inv_nonneg.mpr hp.le) he
  · change localValue N l (((p⁻¹ : ℝ) : ℂ) • rho) B < C⁻¹
    rw [localValueScale N l rho B p⁻¹ hl, mul_comm, ← div_eq_mul_inv]
    apply (div_lt_iff₀ hp).mpr
    rw [mul_comm (C⁻¹) p, ← div_eq_mul_inv]
    exact (lt_div_iff₀ hC).mpr (by simpa only [mul_comm] using hv)

theorem selectNormalizedBad (k l : ℕ) (A : Op d (2*k+1)) (B : Op d (2*l+1))
    (hno : ¬ ∃ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, m ≤ N →
      ∀ rho : Op d (2*N+1), admissible N rho →
        localValue N k rho A ≤ C * localValue N l rho B)
    (hnonneg : ∀ N : ℕ, l ≤ N → ∀ rho : Op d (2*N+1), admissible N rho →
      0 ≤ localValue N l rho B)
    (N : ℕ) (hk : k ≤ N) (hl : l ≤ N) :
    ∃ rho : Op d (2*N+1), admissible N rho ∧ localValue N k rho A = 1 ∧
      0 ≤ localValue N l rho B ∧
      localValue N l rho B < (((2 : ℝ)*(N : ℝ)+1)^2)⁻¹ := by
  let C : ℝ := ((2 : ℝ)*(N : ℝ)+1)^2
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨rho,hr,hv⟩ := violationAtLevel k l A B hno N hk hl C hC
  exact normalizeViolation N k l A B hk hl C hC rho hr (hnonneg N hl rho hr) hv

/-- Pointwise expansion avoids rewriting the dependent conditional
at function type, whose decidability instance is classical. -/
theorem bondEntry (h : Matrix (d × d) (d × d) ℂ) (n j : ℕ)
    (hj : j+1 < n) (x y : Word d n) :
    bond h n j x y = (by
      classical
      exact if ∀ i : Fin n, i.val ≠ j → i.val ≠ j+1 → x i = y i then
        h (x ⟨j,by omega⟩,x ⟨j+1,hj⟩) (y ⟨j,by omega⟩,y ⟨j+1,hj⟩)
      else 0) := by
  unfold bond
  split
  · by_cases hh : ∀ i : Fin n, i.val ≠ j → i.val ≠ j+1 → x i = y i
    · simp only [if_pos hh]
    · simp only [if_neg hh]
  · rename_i hbad
    exact (hbad hj).elim

theorem consBond (h : Matrix (d × d) (d × d) ℂ) (n j : ℕ)
    (hj : j+1 < n) (a b : d) (x y : Word d n) :
    bond h (n+1) (j+1) (Fin.cons a x) (Fin.cons b y) =
      if a = b then bond h n j x y else 0 := by
  classical
  have hj' : (j+1)+1 < n+1 := by omega
  have hp : (∀ i : Fin (n+1), i.val ≠ j+1 → i.val ≠ j+2 →
      Fin.cons (α := fun _ : Fin (n+1) => d) a x i = Fin.cons (α := fun _ : Fin (n+1) => d) b y i) ↔
      a = b ∧ (∀ i : Fin n, i.val ≠ j → i.val ≠ j+1 → x i = y i) := by
    constructor
    · intro hh
      refine ⟨?_, ?_⟩
      · have hz := hh (0 : Fin (n+1)) (by simp) (by change 0 ≠ j+2; omega)
        simpa only [Fin.cons_zero] using hz
      · intro i hi hi'
        have hh' := hh i.succ (by simp only [Fin.val_succ]; omega)
          (by simp only [Fin.val_succ]; omega)
        simpa only [Fin.cons_succ] using hh'
    · rintro ⟨hab, hxy⟩ i
      refine Fin.cases ?_ (fun t => ?_) i
      · intro _ _
        simpa only [Fin.cons_zero] using hab
      · intro hi hi'
        simp only [Fin.val_succ] at hi hi'
        simpa only [Fin.cons_succ] using hxy t (by omega) (by omega)
  have h₁ : (⟨j+1, by omega⟩ : Fin (n+1)) =
      (⟨j, by omega⟩ : Fin n).succ := by apply Fin.ext; rfl
  have h₂ : (⟨j+2, by omega⟩ : Fin (n+1)) =
      (⟨j+1, hj⟩ : Fin n).succ := by apply Fin.ext; rfl
  rw [bondEntry h (n+1) (j+1) hj', bondEntry h n j hj]
  simp only [h₁, h₂, Fin.cons_succ, hp]
  by_cases hab : a = b <;> simp [hab]

theorem snocBond (h : Matrix (d × d) (d × d) ℂ) (n j : ℕ)
    (hj : j+1 < n) (a b : d) (x y : Word d n) :
    bond h (n+1) j (Fin.snoc x a) (Fin.snoc y b) =
      if a = b then bond h n j x y else 0 := by
  classical
  have hj' : j+1 < n+1 := by omega
  have hp : (∀ i : Fin (n+1), i.val ≠ j → i.val ≠ j+1 →
      Fin.snoc (α := fun _ : Fin (n+1) => d) x a i = Fin.snoc (α := fun _ : Fin (n+1) => d) y b i) ↔
      a = b ∧ (∀ i : Fin n, i.val ≠ j → i.val ≠ j+1 → x i = y i) := by
    constructor
    · intro hh
      refine ⟨?_, ?_⟩
      · have hz := hh (Fin.last n) (by simp only [Fin.val_last]; omega)
          (by simp only [Fin.val_last]; omega)
        simpa only [Fin.snoc_last] using hz
      · intro i hi hi'
        have hh' := hh i.castSucc (by simpa only [Fin.val_castSucc] using hi)
          (by simpa only [Fin.val_castSucc] using hi')
        simpa only [Fin.snoc_castSucc] using hh'
    · rintro ⟨hab, hxy⟩ i
      refine Fin.lastCases ?_ (fun t => ?_) i
      · intro _ _
        simpa only [Fin.snoc_last] using hab
      · intro hi hi'
        simp only [Fin.val_castSucc] at hi hi'
        simpa only [Fin.snoc_castSucc] using hxy t hi hi'
  have h₁ : (⟨j, by omega⟩ : Fin (n+1)) =
      (⟨j, by omega⟩ : Fin n).castSucc := by apply Fin.ext; rfl
  have h₂ : (⟨j+1, hj'⟩ : Fin (n+1)) =
      (⟨j+1, hj⟩ : Fin n).castSucc := by apply Fin.ext; rfl
  rw [bondEntry h (n+1) j hj', bondEntry h n j hj]
  simp only [h₁, h₂, Fin.snoc_castSucc, hp]
  by_cases hab : a = b <;> simp [hab]

theorem traceFirstBond (h : Matrix (d × d) (d × d) ℂ) (n j : ℕ)
    (rho : Op d (n+1)) (hj : j+1 < n) :
    expectation (traceFirst rho) (bond h n j) =
      expectation rho (bond h (n+1) (j+1)) := by
  let e : d × Word d n ≃ Word d (n+1) := Fin.consEquiv (fun _ => d)
  have he (a : d) (x : Word d n) : e (a,x) = Fin.cons a x := rfl
  have hl : liftAlong e (bond h n j) = bond h (n+1) (j+1) := by
    ext u v
    obtain ⟨⟨a,x⟩, rfl⟩ := e.surjective u
    obtain ⟨⟨b,y⟩, rfl⟩ := e.surjective v
    simp only [liftAlong, Matrix.of_apply, Equiv.symm_apply_apply]
    simp only [he]
    exact (consBond h n j hj a b x y).symm
  have hr : reduceAlong e rho = traceFirst rho := by
    ext x y
    simp only [reduceAlong, Matrix.of_apply, he, traceFirst]
  have ht := liftAlongTrace e rho (bond h n j)
  rw [hl, hr] at ht
  simpa only [expectationTrace] using (congrArg Complex.re ht).symm

theorem traceLastBond (h : Matrix (d × d) (d × d) ℂ) (n j : ℕ)
    (rho : Op d (n+1)) (hj : j+1 < n) :
    expectation (traceLast rho) (bond h n j) =
      expectation rho (bond h (n+1) j) := by
  let e : d × Word d n ≃ Word d (n+1) := Fin.snocEquiv (fun _ => d)
  have he (a : d) (x : Word d n) : e (a,x) = Fin.snoc x a := rfl
  have hl : liftAlong e (bond h n j) = bond h (n+1) j := by
    ext u v
    obtain ⟨⟨a,x⟩, rfl⟩ := e.surjective u
    obtain ⟨⟨b,y⟩, rfl⟩ := e.surjective v
    simp only [liftAlong, Matrix.of_apply, Equiv.symm_apply_apply]
    simp only [he]
    exact (snocBond h n j hj a b x y).symm
  have hr : reduceAlong e rho = traceLast rho := by
    ext x y
    simp only [reduceAlong, Matrix.of_apply, he, traceLast]
  have ht := liftAlongTrace e rho (bond h n j)
  rw [hl, hr] at ht
  simpa only [expectationTrace] using (congrArg Complex.re ht).symm

theorem adjacentBondValue (h : Matrix (d × d) (d × d) ℂ) (n j : ℕ)
    (rho : Op d (n+1)) (hti : LocallyTI rho) (hj : j+1 < n) :
    expectation rho (bond h (n+1) (j+1)) =
      expectation rho (bond h (n+1) j) := by
  calc
    _ = expectation (traceFirst rho) (bond h n j) := (traceFirstBond h n j rho hj).symm
    _ = expectation (traceLast rho) (bond h n j) := by
      rw [show traceFirst rho = traceLast rho from hti]
    _ = _ := traceLastBond h n j rho hj

theorem uniformBondValue (h : Matrix (d × d) (d × d) ℂ) (n j : ℕ)
    (rho : Op d (n+1)) (hti : LocallyTI rho) (hj : j+1 < n+1) :
    expectation rho (bond h (n+1) j) = expectation rho (bond h (n+1) 0) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact (adjacentBondValue h n j rho hti (by omega)).trans (ih (by omega))

theorem centerTraceBond (h : Matrix (d × d) (d × d) ℂ) (m j : ℕ)
    (rho : Op d (2*(m+1)+1)) (hj : j+1 < 2*m+1) :
    expectation (centerTrace m rho) (bond h (2*m+1) j) =
      expectation rho (bond h (2*(m+1)+1) (j+1)) := by
  rw [centerTraceTwo]
  calc
    _ = expectation (traceFirst rho) (bond h (2*m+2) j) :=
      traceLastBond h (2*m+1) j (traceFirst rho) hj
    _ = _ := traceFirstBond h (2*m+2) j rho (by omega)

theorem centeredBondZero (h : Matrix (d × d) (d × d) ℂ) (N : ℕ)
    (rho : Op d (2*N+1)) (hti : LocallyTI rho) (hN : 1 ≤ N) :
    localValue N 1 rho (bond h 3 0) = expectation rho (bond h (2*N+1) 0) := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases he : N = 0
    · subst N
      unfold localValue
      rw [centeredRestrictionTop]
    · have hN' : 1 ≤ N := by omega
      unfold localValue
      rw [centeredRestrictionBelow N 1 rho (by omega)]
      change localValue N 1 (centerTrace N rho) (bond h 3 0) = _
      rw [ih (centerTrace N rho) (centerTraceLTI N rho hti) hN',
        centerTraceBond h N 0 rho (by omega)]
      exact adjacentBondValue h (2*(N+1)) 0 rho hti (by omega)

theorem localBondShift (h : Matrix (d × d) (d × d) ℂ) (N : ℕ)
    (rho : Op d (2*N+1)) (hr : admissible N rho)
    (i j : ℕ) (hi : i ≤ N) (hj : j+1 < 2*i+1) :
    localValue N i rho (bond h (2*i+1) j) = localValue N 1 rho (bond h 3 0) := by
  have hi1 : 1 ≤ i := by omega
  let ri := centeredRestriction N rho i
  have hti : LocallyTI ri := centeredRestrictionLTI N i rho hr.2 hi
  calc
    _ = expectation ri (bond h (2*i+1) 0) := uniformBondValue h (2*i) j ri hti hj
    _ = localValue i 1 ri (bond h 3 0) := (centeredBondZero h i ri hti hi1).symm
    _ = _ := by
      unfold localValue
      change expectation (centeredRestriction i (centeredRestriction N rho i) 1) _ = _
      rw [centeredRestrictionCompose N i 1 rho hi1 hi]
end LTI.RelativeSelection

#print axioms LTI.RelativeSelection.traceEndsCommute
#print axioms LTI.RelativeSelection.traceFirstLTI
#print axioms LTI.RelativeSelection.traceLastLTI
#print axioms LTI.RelativeSelection.centerTraceTwo
#print axioms LTI.RelativeSelection.centerTraceLTI
#print axioms LTI.RelativeSelection.centeredRestrictionLTI
#print axioms LTI.RelativeSelection.centeredRestrictionCompose
#print axioms LTI.RelativeSelection.locallyTIScale
#print axioms LTI.RelativeSelection.localValueScale
#print axioms LTI.RelativeSelection.comparisonPropagates
#print axioms LTI.RelativeSelection.violationAtLevel
#print axioms LTI.RelativeSelection.normalizeViolation
#print axioms LTI.RelativeSelection.selectNormalizedBad
#print axioms LTI.RelativeSelection.consBond
#print axioms LTI.RelativeSelection.snocBond
#print axioms LTI.RelativeSelection.traceFirstBond
#print axioms LTI.RelativeSelection.traceLastBond
#print axioms LTI.RelativeSelection.adjacentBondValue
#print axioms LTI.RelativeSelection.uniformBondValue
#print axioms LTI.RelativeSelection.centerTraceBond
#print axioms LTI.RelativeSelection.centeredBondZero
#print axioms LTI.RelativeSelection.localBondShift

#print axioms LTI.RelativeSelection.bondEntry
