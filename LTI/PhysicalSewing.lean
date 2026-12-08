import LTI.MPS
import LTI.Kraus
import LTI.Intertwine
import LTI.BlockProjection

/-! Actual buffered exterior Kraus maps and mass estimates.
The inverse and projection depend only on the input endpoint blocks. -/
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.PhysicalSewing
open LTI.MPS (squaredMass tensorBlock)
variable {D P Q I X Y U V : Type*}
  [Fintype D] [Fintype P] [Fintype Q] [Fintype I]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
set_option maxHeartbeats 1000000
abbrev Pair (D : Type*) := D × D
abbrev End (D : Type*) := Pair D × Pair D
abbrev Out (D : Type*) := End D × Pair D
abbrev Mat (X Y : Type*) := Matrix X Y ℂ

def inputOrder : End D ≃ End D where
  toFun x := ((x.1.1,x.2.1),(x.2.2,x.1.2))
  invFun x := ((x.1.1,x.2.2),(x.1.2,x.2.1))
  left_inv := by rintro ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl
  right_inv := by rintro ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl

def outputOrder : Out D ≃ Out D where
  toFun x := (((x.1.1.1,x.2.1),(x.2.2,x.1.1.2)),x.1.2)
  invFun x := (((x.1.1.1,x.1.2.2),x.2),(x.1.1.2,x.1.2.1))
  left_inv := by rintro ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨e,f⟩⟩; rfl
  right_inv := by rintro ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨e,f⟩⟩; rfl

def reorderColumns (A : Mat X U) (e : V ≃ U) : Mat X V :=
  Matrix.of fun x v => A x (e v)

theorem reorderAction (A : Mat X U) (e : V ≃ U) (v : V → ℂ) :
    Matrix.mulVec (reorderColumns A e) v =
      Matrix.mulVec A (fun u => v (e.symm u)) := by
  funext x
  change (∑ j : V, A x (e j) * v j) = ∑ u : U, A x u * v (e.symm u)
  calc
    _ = ∑ j : V, A x (e j) * v (e.symm (e j)) := by simp
    _ = _ := e.sum_comp (fun u => A x u * v (e.symm u))

theorem reorderMass (A : Mat X U) (e : V ≃ U) (l u : ℝ)
    (h : ∀ v, l*squaredMass v ≤ squaredMass (Matrix.mulVec A v) ∧
      squaredMass (Matrix.mulVec A v) ≤ u*squaredMass v) (v : V → ℂ) :
    l*squaredMass v ≤ squaredMass (Matrix.mulVec (reorderColumns A e) v) ∧
      squaredMass (Matrix.mulVec (reorderColumns A e) v) ≤ u*squaredMass v := by
  rw [reorderAction]
  have hm : squaredMass (fun i : U => v (e.symm i)) = squaredMass v :=
    e.symm.sum_comp (fun j : V => ‖v j‖^2)
  simpa only [hm] using h (fun i : U => v (e.symm i))

def inputBlock (W : Mat P (Pair D)) : Mat (P × P) (End D) :=
  reorderColumns (tensorBlock W W) inputOrder

def outputBlock (W : Mat P (Pair D)) (B : Mat Q (Pair D)) :
    Mat ((P × P) × Q) (Out D) :=
  reorderColumns (tensorBlock (tensorBlock W W) B) outputOrder

theorem inputBlockMass (W : Mat P (Pair D)) (l u : ℝ)
    (hl : 0 ≤ l) (hu : 0 ≤ u)
    (h : ∀ v, l*squaredMass v ≤ squaredMass (Matrix.mulVec W v) ∧
      squaredMass (Matrix.mulVec W v) ≤ u*squaredMass v) (v : End D → ℂ) :
    l^2*squaredMass v ≤ squaredMass (Matrix.mulVec (inputBlock W) v) ∧
      squaredMass (Matrix.mulVec (inputBlock W) v) ≤ u^2*squaredMass v := by
  unfold inputBlock
  apply reorderMass
  intro z
  constructor
  · rw [pow_two]
    exact LTI.MPS.tensorBlockLower W W l l hl (fun x => (h x).1) (fun x => (h x).1) z
  · rw [pow_two]
    exact LTI.MPS.tensorBlockUpper W W u u hu (fun x => (h x).2) (fun x => (h x).2) z

theorem outputBlockMass (W : Mat P (Pair D)) (B : Mat Q (Pair D))
    (l u lr ur : ℝ) (hl : 0 ≤ l) (hu : 0 ≤ u)
    (hW : ∀ v, l*squaredMass v ≤ squaredMass (Matrix.mulVec W v) ∧
      squaredMass (Matrix.mulVec W v) ≤ u*squaredMass v)
    (hB : ∀ v, lr*squaredMass v ≤ squaredMass (Matrix.mulVec B v) ∧
      squaredMass (Matrix.mulVec B v) ≤ ur*squaredMass v) (v : Out D → ℂ) :
    (l^2*lr)*squaredMass v ≤ squaredMass (Matrix.mulVec (outputBlock W B) v) ∧
      squaredMass (Matrix.mulVec (outputBlock W B) v) ≤ (u^2*ur)*squaredMass v := by
  unfold outputBlock
  apply reorderMass
  intro z
  constructor
  · apply LTI.MPS.tensorBlockLower _ _ _ _ (sq_nonneg l) _ (fun x => (hB x).1)
    intro x
    rw [pow_two]
    exact LTI.MPS.tensorBlockLower W W l l hl (fun x => (hW x).1) (fun x => (hW x).1) x
  · apply LTI.MPS.tensorBlockUpper _ _ _ _ (sq_nonneg u) _ (fun x => (hB x).2)
    intro x
    rw [pow_two]
    exact LTI.MPS.tensorBlockUpper W W u u hu (fun x => (hW x).2) (fun x => (hW x).2) x

noncomputable def appendMatrix (b : Q → ℂ) : Mat (X × Q) X := by
  classical
  exact Matrix.of fun y x => if y.1 = x then b y.2 else 0

theorem appendAction (b : Q → ℂ) (v : X → ℂ) (y : X × Q) :
    Matrix.mulVec (appendMatrix b) v y = v y.1 * b y.2 := by
  classical
  change (∑ x : X, (if y.1 = x then b y.2 else 0) * v x) = _
  rw [Finset.sum_eq_single y.1]
  · simp [mul_comm]
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

noncomputable def kraus [DecidableEq P] (Wout : Mat ((P × P) × Q) (Out D))
    (G : Mat (End D) (P × P)) (p : Mat (P × P) (P × P))
    (eta : End D → ℂ) (buf : Q → ℂ) :
    (Pair D ⊕ Unit) → Mat ((P × P) × Q) (P × P)
  | Sum.inl j => Wout * (LTI.MPS.resetMatrix eta j * (G*p : Mat (End D) (P × P)) :
      Mat (Out D) (P × P))
  | Sum.inr _ => (appendMatrix (X := P × P) buf * (1-p) : Mat ((P × P) × Q) (P × P))

theorem fixedExteriorProjection [DecidableEq P] [DecidableEq D]
    (W : Mat P (Pair D)) (l u : ℝ) (hl : 0 < l) (hu : 0 < u) (hlu : l ≤ u)
    (hW : ∀ v, l*squaredMass v ≤ squaredMass (Matrix.mulVec W v) ∧
      squaredMass (Matrix.mulVec W v) ≤ u*squaredMass v) :
    ∃ (G : Mat (End D) (P × P)) (p : Mat (P × P) (P × P)),
      G*inputBlock W=1 ∧ inputBlock W*G=p ∧ p.IsHermitian ∧ p*p=p ∧
      p*inputBlock W=inputBlock W ∧ inputBlock W*G*p=p := by
  have hin := inputBlockMass W l u hl.le hu.le hW
  obtain ⟨G,p,hGW,hWG,hp,hid,hpW,_,hWGp⟩ :=
    LTI.BlockProjection.blockProjection (inputBlock W) (l^2) (by positivity)
      (fun v => (hin v).1)
  exact ⟨G,p,hGW,hWG,hp,hid,hpW,hWGp⟩

theorem exteriorMassForProjection [DecidableEq P] [DecidableEq D]
    (W : Mat P (Pair D)) (B : Mat Q (Pair D))
    (l u lr ur : ℝ) (hl : 0 < l) (hu : 0 < u) (hlu : l ≤ u)
    (hlr : 0 ≤ lr) (hur : 0 ≤ ur)
    (hW : ∀ v, l*squaredMass v ≤ squaredMass (Matrix.mulVec W v) ∧
      squaredMass (Matrix.mulVec W v) ≤ u*squaredMass v)
    (hB : ∀ v, lr*squaredMass v ≤ squaredMass (Matrix.mulVec B v) ∧
      squaredMass (Matrix.mulVec B v) ≤ ur*squaredMass v)
    (eta : End D → ℂ) (heta : squaredMass eta=1)
    (beta : Pair D → ℂ) (hbeta : squaredMass beta=1)
    (G : Mat (End D) (P × P)) (p : Mat (P × P) (P × P))
    (hp : p.IsHermitian) (hid : p*p=p)
    (hWGp : inputBlock W*G*p=p) :
      ∀ v : P × P → ℂ,
        (l^2*lr/u^2)*squaredMass v ≤
          ∑ j : Pair D ⊕ Unit, squaredMass (Matrix.mulVec
            (kraus (outputBlock W B) G p eta (Matrix.mulVec B beta) j) v) ∧
        (∑ j : Pair D ⊕ Unit, squaredMass (Matrix.mulVec
            (kraus (outputBlock W B) G p eta (Matrix.mulVec B beta) j) v)) ≤
          (u^2*ur/l^2)*squaredMass v := by
  classical
  have hin := inputBlockMass W l u hl.le hu.le hW
  have hout := outputBlockMass W B l u lr ur hl.le hu.le hW hB
  have hl2 : 0 < l^2 := by positivity
  have hu2 : 0 < u^2 := by positivity
  have hsq : l^2 ≤ u^2 := by
    simpa only [pow_two] using mul_self_le_mul_self hl.le hlu
  have hbuf : l^2*lr/u^2 ≤ squaredMass (Matrix.mulVec B beta) ∧
      squaredMass (Matrix.mulVec B beta) ≤ u^2*ur/l^2 := by
    have hb := hB beta
    simp only [hbeta, mul_one] at hb
    constructor
    · apply le_trans _ hb.1
      apply (div_le_iff₀ hu2).mpr
      simpa only [mul_comm lr (u^2)] using mul_le_mul_of_nonneg_right hsq hlr
    · apply le_trans hb.2
      apply (le_div_iff₀ hl2).mpr
      simpa only [mul_comm ur (l^2)] using mul_le_mul_of_nonneg_right hsq hur
  intro v
  have h := LTI.MPS.physicalKrausMassBounds (inputBlock W) (outputBlock W B)
    G p hp hid hWGp eta heta (Equiv.refl ((P × P) × Q)) (Matrix.mulVec B beta)
    (l^2) (u^2) (l^2*lr) (u^2*ur) hl2 hu2 (mul_nonneg (sq_nonneg _) hlr)
    (mul_nonneg (sq_nonneg _) hur) hin hout hbuf v
  have happ : Matrix.mulVec (appendMatrix (X := P × P) (Matrix.mulVec B beta) * (1-p) :
      Mat ((P × P) × Q) (P × P)) v =
      LTI.MPS.appendVector (Equiv.refl ((P × P) × Q)) (Matrix.mulVec B beta)
        (Matrix.mulVec (1-p) v) := by
    calc
      _ = Matrix.mulVec (appendMatrix (X := P × P) (Matrix.mulVec B beta))
          (Matrix.mulVec (1-p) v) :=
        (Matrix.mulVec_mulVec v (appendMatrix (X := P × P) (Matrix.mulVec B beta)) (1-p)).symm
      _ = _ := by
        funext y
        exact appendAction _ _ y
  have hsum : (∑ j : Pair D ⊕ Unit, squaredMass (Matrix.mulVec
      (kraus (outputBlock W B) G p eta (Matrix.mulVec B beta) j) v)) =
      (∑ j : Pair D, squaredMass (LTI.MPS.physicalKrausVector
        (outputBlock W B) G p eta j v)) +
      squaredMass (LTI.MPS.appendVector (Equiv.refl ((P × P) × Q)) (Matrix.mulVec B beta)
        (Matrix.mulVec (1-p) v)) := by
    rw [Fintype.sum_sum_type]
    simp only [kraus, Fintype.sum_unique, happ, ← LTI.MPS.physicalKrausMatrix]
  rw [hsum]
  exact h

theorem actualExteriorMass [DecidableEq P] [DecidableEq D]
    (W : Mat P (Pair D)) (B : Mat Q (Pair D))
    (l u lr ur : ℝ) (hl : 0 < l) (hu : 0 < u) (hlu : l ≤ u)
    (hlr : 0 ≤ lr) (hur : 0 ≤ ur)
    (hW : ∀ v, l*squaredMass v ≤ squaredMass (Matrix.mulVec W v) ∧
      squaredMass (Matrix.mulVec W v) ≤ u*squaredMass v)
    (hB : ∀ v, lr*squaredMass v ≤ squaredMass (Matrix.mulVec B v) ∧
      squaredMass (Matrix.mulVec B v) ≤ ur*squaredMass v)
    (eta : End D → ℂ) (heta : squaredMass eta=1)
    (beta : Pair D → ℂ) (hbeta : squaredMass beta=1) :
    ∃ (G : Mat (End D) (P × P)) (p : Mat (P × P) (P × P)),
      G*inputBlock W=1 ∧ inputBlock W*G=p ∧ p.IsHermitian ∧ p*p=p ∧
      p*inputBlock W=inputBlock W ∧
      ∀ v : P × P → ℂ,
        (l^2*lr/u^2)*squaredMass v ≤
          ∑ j : Pair D ⊕ Unit, squaredMass (Matrix.mulVec
            (kraus (outputBlock W B) G p eta (Matrix.mulVec B beta) j) v) ∧
        (∑ j : Pair D ⊕ Unit, squaredMass (Matrix.mulVec
            (kraus (outputBlock W B) G p eta (Matrix.mulVec B beta) j) v)) ≤
          (u^2*ur/l^2)*squaredMass v := by
  obtain ⟨G,p,hGW,hWG,hp,hid,hpW,hWGp⟩ := fixedExteriorProjection W l u hl hu hlu hW
  exact ⟨G,p,hGW,hWG,hp,hid,hpW,
    exteriorMassForProjection W B l u lr ur hl hu hlu hlr hur hW hB eta heta beta hbeta G p hp hid hWGp⟩

theorem exteriorAction [DecidableEq I] (K : Mat Y X) (v : X × I → ℂ) (y : Y × I) :
    Matrix.mulVec (LTI.Intertwine.exterior K) v y =
      Matrix.mulVec K (fun x => v (x,y.2)) y.1 := by
  classical
  change (∑ z : X × I, (if y.2 = z.2 then K y.1 z.1 else 0) * v z) =
    ∑ x : X, K y.1 x * v (x,y.2)
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single y.2]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem exteriorMass [DecidableEq I] {J : Type*} [Fintype J]
    (K : J → Mat Y X) (a b : ℝ)
    (hK : ∀ v, a*squaredMass v ≤ ∑ j : J, squaredMass (Matrix.mulVec (K j) v) ∧
      (∑ j : J, squaredMass (Matrix.mulVec (K j) v)) ≤ b*squaredMass v)
    (v : X × I → ℂ) :
    a*squaredMass v ≤ ∑ j : J, squaredMass (Matrix.mulVec (LTI.Intertwine.exterior (K j)) v) ∧
      (∑ j : J, squaredMass (Matrix.mulVec (LTI.Intertwine.exterior (K j)) v)) ≤ b*squaredMass v := by
  have hinput : squaredMass v = ∑ i : I, squaredMass (fun x : X => v (x,i)) := by
    simp only [squaredMass, Fintype.sum_prod_type]
    exact Finset.sum_comm
  have hout : (∑ j : J, squaredMass (Matrix.mulVec (LTI.Intertwine.exterior (K j)) v)) =
      ∑ i : I, ∑ j : J, squaredMass (Matrix.mulVec (K j) (fun x => v (x,i))) := by
    calc
      _ = ∑ j : J, ∑ i : I, squaredMass (Matrix.mulVec (K j) (fun x => v (x,i))) := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [squaredMass, Fintype.sum_prod_type, exteriorAction]
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hinput, hout, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum (fun i _ => (hK (fun x => v (x,i))).1),
    Finset.sum_le_sum (fun i _ => (hK (fun x => v (x,i))).2)⟩

theorem exteriorChannel [DecidableEq X] [DecidableEq Y] [DecidableEq I]
    {J : Type*} [Fintype J] (K : J → Mat Y X) (a b : ℝ)
    (hK : ∀ v, a*squaredMass v ≤ ∑ j : J, squaredMass (Matrix.mulVec (K j) v) ∧
      (∑ j : J, squaredMass (Matrix.mulVec (K j) v)) ≤ b*squaredMass v) :
    let L : J → Mat (Y × I) (X × I) := fun j => LTI.Intertwine.exterior (K j)
    ((a : ℂ) • (1 : Mat (X × I) (X × I)) ≤ LTI.Kraus.pullback L 1 ∧
      LTI.Kraus.pullback L 1 ≤ (b : ℂ) • (1 : Mat (X × I) (X × I))) ∧
      (∀ (H : Mat I I) j, (LTI.Intertwine.interior Y H * L j : Mat (Y × I) (X × I)) =
        L j * LTI.Intertwine.interior X H) := by
  dsimp only
  constructor
  · rw [LTI.Kraus.pullbackOne]
    exact LTI.Intertwine.massOrder (fun j => LTI.Intertwine.exterior (K j)) a b
      (exteriorMass K a b hK)
  · intro H j
    exact LTI.Intertwine.interiorIntertwine (K j) H
end LTI.PhysicalSewing

#print axioms LTI.PhysicalSewing.reorderAction
#print axioms LTI.PhysicalSewing.reorderMass
#print axioms LTI.PhysicalSewing.inputBlockMass
#print axioms LTI.PhysicalSewing.outputBlockMass
#print axioms LTI.PhysicalSewing.appendAction
#print axioms LTI.PhysicalSewing.fixedExteriorProjection
#print axioms LTI.PhysicalSewing.exteriorMassForProjection
#print axioms LTI.PhysicalSewing.actualExteriorMass
#print axioms LTI.PhysicalSewing.exteriorAction
#print axioms LTI.PhysicalSewing.exteriorMass
#print axioms LTI.PhysicalSewing.exteriorChannel
