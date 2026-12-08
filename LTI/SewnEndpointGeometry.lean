import LTI.SewnWordGeometry
import LTI.IntervalGeometry
import LTI.SewingParentSupport
import LTI.SewingCollar

/-! The physical endpoint defect is bounded by the two contiguous
endpoint window defects, under an exact configuration-space chart. -/
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.SewnEndpointGeometry
open LTI.Chain (Op Word expectation LocallyTI)
open LTI.SewnWordGeometry (joinWord)
open LTI.IntervalGeometry (intervalLift intervalSites)
open LTI.MPS (tensorBlock)
open LTI.Kraus (energy)
variable {d : Type*} [Fintype d] [DecidableEq d]
set_option maxHeartbeats 3000000

def tripleWord (l v r : ℕ) : (Word d l × Word d v) × Word d r ≃ Word d ((l+v)+r) :=
  (Equiv.prodCongr (joinWord l v) (Equiv.refl (Word d r))).trans (joinWord (l+v) r)

theorem prefixCoord (l r : ℕ) (x : Word d l × Word d r) (i : Fin l) :
    joinWord l r x (intervalSites (l+r) l 0 (by omega) i)=x.1 i := by
  have he : intervalSites (l+r) l 0 (by omega) i=Fin.castAdd r i := by
    apply Fin.ext
    simp [intervalSites]
  rw [he]
  exact Fin.append_left x.1 x.2 i

theorem suffixCoord (l r : ℕ) (x : Word d l × Word d r) (i : Fin r) :
    joinWord l r x (intervalSites (l+r) r l (by omega) i)=x.2 i := by
  have he : intervalSites (l+r) r l (by omega) i=Fin.natAdd l i := by
    apply Fin.ext
    rfl
  rw [he]
  exact Fin.append_right x.1 x.2 i

theorem prefixOutside (l r : ℕ) (x y : Word d l × Word d r) :
    (∀ i : Fin (l+r), i ∉ Set.range (intervalSites (l+r) l 0 (by omega)) →
      joinWord l r x i=joinWord l r y i) ↔ x.2=y.2 := by
  constructor
  · intro h
    funext i
    have hn : Fin.natAdd l i ∉ Set.range (intervalSites (l+r) l 0 (by omega)) := by
      rintro ⟨j,hj⟩
      have he := congrArg (fun k : Fin (l+r) => k.val) hj
      change 0+j.val=l+i.val at he
      have := j.isLt
      omega
    simpa only [joinWord,Equiv.coe_fn_mk,Fin.append_right] using h (Fin.natAdd l i) hn
  · intro h i
    refine Fin.addCases (fun j hj => ?_) (fun j _ => ?_) i
    · exact (hj ⟨j,by apply Fin.ext; simp [intervalSites]⟩).elim
    · change Fin.append x.1 x.2 (Fin.natAdd l j)=Fin.append y.1 y.2 (Fin.natAdd l j)
      rw [Fin.append_right,Fin.append_right,h]

theorem suffixOutside (l r : ℕ) (x y : Word d l × Word d r) :
    (∀ i : Fin (l+r), i ∉ Set.range (intervalSites (l+r) r l (by omega)) →
      joinWord l r x i=joinWord l r y i) ↔ x.1=y.1 := by
  constructor
  · intro h
    funext i
    have hn : Fin.castAdd r i ∉ Set.range (intervalSites (l+r) r l (by omega)) := by
      rintro ⟨j,hj⟩
      have he := congrArg (fun k : Fin (l+r) => k.val) hj
      change l+j.val=i.val at he
      have := i.isLt
      omega
    simpa only [joinWord,Equiv.coe_fn_mk,Fin.append_left] using h (Fin.castAdd r i) hn
  · intro h i
    refine Fin.addCases (fun j _ => ?_) (fun j hj => ?_) i
    · change Fin.append x.1 x.2 (Fin.castAdd r j)=Fin.append y.1 y.2 (Fin.castAdd r j)
      rw [Fin.append_left,Fin.append_left,h]
    · exact (hj ⟨j,by apply Fin.ext; rfl⟩).elim

theorem prefixTensor (l r : ℕ) (H : Op d l) :
    (intervalLift (l+r) l 0 (by omega) H).submatrix (joinWord l r) (joinWord l r) =
      tensorBlock H (1 : Op d r) := by
  classical
  ext x y
  unfold intervalLift
  rw [Matrix.submatrix_apply,LTI.PhysicalPeriodicBond.localEntry]
  have hx : (fun a => joinWord l r x (intervalSites (l+r) l 0 (by omega) a))=x.1 := by
    funext i; exact prefixCoord l r x i
  have hy : (fun a => joinWord l r y (intervalSites (l+r) l 0 (by omega) a))=y.1 := by
    funext i; exact prefixCoord l r y i
  rw [hx,hy]
  have he := prefixOutside l r x y
  by_cases h : x.2=y.2
  · rw [if_pos (he.mpr h)]
    simp only [tensorBlock,Matrix.of_apply,Matrix.one_apply,if_pos h,mul_one]
  · rw [if_neg (fun hh => h (he.mp hh))]
    simp only [tensorBlock,Matrix.of_apply,Matrix.one_apply,if_neg h,mul_zero]

theorem suffixTensor (l r : ℕ) (H : Op d r) :
    (intervalLift (l+r) r l (by omega) H).submatrix (joinWord l r) (joinWord l r) =
      tensorBlock (1 : Op d l) H := by
  classical
  ext x y
  unfold intervalLift
  rw [Matrix.submatrix_apply,LTI.PhysicalPeriodicBond.localEntry]
  have hx : (fun a => joinWord l r x (intervalSites (l+r) r l (by omega) a))=x.2 := by
    funext i; exact suffixCoord l r x i
  have hy : (fun a => joinWord l r y (intervalSites (l+r) r l (by omega) a))=y.2 := by
    funext i; exact suffixCoord l r y i
  rw [hx,hy]
  have he := suffixOutside l r x y
  by_cases h : x.1=y.1
  · rw [if_pos (he.mpr h)]
    simp only [tensorBlock,Matrix.of_apply,Matrix.one_apply,if_pos h,one_mul]
  · rw [if_neg (fun hh => h (he.mp hh))]
    simp only [tensorBlock,Matrix.of_apply,Matrix.one_apply,if_neg h,zero_mul]

theorem prefixNestedSites (l v r : ℕ) :
    (intervalSites (l+v) l 0 (by omega)).trans
      (intervalSites ((l+v)+r) (l+v) 0 (by omega)) =
        intervalSites ((l+v)+r) l 0 (by omega) := by
  ext i
  change 0+(0+i.val)=0+i.val
  omega

theorem middleNestedSites (l v r : ℕ) :
    (intervalSites (l+v) v l (by omega)).trans
      (intervalSites ((l+v)+r) (l+v) 0 (by omega)) =
        intervalSites ((l+v)+r) v l (by omega) := by
  ext i
  change 0+(l+i.val)=l+i.val
  omega

theorem tripleLeft (l v r : ℕ) (H : Op d l) :
    (intervalLift ((l+v)+r) l 0 (by omega) H).submatrix (tripleWord l v r) (tripleWord l v r) =
      tensorBlock (tensorBlock H (1 : Op d v)) (1 : Op d r) := by
  have he : intervalLift ((l+v)+r) l 0 (by omega) H =
      intervalLift ((l+v)+r) (l+v) 0 (by omega) (intervalLift (l+v) l 0 (by omega) H) := by
    unfold intervalLift
    rw [LTI.PeriodicSDPBridge.embedCompose,prefixNestedSites]
  rw [he]
  ext x y
  have h₁ := congrArg (fun M : Matrix (Word d (l+v) × Word d r) (Word d (l+v) × Word d r) ℂ =>
      M (joinWord l v x.1,x.2) (joinWord l v y.1,y.2))
    (prefixTensor (l+v) r (intervalLift (l+v) l 0 (by omega) H))
  have h₂ := congrArg (fun M : Matrix (Word d l × Word d v) (Word d l × Word d v) ℂ => M x.1 y.1)
    (prefixTensor l v H)
  change _ = (intervalLift (l+v) l 0 (by omega) H) (joinWord l v x.1) (joinWord l v y.1) *
    (1 : Op d r) x.2 y.2 at h₁
  change (intervalLift (l+v) l 0 (by omega) H) (joinWord l v x.1) (joinWord l v y.1) = _ at h₂
  change _ = (tensorBlock H (1 : Op d v)) x.1 y.1 * (1 : Op d r) x.2 y.2
  rw [← h₂]
  exact h₁

theorem tripleMiddle (l v r : ℕ) (H : Op d v) :
    (intervalLift ((l+v)+r) v l (by omega) H).submatrix (tripleWord l v r) (tripleWord l v r) =
      tensorBlock (tensorBlock (1 : Op d l) H) (1 : Op d r) := by
  have he : intervalLift ((l+v)+r) v l (by omega) H =
      intervalLift ((l+v)+r) (l+v) 0 (by omega) (intervalLift (l+v) v l (by omega) H) := by
    unfold intervalLift
    rw [LTI.PeriodicSDPBridge.embedCompose,middleNestedSites]
  rw [he]
  ext x y
  have h₁ := congrArg (fun M : Matrix (Word d (l+v) × Word d r) (Word d (l+v) × Word d r) ℂ =>
      M (joinWord l v x.1,x.2) (joinWord l v y.1,y.2))
    (prefixTensor (l+v) r (intervalLift (l+v) v l (by omega) H))
  have h₂ := congrArg (fun M : Matrix (Word d l × Word d v) (Word d l × Word d v) ℂ => M x.1 y.1)
    (suffixTensor l v H)
  change _ = (intervalLift (l+v) v l (by omega) H) (joinWord l v x.1) (joinWord l v y.1) *
    (1 : Op d r) x.2 y.2 at h₁
  change (intervalLift (l+v) v l (by omega) H) (joinWord l v x.1) (joinWord l v y.1) = _ at h₂
  change _ = (tensorBlock (1 : Op d l) H) x.1 y.1 * (1 : Op d r) x.2 y.2
  rw [← h₂]
  exact h₁

theorem tripleRight (l v r : ℕ) (H : Op d r) :
    (intervalLift ((l+v)+r) r (l+v) (by omega) H).submatrix (tripleWord l v r) (tripleWord l v r) =
      tensorBlock (tensorBlock (1 : Op d l) (1 : Op d v)) H := by
  classical
  rw [LTI.SewingGauge.tensorBlockOne]
  ext x y
  have hh := congrArg (fun M : Matrix (Word d (l+v) × Word d r) (Word d (l+v) × Word d r) ℂ =>
    M (joinWord l v x.1,x.2) (joinWord l v y.1,y.2)) (suffixTensor (l+v) r H)
  change _ = (1 : Op d (l+v)) (joinWord l v x.1) (joinWord l v y.1)*H x.2 y.2 at hh
  change _ = (1 : Matrix (Word d l × Word d v) (Word d l × Word d v) ℂ) x.1 y.1*H x.2 y.2
  have he : (1 : Op d (l+v)) (joinWord l v x.1) (joinWord l v y.1) =
      (1 : Matrix (Word d l × Word d v) (Word d l × Word d v) ℂ) x.1 y.1 := by
    simp only [Matrix.one_apply,(joinWord l v).injective.eq_iff]
  rw [← he]
  exact hh

section Endpoint
open LTI.SewnBoundary (Input)
open LTI.SewingParentSupport (goodProjection)

def endOrder (m u v : ℕ) : Input (Word d m) (Word d u) (Word d v) ≃
    (Word d (m+u) × Word d v) × Word d (u+m) where
  toFun x := ((joinWord m u (x.1.1,x.2.1),x.2.2.1),joinWord u m (x.2.2.2,x.1.2))
  invFun x := ((((joinWord m u).symm x.1.1).1, ((joinWord u m).symm x.2).2),
    (((joinWord m u).symm x.1.1).2,(x.1.2,((joinWord u m).symm x.2).1)))
  left_inv := by
    rintro ⟨⟨a,b⟩,⟨c,⟨x,e⟩⟩⟩
    simp only [Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨⟨a,x⟩,b⟩
    simp only [Prod.mk.eta,Equiv.apply_symm_apply]

def endWord (m u v : ℕ) : Input (Word d m) (Word d u) (Word d v) ≃
    Word d (((m+u)+v)+(u+m)) :=
  (endOrder m u v).trans (tripleWord (m+u) v (u+m))

theorem endLeft (m u v : ℕ) (H : Op d (m+u)) :
    (intervalLift (((m+u)+v)+(u+m)) (m+u) 0 (by omega) H).submatrix
      (endWord m u v) (endWord m u v) =
    goodProjection (I := Word d v) (H.submatrix (joinWord m u) (joinWord m u))
      (1 : Matrix (Word d u × Word d m) (Word d u × Word d m) ℂ) := by
  classical
  ext x y
  have hh := congrArg (fun M : Matrix ((Word d (m+u) × Word d v) × Word d (u+m))
      ((Word d (m+u) × Word d v) × Word d (u+m)) ℂ => M (endOrder m u v x) (endOrder m u v y))
    (tripleLeft (m+u) v (u+m) H)
  change (intervalLift (((m+u)+v)+(u+m)) (m+u) 0 (by omega) H)
      (endWord m u v x) (endWord m u v y) = _ at hh
  change (intervalLift (((m+u)+v)+(u+m)) (m+u) 0 (by omega) H)
      (endWord m u v x) (endWord m u v y) = _
  rw [hh]
  simp only [tensorBlock,Matrix.of_apply,goodProjection,Matrix.submatrix_apply,
    endOrder,Equiv.coe_fn_mk,LTI.WindowSupport.inputWindowOrder,Matrix.one_apply,
    (joinWord u m).injective.eq_iff]
  <;> ring

theorem endRight (m u v : ℕ) (H : Op d (u+m)) :
    (intervalLift (((m+u)+v)+(u+m)) (u+m) ((m+u)+v) (by omega) H).submatrix
      (endWord m u v) (endWord m u v) =
    goodProjection (I := Word d v)
      (1 : Matrix (Word d m × Word d u) (Word d m × Word d u) ℂ)
      (H.submatrix (joinWord u m) (joinWord u m)) := by
  classical
  ext x y
  have hh := congrArg (fun M : Matrix ((Word d (m+u) × Word d v) × Word d (u+m))
      ((Word d (m+u) × Word d v) × Word d (u+m)) ℂ => M (endOrder m u v x) (endOrder m u v y))
    (tripleRight (m+u) v (u+m) H)
  change (intervalLift (((m+u)+v)+(u+m)) (u+m) ((m+u)+v) (by omega) H)
      (endWord m u v x) (endWord m u v y) = _ at hh
  change (intervalLift (((m+u)+v)+(u+m)) (u+m) ((m+u)+v) (by omega) H)
      (endWord m u v x) (endWord m u v y) = _
  rw [hh]
  simp only [tensorBlock,Matrix.of_apply,goodProjection,Matrix.submatrix_apply,
    endOrder,Equiv.coe_fn_mk,LTI.WindowSupport.inputWindowOrder,Matrix.one_apply,
    (joinWord m u).injective.eq_iff]
  <;> ring

theorem physicalEndDefect (m u v : ℕ)
    (rho : Op d (((m+u)+v)+(u+m))) (hrho : rho.PosSemidef)
    (PL : Op d (m+u)) (PR : Op d (u+m))
    (hPL : PL.IsHermitian) (hPLL : PL*PL=PL) (hPR : PR.IsHermitian) (hPRR : PR*PR=PR) :
    energy (rho.submatrix (endWord m u v) (endWord m u v))
      (1-goodProjection (I := Word d v) (PL.submatrix (joinWord m u) (joinWord m u))
        (PR.submatrix (joinWord u m) (joinWord u m))) ≤
    expectation rho (intervalLift (((m+u)+v)+(u+m)) (m+u) 0 (by omega) (1-PL)) +
    expectation rho (intervalLift (((m+u)+v)+(u+m)) (u+m) ((m+u)+v) (by omega) (1-PR)) := by
  classical
  let e := endWord (d := d) m u v
  let P := PL.submatrix (joinWord m u) (joinWord m u)
  let Q := PR.submatrix (joinWord u m) (joinWord u m)
  have hP : P.IsHermitian := hPL.submatrix _
  have hQ : Q.IsHermitian := hPR.submatrix _
  have hPP : P*P=P := by
    dsimp [P]
    rw [Matrix.submatrix_mul_equiv,hPLL]
  have hQQ : Q*Q=Q := by
    dsimp [Q]
    rw [Matrix.submatrix_mul_equiv,hPRR]
  have hgap := LTI.SewingParentSupport.goodProjectionParentGap (I := Word d v)
    P (1-P) Q (1-Q) 1 zero_le_one hP hPP hQ hQQ (by simp) (by simp)
  have h := LTI.Kraus.energyMono (rho.submatrix e e) _ _ (hrho.submatrix e) hgap
  simp only [Complex.ofReal_one,one_smul,LTI.SewingEnergyAssembly.energyAdd] at h
  have hL : (1-PL).submatrix (joinWord m u) (joinWord m u) = 1-P := by
    ext x y
    simp only [Matrix.submatrix_apply,Matrix.sub_apply,Matrix.one_apply,
      (joinWord m u).injective.eq_iff,P]
  have hR : (1-PR).submatrix (joinWord u m) (joinWord u m) = 1-Q := by
    ext x y
    simp only [Matrix.submatrix_apply,Matrix.sub_apply,Matrix.one_apply,
      (joinWord u m).injective.eq_iff,Q]
  have heL := endLeft m u v (1-PL)
  have heR := endRight m u v (1-PR)
  rw [hL] at heL
  rw [hR] at heR
  change energy (rho.submatrix (endWord m u v) (endWord m u v)) _ ≤ _ at h
  rw [← heL,← heR,LTI.SewingCollar.reindexEnergy,LTI.SewingCollar.reindexEnergy] at h
  exact h
end Endpoint
end LTI.SewnEndpointGeometry

#print axioms LTI.SewnEndpointGeometry.prefixCoord
#print axioms LTI.SewnEndpointGeometry.suffixCoord
#print axioms LTI.SewnEndpointGeometry.prefixOutside
#print axioms LTI.SewnEndpointGeometry.suffixOutside
#print axioms LTI.SewnEndpointGeometry.prefixTensor
#print axioms LTI.SewnEndpointGeometry.suffixTensor
#print axioms LTI.SewnEndpointGeometry.prefixNestedSites
#print axioms LTI.SewnEndpointGeometry.middleNestedSites
#print axioms LTI.SewnEndpointGeometry.tripleLeft
#print axioms LTI.SewnEndpointGeometry.tripleMiddle
#print axioms LTI.SewnEndpointGeometry.tripleRight
#print axioms LTI.SewnEndpointGeometry.endLeft
#print axioms LTI.SewnEndpointGeometry.endRight
#print axioms LTI.SewnEndpointGeometry.physicalEndDefect
