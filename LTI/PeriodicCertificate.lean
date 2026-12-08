import LTI.Kraus
import LTI.Intertwine
import LTI.BlockProjection

/-! Exact cyclic counting for the unrestricted certificate. Physical
bond embedding instantiates the local positivity and omitted-product hypotheses. -/
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.PeriodicCertificate
variable {I G : Type*} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G] [AddCommGroup G]
abbrev Mat (I : Type*) := Matrix I I ℂ
set_option maxHeartbeats 1000000

def translation (i : G) : G ≃ G where
  toFun j := i+j
  invFun j := j-i
  left_inv := by
    intro j
    change (i+j)-i=j
    simp [sub_eq_add_neg,add_comm,add_left_comm,add_assoc]
  right_inv := by
    intro j
    change i+(j-i)=j
    simp [sub_eq_add_neg,add_comm,add_left_comm,add_assoc]

noncomputable def total (H : G → Mat I) : Mat I := ∑ i : G, H i
noncomputable def correlation (H : G → Mat I) (s : G) : Mat I := ∑ i : G, H i * H (i+s)
noncomputable def reverseCorrelation (H : G → Mat I) (s : G) : Mat I := ∑ i : G, H (i+s) * H i

theorem squareCorrelation (H : G → Mat I) : total H * total H = ∑ s : G, correlation H s := by
  unfold total correlation
  rw [Matrix.sum_mul]
  simp only [Matrix.mul_sum]
  calc
    _ = ∑ i : G, ∑ s : G, H i * H (i+s) := by
      apply Finset.sum_congr rfl
      intro i _
      exact ((translation i).sum_comp (fun j : G => H i * H j)).symm
    _ = _ := Finset.sum_comm

theorem reverseIsNegative (H : G → Mat I) (s : G) : reverseCorrelation H s = correlation H (-s) := by
  unfold reverseCorrelation correlation
  calc
    _ = ∑ i : G, H (i+s) * H ((i+s)+(-s)) := by simp
    _ = _ := by
      simpa only [translation, Equiv.coe_fn_mk, add_comm s] using
        (translation s).sum_comp (fun j : G => H j * H (j+(-s)))

theorem cyclicDifferenceZero (Y : G → Mat I) (t : G) : (∑ i : G, (Y (i+t)-Y i))=0 := by
  rw [Finset.sum_sub_distrib]
  have h := (translation t).sum_comp Y
  change (∑ i : G, Y (t+i)) = ∑ i : G, Y i at h
  rw [show (∑ i : G, Y (i+t)) = ∑ i : G, Y i from by simpa only [add_comm t] using h, sub_self]

theorem splitOffsets (H : G → Mat I) (S : Finset G)
    (hzero : (0 : G) ∉ S) (hdisj : Disjoint S (S.image fun s => -s)) :
    let T := (insert 0 (S ∪ S.image fun s => -s))
    total H * total H = correlation H 0 +
      (∑ s ∈ S, (correlation H s + reverseCorrelation H s)) +
      ∑ s ∈ Finset.univ \ T, correlation H s := by
  classical
  dsimp only
  rw [squareCorrelation]
  have hneg : (0 : G) ∉ S.image (fun s => -s) := by
    intro h
    obtain ⟨s,hs,he⟩ := Finset.mem_image.mp h
    have hz : s=0 := neg_eq_zero.mp he
    exact hzero (hz ▸ hs)
  let T := insert 0 (S ∪ S.image (fun s => -s))
  have hu : T ∪ (Finset.univ \ T) = Finset.univ := by
    ext s; simp
  have hd : Disjoint T (Finset.univ \ T) := Finset.disjoint_left.mpr (fun s hs ht => (Finset.mem_sdiff.mp ht).2 hs)
  have hsplit : (∑ s : G, correlation H s) =
      (∑ s ∈ T, correlation H s) + ∑ s ∈ Finset.univ \ T, correlation H s := by
    conv_lhs => rw [← hu]
    rw [Finset.sum_union hd]
  rw [hsplit]
  have hs : (∑ s ∈ S.image (fun s => -s), correlation H s) = ∑ s ∈ S, correlation H (-s) := by
    rw [Finset.sum_image]
    <;> aesop
  have hnot : (0 : G) ∉ S ∪ S.image (fun s => -s) := by simp [hzero,hneg]
  change (∑ s ∈ insert 0 (S ∪ S.image (fun s => -s)), correlation H s) + _ = _
  rw [Finset.sum_insert hnot, Finset.sum_union hdisj, hs, Finset.sum_add_distrib]
  simp only [reverseIsNegative]
  abel

noncomputable def localSquare (H : G → Mat I) (S : Finset G) (i : G) : Mat I :=
  H i*H i + ∑ s ∈ S, (H i*H (i+s)+H (i+s)*H i)

theorem sumLocalSquare (H : G → Mat I) (S : Finset G) :
    (∑ i : G, localSquare H S i)=correlation H 0+∑ s ∈ S, (correlation H s+reverseCorrelation H s) := by
  unfold localSquare correlation reverseCorrelation
  simp only [add_zero, Finset.sum_add_distrib]
  have h₁ : (∑ i : G, ∑ s ∈ S, H i * H (i+s)) =
      ∑ s ∈ S, ∑ i : G, H i * H (i+s) := Finset.sum_comm
  have h₂ : (∑ i : G, ∑ s ∈ S, H (i+s) * H i) =
      ∑ s ∈ S, ∑ i : G, H (i+s) * H i := Finset.sum_comm
  rw [h₁,h₂]

theorem squareCertificate (H Y : G → Mat I) (S : Finset G) (γ : ℝ) (t : G)
    (hzero : (0 : G) ∉ S) (hdisj : Disjoint S (S.image fun s => -s))
    (hlocal : ∀ i, (localSquare H S i - (γ : ℂ) • H i + Y (i+t)-Y i).PosSemidef)
    (homit : ∀ s ∈ Finset.univ \ (insert 0 (S ∪ S.image fun s => -s)), (correlation H s).PosSemidef) :
    (total H*total H-(γ : ℂ) • total H).PosSemidef := by
  have hp := Matrix.posSemidef_sum (Finset.univ : Finset G) (fun i _ => hlocal i)
  have hsum : (∑ i : G, (localSquare H S i - (γ : ℂ) • H i + Y (i+t)-Y i)) =
      (∑ i : G, localSquare H S i) - (γ : ℂ) • total H := by
    calc
      _ = ∑ i : G, ((localSquare H S i - (γ : ℂ) • H i) + (Y (i+t)-Y i)) := by
        apply Finset.sum_congr rfl; intro i _; abel
      _ = _ := by rw [Finset.sum_add_distrib,cyclicDifferenceZero,add_zero,Finset.sum_sub_distrib,← Finset.smul_sum]; rfl
  rw [hsum,sumLocalSquare] at hp
  have hr := Matrix.posSemidef_sum (Finset.univ \ (insert 0 (S ∪ S.image fun s => -s))) homit
  have he := splitOffsets H S hzero hdisj
  dsimp only at he
  rw [he]
  have h := hp.add hr
  convert h using 1 <;> abel

theorem certificateEigenvalue (H : Mat I) (γ lam : ℝ) (hlam : 0 < lam)
    (v : I → ℂ) (hv : v ≠ 0) (he : H.mulVec v=(lam : ℂ) • v)
    (hcert : (H*H-(γ : ℂ) • H).PosSemidef) : γ ≤ lam := by
  have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hcert).2 v
  have hmass : 0 < (∑ i : I, ‖v i‖^2) := LTI.BlockProjection.positiveMass v hv
  have hs : (H*H).mulVec v = ((lam : ℂ)*(lam : ℂ)) • v := by
    rw [← Matrix.mulVec_mulVec,he,Matrix.mulVec_smul,he,smul_smul]
  have ht : ((γ : ℂ) • H).mulVec v = ((γ : ℂ)*(lam : ℂ)) • v := by
    rw [Matrix.smul_mulVec,he,smul_smul]
  have hact : (H*H-(γ : ℂ) • H).mulVec v = ((lam*lam-γ*lam : ℝ) : ℂ) • v := by
    rw [Matrix.sub_mulVec,hs,ht,← sub_smul]
    push_cast
    rfl
  rw [hact, dotProduct_smul] at hq
  have hmassEq : (dotProduct (star v) v).re = ∑ i : I, ‖v i‖^2 := by
    have h := LTI.Intertwine.identityQuadratic (1 : ℝ) v
    simpa only [Complex.ofReal_one,one_smul,Matrix.one_mulVec,one_mul,
      LTI.Intertwine.squaredMass] using h
  have hr := (Complex.nonneg_iff.mp hq).1
  rw [smul_eq_mul,Complex.mul_re] at hr
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hmassEq] at hr
  have hnon : 0 ≤ lam*lam-γ*lam := nonneg_of_mul_nonneg_left hr hmass
  have hprod : 0 ≤ (lam-γ)*lam := by linarith only [hnon]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hprod hlam)
end LTI.PeriodicCertificate

#print axioms LTI.PeriodicCertificate.squareCorrelation
#print axioms LTI.PeriodicCertificate.reverseIsNegative
#print axioms LTI.PeriodicCertificate.cyclicDifferenceZero
#print axioms LTI.PeriodicCertificate.splitOffsets
#print axioms LTI.PeriodicCertificate.sumLocalSquare
#print axioms LTI.PeriodicCertificate.squareCertificate
#print axioms LTI.PeriodicCertificate.certificateEigenvalue
