import LTI.SewingWindow
import LTI.Transfer

/-! Exact physical coordinate identities for the nonunitary endpoint
whitening. In particular the two inner factors are reversed. -/
open scoped BigOperators
namespace LTI.SewingGauge
open LTI.PhysicalSewing (Mat Pair End Out inputBlock outputBlock inputOrder outputOrder reorderColumns)
open LTI.MPS (tensorBlock squaredMass outerBufferVector)
open LTI.Transfer (endpointProduct)
variable {D P Q X Y Z U V A B C : Type*}
  [Fintype D] [Fintype P] [Fintype Q] [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype U] [Fintype V] [Fintype A] [Fintype B] [Fintype C]
set_option maxHeartbeats 1000000

def reorderSquare (M : Mat U U) (e : V ≃ U) : Mat V V :=
  Matrix.of fun i j => M (e i) (e j)

theorem reorderProduct (W : Mat X U) (M : Mat U U) (e : V ≃ U) :
    reorderColumns (W*M) e = reorderColumns W e * reorderSquare M e := by
  ext x j
  change (∑ u : U, W x u * M u (e j)) = ∑ v : V, W x (e v) * M (e v) (e j)
  exact (e.sum_comp (fun u => W x u * M u (e j))).symm

theorem tensorBlockMul (M : Mat X Y) (N : Mat A B) (K : Mat Y Z) (L : Mat B C) :
    tensorBlock (M*K) (N*L) = tensorBlock M N * tensorBlock K L := by
  ext xa zc
  rcases xa with ⟨x,a⟩
  rcases zc with ⟨z,c⟩
  simp only [tensorBlock, Matrix.of_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset B))]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem tensorBlockOne [DecidableEq X] [DecidableEq Y] :
    tensorBlock (1 : Mat X X) (1 : Mat Y Y) = (1 : Mat (X × Y) (X × Y)) := by
  ext xy uv
  rcases xy with ⟨x,y⟩
  rcases uv with ⟨u,v⟩
  by_cases hx : x=u <;> by_cases hy : y=v <;>
    simp [tensorBlock, Matrix.one_apply, Prod.mk.injEq, hx,hy]

theorem inputGauge (W : Mat P (Pair D)) (TL TR : Mat D D) :
    inputBlock (W * endpointProduct TL TR) = inputBlock W *
      tensorBlock (endpointProduct TL TR) (endpointProduct TR TL) := by
  unfold inputBlock
  rw [tensorBlockMul, reorderProduct]
  congr 1
  ext oi ab
  rcases oi with ⟨⟨o₁,o₂⟩,⟨i₁,i₂⟩⟩
  rcases ab with ⟨⟨a₁,a₂⟩,⟨b₁,b₂⟩⟩
  simp only [reorderSquare, inputOrder, endpointProduct, tensorBlock, Matrix.of_apply, Equiv.coe_fn_mk]
  ring

theorem outputGauge (W : Mat P (Pair D)) (F : Mat Q (Pair D)) (TL TR : Mat D D) :
    outputBlock (W * endpointProduct TL TR) (F * endpointProduct TL TR) =
      outputBlock W F * tensorBlock
        (tensorBlock (endpointProduct TL TR) (endpointProduct TL TR))
        (endpointProduct TR TL) := by
  unfold outputBlock
  rw [tensorBlockMul W W (endpointProduct TL TR) (endpointProduct TL TR),
    tensorBlockMul (tensorBlock W W) F
      (tensorBlock (endpointProduct TL TR) (endpointProduct TL TR)) (endpointProduct TL TR),
    reorderProduct]
  congr 1
  ext oi ab
  rcases oi with ⟨⟨⟨o₁,o₂⟩,⟨z₁,z₂⟩⟩,⟨i₁,i₂⟩⟩
  rcases ab with ⟨⟨⟨a₁,a₂⟩,⟨c₁,c₂⟩⟩,⟨b₁,b₂⟩⟩
  simp only [reorderSquare, outputOrder, endpointProduct, tensorBlock, Matrix.of_apply, Equiv.coe_fn_mk]
  ring

theorem rawResetNonzero [Nonempty D] : (outerBufferVector : End D → ℂ) ≠ 0 := by
  classical
  let d : D := Classical.choice (inferInstance : Nonempty D)
  intro h
  have hz := congrFun h ((d,d),(d,d))
  simp [outerBufferVector] at hz

theorem normalizeInverseReset [DecidableEq X]
    (T S : Mat X X) (hTS : T*S=1) (raw : X → ℂ) (hraw : raw ≠ 0) :
    ∃ (eta : X → ℂ) (c : ℝ), 0 < c ∧ squaredMass eta=1 ∧
      Matrix.mulVec T eta = fun z => (c : ℂ)*raw z := by
  let w := Matrix.mulVec S raw
  have hTw : Matrix.mulVec T w = raw := by
    change Matrix.mulVec T (Matrix.mulVec S raw) = raw
    rw [Matrix.mulVec_mulVec,hTS,Matrix.one_mulVec]
  have hw : w ≠ 0 := by
    intro hz
    rw [hz] at hTw
    exact hraw (by simpa using hTw.symm)
  have hm : 0 < squaredMass w := LTI.BlockProjection.positiveMass w hw
  let c : ℝ := (Real.sqrt (squaredMass w))⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hm)
  let eta : X → ℂ := fun z => (c : ℂ)*w z
  have hscalar : c^2 * squaredMass w = 1 := by
    change (Real.sqrt (squaredMass w))⁻¹ ^ 2 * squaredMass w = 1
    rw [inv_pow, Real.sq_sqrt hm.le, inv_mul_cancel₀ (ne_of_gt hm)]
  have hnorm : squaredMass eta = 1 := by
    calc
      squaredMass eta = c^2*squaredMass w := by
        simp only [squaredMass, eta, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hc, Finset.mul_sum]
      _ = 1 := hscalar
  refine ⟨eta,c,hc,hnorm,?_⟩
  funext z
  calc
    Matrix.mulVec T eta z = (c : ℂ)*Matrix.mulVec T w z := by
      simp only [eta, Matrix.mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [hTw]

theorem actualReset [DecidableEq D] [Nonempty D]
    (TL TR SL SR : Mat D D) (hL : TL*SL=1) (hR : TR*SR=1) :
    ∃ (eta : End D → ℂ) (c : ℝ), 0 < c ∧ squaredMass eta=1 ∧
      Matrix.mulVec (tensorBlock (endpointProduct TL TR) (endpointProduct TL TR)) eta =
        fun z => (c : ℂ)*outerBufferVector z := by
  let T := endpointProduct TL TR
  let S := endpointProduct SL SR
  have hTS : T*S=1 := by
    change endpointProduct TL TR * endpointProduct SL SR=1
    rw [LTI.Transfer.endpointProductMul,hL,hR,LTI.Transfer.endpointProductOne]
  have hU : tensorBlock T T * tensorBlock S S = 1 := by
    rw [← tensorBlockMul,hTS,tensorBlockOne]
  exact normalizeInverseReset (tensorBlock T T) (tensorBlock S S) hU
    outerBufferVector rawResetNonzero

theorem gaugeResetAction [DecidableEq D]
    (T Ti S : Mat (Pair D) (Pair D)) (U : Mat (End D) (End D))
    (hTi : Ti*T=1) (eta raw : End D → ℂ) (c : ℂ)
    (heta : Matrix.mulVec U eta = fun z => c*raw z)
    (x : End D → ℂ) (j : Pair D) (v : End D) (k : Pair D) :
    Matrix.mulVec (tensorBlock U S) (Matrix.mulVec (LTI.MPS.resetMatrix eta j) x) (v,k) =
      c * (∑ o : Pair D, Ti j o * Matrix.mulVec (LTI.MPS.resetMatrix raw o)
        (Matrix.mulVec (tensorBlock T S) x) (v,k)) := by
  have hin (o b : Pair D) : Matrix.mulVec (tensorBlock T S) x (o,b) =
      LTI.GaugeReset.transform T S (fun a k => x (a,k)) o b := by
    simp only [tensorBlock, Matrix.of_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, LTI.GaugeReset.transform]
  have hout : Matrix.mulVec (tensorBlock U S) (Matrix.mulVec (LTI.MPS.resetMatrix eta j) x) (v,k) =
      LTI.GaugeReset.outputTransform U S
        (LTI.GaugeReset.reset eta (fun a b => x (a,b)) j) v k := by
    change (∑ z : End D × Pair D, U v z.1 * S k z.2 *
      Matrix.mulVec (LTI.MPS.resetMatrix eta j) x z) = _
    simp only [LTI.MPS.resetMatrixApply, Fintype.sum_prod_type,
      LTI.GaugeReset.outputTransform, LTI.GaugeReset.reset]
  rw [hout]
  simp only [LTI.MPS.resetMatrixApply, hin]
  exact LTI.GaugeReset.whitenedResetLinearCombination T Ti U S hTi eta raw c
    (fun z => congrFun heta z) (fun a b => x (a,b)) j v k

theorem whitenedPhysicalReset [DecidableEq D] [DecidableEq P]
    (W : Mat P (Pair D)) (Bf : Mat Q (Pair D))
    (TL TR SL SR : Mat D D)
    (hL : TL*SL=1) (hR : TR*SR=1) (hSL : SL*TL=1) (hSR : SR*TR=1)
    (G : Mat (End D) (P × P)) (p : Mat (P × P) (P × P))
    (hGW : G*inputBlock (W*endpointProduct TL TR)=1)
    (hpW : p*inputBlock (W*endpointProduct TL TR)=inputBlock (W*endpointProduct TL TR))
    (eta : End D → ℂ) (c : ℂ)
    (heta : Matrix.mulVec (tensorBlock (endpointProduct TL TR) (endpointProduct TL TR)) eta =
      fun z => c*outerBufferVector z)
    (buf : Q → ℂ) (x : End D → ℂ) (j : Pair D) (y : (P × P) × Q) :
    Matrix.mulVec (LTI.PhysicalSewing.kraus
      (outputBlock (W*endpointProduct TL TR) (Bf*endpointProduct TL TR)) G p eta buf (Sum.inl j))
      (Matrix.mulVec (inputBlock W) x) y =
      c * (∑ o : Pair D, endpointProduct SL SR j o * Matrix.mulVec (outputBlock W Bf)
        (Matrix.mulVec (LTI.MPS.resetMatrix outerBufferVector o) x) y) := by
  classical
  let T := endpointProduct TL TR
  let Ti := endpointProduct SL SR
  let S := endpointProduct TR TL
  let Si := endpointProduct SR SL
  let U := tensorBlock T T
  let F := tensorBlock T S
  let Fi := tensorBlock Ti Si
  have hT : T*Ti=1 := by
    change endpointProduct TL TR * endpointProduct SL SR=1
    rw [LTI.Transfer.endpointProductMul,hL,hR,LTI.Transfer.endpointProductOne]
  have hS : S*Si=1 := by
    change endpointProduct TR TL * endpointProduct SR SL=1
    rw [LTI.Transfer.endpointProductMul,hR,hL,LTI.Transfer.endpointProductOne]
  have hTi : Ti*T=1 := by
    change endpointProduct SL SR * endpointProduct TL TR=1
    rw [LTI.Transfer.endpointProductMul,hSL,hSR,LTI.Transfer.endpointProductOne]
  have hF : F*Fi=1 := by
    change tensorBlock T S * tensorBlock Ti Si=1
    rw [← tensorBlockMul,hT,hS,tensorBlockOne]
  let xw := Matrix.mulVec Fi x
  have hback : Matrix.mulVec F xw=x := by
    change Matrix.mulVec F (Matrix.mulVec Fi x)=x
    rw [Matrix.mulVec_mulVec,hF,Matrix.one_mulVec]
  have hin : Matrix.mulVec (inputBlock (W*T)) xw = Matrix.mulVec (inputBlock W) x := by
    change Matrix.mulVec (inputBlock (W*endpointProduct TL TR)) xw = _
    rw [inputGauge,← Matrix.mulVec_mulVec]
    exact congrArg (Matrix.mulVec (inputBlock W)) hback
  rw [← hin]
  change Matrix.mulVec (outputBlock (W*T) (Bf*T) *
    (LTI.MPS.resetMatrix eta j * (G*p : Mat (End D) (P × P)) : Mat (Out D) (P × P)) :
      Mat ((P × P) × Q) (P × P)) (Matrix.mulVec (inputBlock (W*T)) xw) y = _
  rw [← LTI.MPS.physicalKrausMatrix]
  unfold LTI.MPS.physicalKrausVector
  rw [LTI.SewingWindow.recoverWindow (inputBlock (W*T)) G p hGW hpW xw]
  have hout : outputBlock (W*T) (Bf*T) = outputBlock W Bf * tensorBlock U S :=
    outputGauge W Bf TL TR
  rw [hout,← Matrix.mulVec_mulVec]
  have hvec : Matrix.mulVec (tensorBlock U S) (Matrix.mulVec (LTI.MPS.resetMatrix eta j) xw) =
      fun z => c * (∑ o : Pair D, Ti j o * Matrix.mulVec
        (LTI.MPS.resetMatrix outerBufferVector o) x z) := by
    funext z
    have hz := gaugeResetAction T Ti S U hTi eta outerBufferVector c heta xw j z.1 z.2
    change Matrix.mulVec (tensorBlock U S) (Matrix.mulVec (LTI.MPS.resetMatrix eta j) xw) z =
      c * (∑ o : Pair D, Ti j o * Matrix.mulVec (LTI.MPS.resetMatrix outerBufferVector o)
        (Matrix.mulVec F xw) z) at hz
    rw [hback] at hz
    exact hz
  rw [hvec]
  change Matrix.mulVec (outputBlock W Bf) (fun z => c * (∑ o : Pair D,
    Ti j o * Matrix.mulVec (LTI.MPS.resetMatrix outerBufferVector o) x z)) y =
      c * (∑ o : Pair D, Ti j o * Matrix.mulVec (outputBlock W Bf)
        (Matrix.mulVec (LTI.MPS.resetMatrix outerBufferVector o) x) y)
  calc
    _ = ∑ z : Out D, ∑ o : Pair D, (outputBlock W Bf) y z *
        (c * (Ti j o * Matrix.mulVec (LTI.MPS.resetMatrix outerBufferVector o) x z)) := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    _ = ∑ o : Pair D, ∑ z : Out D, (outputBlock W Bf) y z *
        (c * (Ti j o * Matrix.mulVec (LTI.MPS.resetMatrix outerBufferVector o) x z)) := Finset.sum_comm
    _ = _ := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro o _
      apply Finset.sum_congr rfl
      intro z _
      ring

theorem whitenedKrausWindow [DecidableEq D] [DecidableEq P]
    (Tn : LTI.MPS.Tensor P D) (Bn : LTI.MPS.Tensor Q D)
    (TL TR SL SR : Mat D D)
    (hL : TL*SL=1) (hR : TR*SR=1) (hSL : SL*TL=1) (hSR : SR*TR=1)
    (G : Mat (End D) (P × P)) (p : Mat (P × P) (P × P))
    (hGW : G*inputBlock (LTI.MPS.blockMatrix Tn*endpointProduct TL TR)=1)
    (hpW : p*inputBlock (LTI.MPS.blockMatrix Tn*endpointProduct TL TR)=
      inputBlock (LTI.MPS.blockMatrix Tn*endpointProduct TL TR))
    (eta : End D → ℂ) (c : ℂ)
    (heta : Matrix.mulVec (tensorBlock (endpointProduct TL TR) (endpointProduct TL TR)) eta =
      fun z => c*outerBufferVector z)
    (buf : Q → ℂ) (A C : Mat D D) (a b u v : D)
    (j : Pair D) (l r : P) (s : Q) :
    Matrix.mulVec (LTI.PhysicalSewing.kraus
      (outputBlock (LTI.MPS.blockMatrix Tn*endpointProduct TL TR)
        (LTI.MPS.blockMatrix Bn*endpointProduct TL TR)) G p eta buf (Sum.inl j))
      (fun lr : P × P => (Tn lr.1 * A) a v * (C * Tn lr.2) u b) ((l,r),s) =
      (c * endpointProduct SL SR j (a,b)) * (((C * Tn r) * Bn s) * (Tn l * A)) u v := by
  classical
  let x := LTI.MPS.windowVirtual A C a b u v
  have hx : (fun lr : P × P => (Tn lr.1 * A) a v * (C * Tn lr.2) u b) =
      Matrix.mulVec (inputBlock (LTI.MPS.blockMatrix Tn)) x := by
    funext lr
    exact (LTI.SewingWindow.rawWindowAction Tn A C a b u v lr.1 lr.2).symm
  rw [hx, whitenedPhysicalReset (LTI.MPS.blockMatrix Tn) (LTI.MPS.blockMatrix Bn)
    TL TR SL SR hL hR hSL hSR G p hGW hpW eta c heta buf x j ((l,r),s)]
  simp only [LTI.SewingWindow.rawOutputAction, LTI.MPS.physicalResetIdentity, x,
    LTI.MPS.sewnWindowIdentity, mul_ite, mul_zero]
  rw [Finset.sum_eq_single (a,b)]
  · simp only [if_true]
    ring
  · intro o _ ho
    simp [ho]
  · simp

theorem whitenedComplementImage [DecidableEq D] [DecidableEq P]
    (W : Mat P (Pair D)) (Bf : Mat Q (Pair D)) (TL TR SL SR : Mat D D)
    (hL : TL*SL=1) (hR : TR*SR=1)
    (G : Mat (End D) (P × P)) (p : Mat (P × P) (P × P))
    (hpW : p*inputBlock (W*endpointProduct TL TR)=inputBlock (W*endpointProduct TL TR))
    (eta : End D → ℂ) (buf : Q → ℂ) (x : End D → ℂ) :
    Matrix.mulVec (LTI.PhysicalSewing.kraus
      (outputBlock (W*endpointProduct TL TR) (Bf*endpointProduct TL TR)) G p eta buf (Sum.inr ()))
      (Matrix.mulVec (inputBlock W) x) = 0 := by
  let T := endpointProduct TL TR
  let Ti := endpointProduct SL SR
  let S := endpointProduct TR TL
  let Si := endpointProduct SR SL
  have hT : T*Ti=1 := by
    change endpointProduct TL TR * endpointProduct SL SR=1
    rw [LTI.Transfer.endpointProductMul,hL,hR,LTI.Transfer.endpointProductOne]
  have hS : S*Si=1 := by
    change endpointProduct TR TL * endpointProduct SR SL=1
    rw [LTI.Transfer.endpointProductMul,hR,hL,LTI.Transfer.endpointProductOne]
  have hF : tensorBlock T S * tensorBlock Ti Si=1 := by
    rw [← tensorBlockMul,hT,hS,tensorBlockOne]
  let xw := Matrix.mulVec (tensorBlock Ti Si) x
  have hback : Matrix.mulVec (tensorBlock T S) xw=x := by
    change Matrix.mulVec (tensorBlock T S) (Matrix.mulVec (tensorBlock Ti Si) x)=x
    rw [Matrix.mulVec_mulVec,hF,Matrix.one_mulVec]
  have hin : Matrix.mulVec (inputBlock (W*T)) xw = Matrix.mulVec (inputBlock W) x := by
    change Matrix.mulVec (inputBlock (W*endpointProduct TL TR)) xw = _
    rw [inputGauge,← Matrix.mulVec_mulVec]
    exact congrArg (Matrix.mulVec (inputBlock W)) hback
  have hpv : Matrix.mulVec p (Matrix.mulVec (inputBlock W) x) =
      Matrix.mulVec (inputBlock W) x := by
    rw [← hin,Matrix.mulVec_mulVec,hpW]
  have hz : Matrix.mulVec (1-p) (Matrix.mulVec (inputBlock W) x)=0 := by
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,hpv,sub_self]
  change Matrix.mulVec (LTI.PhysicalSewing.appendMatrix (X := P × P) buf * (1-p) :
    Mat ((P × P) × Q) (P × P)) (Matrix.mulVec (inputBlock W) x)=0
  rw [← Matrix.mulVec_mulVec,hz]
  simp
end LTI.SewingGauge

#print axioms LTI.SewingGauge.reorderProduct
#print axioms LTI.SewingGauge.tensorBlockMul
#print axioms LTI.SewingGauge.tensorBlockOne
#print axioms LTI.SewingGauge.inputGauge
#print axioms LTI.SewingGauge.outputGauge
#print axioms LTI.SewingGauge.rawResetNonzero
#print axioms LTI.SewingGauge.normalizeInverseReset
#print axioms LTI.SewingGauge.actualReset
#print axioms LTI.SewingGauge.gaugeResetAction
#print axioms LTI.SewingGauge.whitenedPhysicalReset
#print axioms LTI.SewingGauge.whitenedKrausWindow
#print axioms LTI.SewingGauge.whitenedComplementImage
