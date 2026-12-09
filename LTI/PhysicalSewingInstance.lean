import LTI.PhysicalWindowDefect
import LTI.PhysicalSewnAction

/-! Instantiate the real buffered channel with fixed endpoint, gauge and
support data. The very same Kraus matrices are used for the first and
second moment limits. No relative comparison is assumed here. -/
open Filter
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.PhysicalSewingInstance
open LTI.Chain (Op Word CenteredFamily InfiniteFF expectation)
open LTI.Transfer (Tensor wordTensor endpointProduct)
open LTI.MPS (blockMatrix squaredMass Annihilates)
open LTI.PhysicalSewing (Pair End inputBlock outputBlock kraus)
open LTI.SewnBoundary (Input Output)
open LTI.FixedWindowCoordinates (oldOdd innerWord)
open LTI.RawMomentLimits (BranchData rawK)
open LTI.PhysicalSewnAction (innerOperator innerHamiltonian sewnHamiltonian bufferHamiltonian)
open LTI.Intertwine (interior exterior)
open LTI.Kraus (energy channel)
variable {d D : Type*} [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
set_option maxHeartbeats 8000000
abbrev Mat (X Y : Type*) := Matrix X Y ℂ
abbrev Mid (d : Type*) (s : ℕ) := Word d 1 × (Word d (2*s+1) × Word d 1)
abbrev Old (d : Type*) (m s : ℕ) := Input (Word d m) (Word d 1) (Word d (2*s+1))

/-- Fixed exterior data, independent of the retained volume and buffer.
The lower/upper mass constants refer to the actual whitened block. -/
structure ExteriorData (A : Tensor d D) (m : ℕ) where
  TL : Mat D D
  TR : Mat D D
  SL : Mat D D
  SR : Mat D D
  leftInv : TL*SL=1
  rightInv : TR*SR=1
  leftInv' : SL*TL=1
  rightInv' : SR*TR=1
  G : Mat (End D) (Word d m × Word d m)
  p : Mat (Word d m × Word d m) (Word d m × Word d m)
  eta : End D → ℂ
  beta : Pair D → ℂ
  c : ℂ
  l : ℝ
  u : ℝ
  lPos : 0<l
  uPos : 0<u
  lu : l≤u
  etaMass : squaredMass eta=1
  betaMass : squaredMass beta=1
  reset : (LTI.MPS.tensorBlock (endpointProduct TL TR) (endpointProduct TL TR)).mulVec eta =
    fun z => c*LTI.MPS.outerBufferVector z
  GW : G*inputBlock (blockMatrix (wordTensor A m)*endpointProduct TL TR)=1
  pW : p*inputBlock (blockMatrix (wordTensor A m)*endpointProduct TL TR)=
    inputBlock (blockMatrix (wordTensor A m)*endpointProduct TL TR)
  pHerm : p.IsHermitian
  pp : p*p=p
  WGp : inputBlock (blockMatrix (wordTensor A m)*endpointProduct TL TR)*G*p=p
  mass : ∀ v, l*squaredMass v ≤ squaredMass ((blockMatrix (wordTensor A m)*endpointProduct TL TR).mulVec v) ∧
    squaredMass ((blockMatrix (wordTensor A m)*endpointProduct TL TR).mulVec v) ≤ u*squaredMass v

/-- The good-support factorization is the product of the two physical
end support projections. It is independent of the buffer length. -/
structure SupportData (A : Tensor d D) (m s : ℕ) where
  J : Mat (LTI.WindowSupport.GoodIndex D (Word d (2*s+1))) (Old d m s)
  P : Mat (Old d m s) (Old d m s)
  factor : LTI.WindowSupport.goodBlock (I := Word d (2*s+1)) (wordTensor A m) (wordTensor A 1)*J=P
  herm : P.IsHermitian
  idem : P*P=P

noncomputable def branches {A : Tensor d D} {m s : ℕ} (x : ExteriorData A m)
    (rho R : Mat (Old d m s) (Old d m s)) (L : Mat (Pair D) (Old d m s)) :
    BranchData D (Word d m) (Mid d s) where
  W := blockMatrix (wordTensor A m)*endpointProduct x.TL x.TR
  G := x.G
  p := x.p
  eta := x.eta
  beta := x.beta
  T := endpointProduct x.TL x.TR
  rho := rho
  R := R
  L := L

/-- Construct actual exterior data from the common virtual gauges and
mass estimates. There is one fixed choice of inverse and projector. -/
theorem existsExteriorData (A : Tensor d D) (m : ℕ)
    (TL TR SL SR : Mat D D) (hL : TL*SL=1) (hR : TR*SR=1)
    (hSL : SL*TL=1) (hSR : SR*TR=1)
    (eta : End D → ℂ) (beta : Pair D → ℂ) (c : ℂ)
    (heta : squaredMass eta=1) (hbeta : squaredMass beta=1)
    (hreset : (LTI.MPS.tensorBlock (endpointProduct TL TR) (endpointProduct TL TR)).mulVec eta =
      fun z => c*LTI.MPS.outerBufferVector z)
    (l u : ℝ) (hl : 0<l) (hu : 0<u) (hlu : l≤u)
    (hW : ∀ v, l*squaredMass v ≤ squaredMass ((blockMatrix (wordTensor A m)*endpointProduct TL TR).mulVec v) ∧
      squaredMass ((blockMatrix (wordTensor A m)*endpointProduct TL TR).mulVec v)≤u*squaredMass v) :
    ∃ x : ExteriorData A m, x.TL=TL ∧ x.TR=TR ∧ x.l=l ∧ x.u=u := by
  obtain ⟨G,p,hGW,_,hp,hpp,hpW,hWGp⟩ := LTI.PhysicalSewing.fixedExteriorProjection
    (blockMatrix (wordTensor A m)*endpointProduct TL TR) l u hl hu hlu hW
  let x : ExteriorData A m :=
    { TL := TL, TR := TR, SL := SL, SR := SR
      leftInv := hL, rightInv := hR, leftInv' := hSL, rightInv' := hSR
      G := G, p := p, eta := eta, beta := beta, c := c
      l := l, u := u, lPos := hl, uPos := hu, lu := hlu
      etaMass := heta, betaMass := hbeta, reset := hreset
      GW := hGW, pW := hpW, pHerm := hp, pp := hpp, WGp := hWGp, mass := hW }
  exact ⟨x,rfl,rfl,rfl,rfl⟩

/-- Word length transport does not change the MPS coefficients. -/
theorem wordTensorCast (A : Tensor d D) {n n' : ℕ} (h : n=n') (w : Word d n) :
    wordTensor A n' (LTI.SeamDecomposition.wordCast h w)=wordTensor A n w := by
  subst n'
  rfl

/-- The physical endpoint inverse is reindexed, not recomputed. This
ensures that the support used in channelBounds is precisely the support
controlled by the two-end parent estimate. -/
noncomputable def endpointSupport (A : Tensor d D) (m s : ℕ)
    (P : Op d (m+1)) (G : Mat (Pair D) (Word d (m+1)))
    (hPG : blockMatrix (wordTensor A (m+1))*G=P)
    (hP : P.IsHermitian) (hPP : P*P=P) : SupportData A m s := by
  classical
  let eL := LTI.SewnWordGeometry.joinWord (d := d) m 1
  let eR := LTI.PhysicalWindowDefect.rightJoin (d := d) m
  let PL := P.submatrix eL eL
  let PR := P.submatrix eR eR
  let JL := G.submatrix (Equiv.refl (Pair D)) eL
  let JR := G.submatrix (Equiv.refl (Pair D)) eR
  have hWL : blockMatrix (LTI.WindowSupport.leftWindow (wordTensor A m) (wordTensor A 1)) =
      (blockMatrix (wordTensor A (m+1))).submatrix eL (Equiv.refl (Pair D)) := by
    ext i j
    change (wordTensor A m i.1*wordTensor A 1 i.2) j.1 j.2 = wordTensor A (m+1) (eL i) j.1 j.2
    exact congrArg (fun M : Mat D D => M j.1 j.2)
      (LTI.SewnWordGeometry.joinTensor A m 1 i.1 i.2).symm
  have hWR : blockMatrix (LTI.WindowSupport.rightWindow (wordTensor A m) (wordTensor A 1)) =
      (blockMatrix (wordTensor A (m+1))).submatrix eR (Equiv.refl (Pair D)) := by
    ext i j
    change (wordTensor A 1 i.1*wordTensor A m i.2) j.1 j.2 = wordTensor A (m+1) (eR i) j.1 j.2
    have hn : 1+m=m+1 := by omega
    change _ = wordTensor A (m+1) (LTI.SeamDecomposition.wordCast hn (LTI.SewnWordGeometry.joinWord 1 m i)) j.1 j.2
    exact congrArg (fun M : Mat D D => M j.1 j.2)
      ((wordTensorCast A hn (LTI.SewnWordGeometry.joinWord 1 m i)).trans
        (LTI.SewnWordGeometry.joinTensor A 1 m i.1 i.2)).symm
  have hL : blockMatrix (LTI.WindowSupport.leftWindow (wordTensor A m) (wordTensor A 1))*JL=PL := by
    rw [hWL]
    dsimp only [JL,PL]
    rw [Matrix.submatrix_mul_equiv,hPG]
  have hR : blockMatrix (LTI.WindowSupport.rightWindow (wordTensor A m) (wordTensor A 1))*JR=PR := by
    rw [hWR]
    dsimp only [JR,PR]
    rw [Matrix.submatrix_mul_equiv,hPG]
  have hLL : PL*PL=PL := by dsimp only [PL]; rw [Matrix.submatrix_mul_equiv,hPP]
  have hRR : PR*PR=PR := by dsimp only [PR]; rw [Matrix.submatrix_mul_equiv,hPP]
  exact ⟨LTI.SewingParentSupport.goodInverse JL JR,LTI.SewingParentSupport.goodProjection PL PR,
    LTI.SewingParentSupport.goodProductFactor _ _ JL JR PL PR hL hR,
    LTI.SewingParentSupport.goodProjectionHermitian PL PR (hP.submatrix _) (hP.submatrix _),
    LTI.SewingParentSupport.goodProjectionIdempotent PL PR hLL hRR⟩

/-- The support certificate's actual P field agrees with the projection
in rawEndDefectParent. -/
theorem endpointSupportProjection (A : Tensor d D) (m s : ℕ)
    (P : Op d (m+1)) (G : Mat (Pair D) (Word d (m+1)))
    (hPG : blockMatrix (wordTensor A (m+1))*G=P) (hP : P.IsHermitian) (hPP : P*P=P) :
    (endpointSupport A m s P G hPG hP hPP).P = LTI.SewingParentSupport.goodProjection
      (P.submatrix (LTI.SewnWordGeometry.joinWord m 1) (LTI.SewnWordGeometry.joinWord m 1))
      (P.submatrix (LTI.PhysicalWindowDefect.rightJoin m) (LTI.PhysicalWindowDefect.rightJoin m)) := rfl

/-- Both numerical channel estimates, for the SAME branch data used in
PhysicalSewnAction. hcap is the interaction contraction assumption. -/
theorem channelBounds (A : Tensor d D) (h : Mat (d × d) (d × d))
    (hp : h.PosSemidef) (hc : h≤1)
    (hh : Annihilates h (fun x : d × d => A x.1*A x.2)) (m s r : ℕ)
    (x : ExteriorData A m) (y : SupportData A m s)
    (rho R : Mat (Old d m s) (Old d m s)) (hrho : rho.PosSemidef)
    (L : Mat (Pair D) (Old d m s))
    (lr ur e : ℝ) (hlr : 0≤lr) (hur : 0≤ur)
    (hB : ∀ v, lr*squaredMass v ≤ squaredMass ((blockMatrix (wordTensor A (r+2))*endpointProduct x.TL x.TR).mulVec v) ∧
      squaredMass ((blockMatrix (wordTensor A (r+2))*endpointProduct x.TL x.TR).mulVec v)≤ur*squaredMass v)
    (he : energy rho (1-y.P)≤e) :
    let a := x.l^2*lr/x.u^2
    let b := x.u^2*ur/x.l^2
    let M : ℝ := 2*(m:ℝ)+2
    let F := interior (Word d m × Word d m) (innerOperator h s)
    let S := sewnHamiltonian h m s r
    let sig := channel (rawK A (branches x rho R L) r) rho
    a*energy rho F≤energy sig S ∧
    energy sig S≤b*energy rho F+M*b*e ∧
    energy sig (S*S)≤(Real.sqrt (b*energy rho (F*F))+Real.sqrt (M^2*b*e))^2 := by
  have hF : (innerHamiltonian h s).PosSemidef := by
    unfold innerHamiltonian
    exact Matrix.posSemidef_sum _ (fun j hj => LTI.PhysicalLTIMoments.physicalBondPSD h hp _ j
      (by have := Finset.mem_range.mp hj; omega))
  have hC : (bufferHamiltonian h r).PosSemidef := by
    unfold bufferHamiltonian
    exact Matrix.posSemidef_sum _ (fun j hj => LTI.PhysicalLTIMoments.physicalBondPSD h hp _ j
      (by have := Finset.mem_range.mp hj; omega))
  have hseam := LTI.PhysicalSeamBounds.physicalSeamCap (J := Word d (2*s+1)) h hp hc m (r+2) (by omega)
  dsimp only at hseam
  -- Keep the concrete index type visible to the typeclass synthesizer.
  -- The only discrepancy is the DecidableEq instance in the unit matrix.
  let H : Mat (Output (Word d m) (Word d (r+2)) (Word d 1) (Word d (2*s+1)))
      (Output (Word d m) (Word d (r+2)) (Word d 1) (Word d (2*s+1))) :=
    LTI.SewnBoundary.cycleLift (I := Word d (2*s+1))
      (LTI.PhysicalSeamBounds.seamOperator h m (r+2))
  have hcap' : H≤((2*(m:ℝ)+2 : ℝ):ℂ) •
      (1 : Mat (Output (Word d m) (Word d (r+2)) (Word d 1) (Word d (2*s+1)))
        (Output (Word d m) (Word d (r+2)) (Word d 1) (Word d (2*s+1)))) := by
    convert hseam.2.1 using 1 <;> (ext i j; by_cases hij : i=j <;> simp [Matrix.one_apply,hij])
  have hsq' : H*H≤(((2*(m:ℝ)+2)^2 : ℝ):ℂ) •
      (1 : Mat (Output (Word d m) (Word d (r+2)) (Word d 1) (Word d (2*s+1)))
        (Output (Word d m) (Word d (r+2)) (Word d 1) (Word d (2*s+1)))) := by
    convert hseam.2.2 using 1 <;> (ext i j; by_cases hij : i=j <;> simp [Matrix.one_apply,hij])
  exact LTI.ActualSewingBounds.actualBufferedBounds (I := Word d (2*s+1))
    (wordTensor A m) (wordTensor A (r+2)) (wordTensor A 1)
    x.TL x.TR x.SL x.SR x.leftInv x.rightInv x.leftInv' x.rightInv'
    x.G x.p x.GW x.pW x.pHerm x.pp x.WGp x.eta x.c x.etaMass x.reset
    x.beta x.betaMass x.l x.u lr ur x.lPos x.uPos x.lu hlr hur x.mass hB
    y.J y.P rho y.factor y.herm y.idem hrho (innerOperator h s) (hF.submatrix (innerWord s))
    (LTI.PhysicalSeamBounds.seamOperator h m (r+2))
    (LTI.PhysicalSeamBounds.seamOperatorPositive h hp m (r+2) (by omega))
    (LTI.PhysicalSeamBounds.seamAnnihilates A h hh m (r+2) (by omega))
    (bufferHamiltonian h r) hC.isHermitian (LTI.PhysicalSewnAction.bufferHamiltonianKills A h hh r)
    (2*(m:ℝ)+2) e (by positivity) he hcap' hsq'

/-- The untouched interior gives a lower first-moment bound for any
positive observable, in particular the complement of the actual MPS
support. It uses the same mass constants as channelBounds. -/
theorem retainedObservableLower (A : Tensor d D) (m s r : ℕ)
    (x : ExteriorData A m) (rho R : Mat (Old d m s) (Old d m s)) (hrho : rho.PosSemidef)
    (L : Mat (Pair D) (Old d m s)) (F : Mat (Mid d s) (Mid d s)) (hF : F.PosSemidef)
    (lr ur : ℝ) (hlr : 0≤lr) (hur : 0≤ur)
    (hB : ∀ v, lr*squaredMass v ≤ squaredMass ((blockMatrix (wordTensor A (r+2))*endpointProduct x.TL x.TR).mulVec v) ∧
      squaredMass ((blockMatrix (wordTensor A (r+2))*endpointProduct x.TL x.TR).mulVec v)≤ur*squaredMass v) :
    (x.l^2*lr/x.u^2)*energy rho (interior (Word d m × Word d m) F)≤
      energy (channel (rawK A (branches x rho R L) r) rho)
        (interior ((Word d m × Word d m) × Word d (r+2)) F) := by
  let W := blockMatrix (wordTensor A m)*endpointProduct x.TL x.TR
  let B := blockMatrix (wordTensor A (r+2))*endpointProduct x.TL x.TR
  let K : Pair D ⊕ Unit → Mat ((Word d m × Word d m) × Word d (r+2)) (Word d m × Word d m) :=
    fun j => kraus (outputBlock W B) x.G x.p x.eta (B.mulVec x.beta) j
  let a := x.l^2*lr/x.u^2
  let b := x.u^2*ur/x.l^2
  have hm := LTI.PhysicalSewing.exteriorMassForProjection W B x.l x.u lr ur
    x.lPos x.uPos x.lu hlr hur x.mass hB x.eta x.etaMass x.beta x.betaMass x.G x.p x.pHerm x.pp x.WGp
  obtain ⟨⟨hlo,hhi⟩,_⟩ := LTI.PhysicalSewing.exteriorChannel (I := Mid d s) K a b hm
  exact (LTI.SewingEnergyAssembly.exteriorFirstMoments K rho F hrho hF a b hlo hhi).1
end LTI.PhysicalSewingInstance

#print axioms LTI.PhysicalSewingInstance.existsExteriorData
#print axioms LTI.PhysicalSewingInstance.channelBounds
#print axioms LTI.PhysicalSewingInstance.retainedObservableLower

#print axioms LTI.PhysicalSewingInstance.wordTensorCast
#print axioms LTI.PhysicalSewingInstance.endpointSupportProjection
