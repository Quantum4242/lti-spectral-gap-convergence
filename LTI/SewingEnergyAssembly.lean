import LTI.Kraus
import LTI.Intertwine
import LTI.LocalMoment

/-! Energy estimates for the buffered channel, before any thermodynamic
limit. The physical premises are discharged by the window construction. -/
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace LTI.SewingEnergyAssembly
open LTI.Kraus (channel pullback energy channelPSD channelEnergy energyMono energyScale energyNonneg sandwichMono)
open LTI.LocalMoment (pairing pairingCS pairingNonneg pairingAddRight pairingAddLeft pairingSymm)
variable {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]
  [DecidableEq X] [DecidableEq Y]
abbrev Mat (I K : Type*) := Matrix I K ℂ
set_option maxHeartbeats 1000000

theorem pullbackGram (K : J → Mat Y X) (A : Mat X X) (B : Mat Y Y)
    (hK : ∀ j, (B*K j : Mat Y X)=K j*A) :
    pullback K (B.conjTranspose*B)=A.conjTranspose*pullback K 1*A := by
  have hs (j : J) : ((K j).conjTranspose*B.conjTranspose : Mat X Y)=
      A.conjTranspose*(K j).conjTranspose := by
    have h := congrArg (fun C : Mat Y X => C.conjTranspose) (hK j)
    simpa only [Matrix.conjTranspose_mul] using h
  unfold pullback
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  calc
    ((K j).conjTranspose*(B.conjTranspose*B) : Mat X Y)*K j =
      ((K j).conjTranspose*B.conjTranspose : Mat X Y)*(B*K j : Mat Y X) := by
        simp only [Matrix.mul_assoc]
    _ = (A.conjTranspose*(K j).conjTranspose : Mat X Y)*(K j*A : Mat Y X) := by rw [hs j,hK j]
    _ = _ := by simp only [Matrix.mul_one,Matrix.mul_assoc]

theorem gramEnergyBounds (K : J → Mat Y X) (rho A : Mat X X) (B : Mat Y Y)
    (hrho : rho.PosSemidef) (hK : ∀ j, (B*K j : Mat Y X)=K j*A)
    (a b : ℝ) (hlo : (a : ℂ) • (1 : Mat X X) ≤ pullback K 1)
    (hhi : pullback K 1 ≤ (b : ℂ) • (1 : Mat X X)) :
    a*energy rho (A.conjTranspose*A) ≤ energy (channel K rho) (B.conjTranspose*B) ∧
    energy (channel K rho) (B.conjTranspose*B) ≤ b*energy rho (A.conjTranspose*A) := by
  rw [channelEnergy,pullbackGram K A B hK,← energyScale rho _ a,← energyScale rho _ b]
  constructor
  · apply energyMono _ _ _ hrho
    simpa only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one] using sandwichMono _ _ hlo A
  · apply energyMono _ _ _ hrho
    simpa only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one] using sandwichMono _ _ hhi A

theorem interiorAdjoint {I : Type*} [Fintype I] [DecidableEq X] (A : Mat I I) :
    (LTI.Intertwine.interior X A).conjTranspose=LTI.Intertwine.interior X A.conjTranspose := by
  ext u v
  by_cases h : u.1=v.1
  · simp [LTI.Intertwine.interior, Matrix.conjTranspose_apply,h,h.symm]
  · have h' : v.1≠u.1 := Ne.symm h
    simp [LTI.Intertwine.interior,Matrix.conjTranspose_apply,h,h']

theorem interiorMul {I : Type*} [Fintype I] (A B : Mat I I) :
    LTI.Intertwine.interior X (A*B)=
      LTI.Intertwine.interior X A*LTI.Intertwine.interior X B := by
  classical
  ext u v
  change (if u.1=v.1 then (∑ i : I, A u.2 i*B i v.2) else 0) =
    ∑ z : X × I, (if u.1=z.1 then A u.2 z.2 else 0)*(if z.1=v.1 then B z.2 v.2 else 0)
  rw [Fintype.sum_prod_type,Finset.sum_eq_single u.1]
  · by_cases h : u.1=v.1 <;> simp [h]
  · intro z _ hz
    simp [Ne.symm hz]
  · simp

theorem exteriorFirstMoments {I : Type*} [Fintype I] [DecidableEq I]
    (K : J → Mat Y X) (rho : Mat (X × I) (X × I)) (H : Mat I I)
    (hrho : rho.PosSemidef) (hH : H.PosSemidef) (a b : ℝ)
    (hlo : (a : ℂ) • (1 : Mat (X × I) (X × I)) ≤ pullback (fun j => LTI.Intertwine.exterior (K j)) 1)
    (hhi : pullback (fun j => LTI.Intertwine.exterior (K j)) 1 ≤ (b : ℂ) • (1 : Mat (X × I) (X × I))) :
    a*energy rho (LTI.Intertwine.interior X H) ≤
      energy (channel (fun j => LTI.Intertwine.exterior (K j)) rho) (LTI.Intertwine.interior Y H) ∧
    energy (channel (fun j => LTI.Intertwine.exterior (K j)) rho) (LTI.Intertwine.interior Y H) ≤
      b*energy rho (LTI.Intertwine.interior X H) := by
  obtain ⟨F,hF⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hH.nonneg
  rw [Matrix.star_eq_conjTranspose] at hF
  have he := gramEnergyBounds (fun j => LTI.Intertwine.exterior (K j)) rho
    (LTI.Intertwine.interior X F) (LTI.Intertwine.interior Y F) hrho
    (fun j => LTI.Intertwine.interiorIntertwine (K j) F) a b hlo hhi
  simp only [interiorAdjoint,← interiorMul,← hF] at he
  exact he

theorem energyAdd {I : Type*} [Fintype I] (rho A B : Mat I I) :
    energy rho (A+B)=energy rho A+energy rho B := by
  simp only [energy,Matrix.mul_add,Matrix.trace_add,Complex.add_re]

theorem channelKilled (K : J → Mat Y X) (rho : Mat X X) (C : Mat Y Y)
    (hrho : rho.IsHermitian) (hC : C.IsHermitian)
    (hz : ∀ j, (C*K j : Mat Y X)=0) :
    C*channel K rho=0 ∧ channel K rho*C=0 := by
  have hs (j : J) : ((K j).conjTranspose*C : Mat X Y)=0 := by
    have he := congrArg (fun M : Mat Y X => M.conjTranspose) (hz j)
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_zero,hC.eq] using he
  constructor
  · unfold channel
    rw [Matrix.mul_sum]
    apply Finset.sum_eq_zero
    intro j _
    calc
      C*((K j*rho : Mat Y X)*(K j).conjTranspose) =
        (((C*K j : Mat Y X)*rho : Mat Y X)*(K j).conjTranspose) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hz j,Matrix.zero_mul,Matrix.zero_mul]
  · unfold channel
    rw [Matrix.sum_mul]
    apply Finset.sum_eq_zero
    intro j _
    calc
      ((K j*rho : Mat Y X)*(K j).conjTranspose)*C =
        (K j*rho : Mat Y X)*((K j).conjTranspose*C : Mat X Y) := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [hs j,Matrix.mul_zero]

theorem killedEnergy {I : Type*} [Fintype I] (rho C : Mat I I) (h : rho*C=0) :
    energy rho C=0 := by simp [energy,h]

theorem killedSquare {I : Type*} [Fintype I] (rho A C : Mat I I)
    (hL : C*rho=0) (hR : rho*C=0) :
    energy rho ((A+C)*(A+C))=energy rho (A*A) := by
  have h1 : energy rho (A*C)=0 := by
    unfold energy
    rw [← Matrix.mul_assoc,Matrix.trace_mul_comm (rho*A) C,← Matrix.mul_assoc,hL,
      Matrix.zero_mul,Matrix.trace_zero,Complex.zero_re]
  have h2 : energy rho (C*A)=0 := by
    unfold energy
    rw [← Matrix.mul_assoc,hR,Matrix.zero_mul,Matrix.trace_zero,Complex.zero_re]
  have h3 : energy rho (C*C)=0 := by
    unfold energy
    rw [← Matrix.mul_assoc,hR,Matrix.zero_mul,Matrix.trace_zero,Complex.zero_re]
  simp only [Matrix.add_mul,Matrix.mul_add,energyAdd,h1,h2,h3,add_zero]

theorem squareTriangle {I : Type*} [Fintype I] [DecidableEq I]
    (rho A B : Mat I I) (hrho : rho.PosSemidef) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    energy rho ((A+B)*(A+B)) ≤
      (Real.sqrt (energy rho (A*A))+Real.sqrt (energy rho (B*B)))^2 := by
  let u := pairing rho A A
  let v := pairing rho B B
  let w := pairing rho A B
  have hu : 0≤u := pairingNonneg rho A hrho
  have hv : 0≤v := pairingNonneg rho B hrho
  have hw : w^2≤u*v := pairingCS rho A B hrho
  have hprod : 0≤Real.sqrt u*Real.sqrt v := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hpsq : (Real.sqrt u*Real.sqrt v)^2=u*v := by rw [mul_pow,Real.sq_sqrt hu,Real.sq_sqrt hv]
  have hw' : w≤Real.sqrt u*Real.sqrt v := by
    by_contra! hbad
    have hlt := mul_self_lt_mul_self hprod hbad
    nlinarith only [hlt,hpsq,hw]
  have he : pairing rho (A+B) (A+B)=u+2*w+v := by
    rw [pairingAddLeft rho A B (A+B) hrho.isHermitian,pairingAddRight,pairingAddRight,
      pairingSymm rho B A hrho.isHermitian]
    dsimp [u,v,w]
    ring
  have hs : u+2*w+v≤(Real.sqrt u+Real.sqrt v)^2 := by
    nlinarith only [hw',Real.sq_sqrt hu,Real.sq_sqrt hv]
  have hAB : (A+B).IsHermitian := hA.add hB
  have hh : pairing rho (A+B) (A+B)≤(Real.sqrt u+Real.sqrt v)^2 := he.le.trans hs
  simpa only [u,v,pairing,hA.eq,hB.eq,hAB.eq] using hh

theorem bufferedEnergyBounds (K : J → Mat Y X) (rho Pg : Mat X X)
    (A : Mat X X) (B H C : Mat Y Y) (a b M e : ℝ)
    (hrho : rho.PosSemidef) (hP : Pg.IsHermitian) (hPP : Pg*Pg=Pg)
    (hB : B.PosSemidef) (hH : H.PosSemidef) (hC : C.IsHermitian)
    (hA : A.IsHermitian) (hK : ∀ j, (B*K j : Mat Y X)=K j*A)
    (hZ : ∀ j, (H*K j : Mat Y X)*Pg=0) (hbuf : ∀ j, (C*K j : Mat Y X)=0)
    (hlo : a*energy rho A≤energy (channel K rho) B)
    (hhi : energy (channel K rho) B≤b*energy rho A)
    (hmass : pullback K 1≤(b : ℂ) • (1 : Mat X X))
    (hM : 0≤M) (hb : 0≤b) (he : energy rho (1-Pg)≤e)
    (hbound : H≤(M : ℂ) • (1 : Mat Y Y))
    (hbound2 : H*H≤((M^2 : ℝ) : ℂ) • (1 : Mat Y Y)) :
    let sigma := channel K rho
    let T := B+H+C
    a*energy rho A≤energy sigma T ∧
    energy sigma T≤b*energy rho A+(M*b)*e ∧
    energy sigma (T*T)≤
      (Real.sqrt (b*energy rho (A*A))+Real.sqrt ((M^2*b)*e))^2 := by
  dsimp only
  let sigma := channel K rho
  have hs := channelPSD K rho hrho
  obtain ⟨hCL,hCR⟩ := channelKilled K rho C hrho.isHermitian hC hbuf
  have hfirst : energy sigma (B+H+C)=energy sigma B+energy sigma H := by
    rw [energyAdd,energyAdd,killedEnergy sigma C hCR,add_zero]
  have hbnd := LTI.Kraus.boundaryEnergyUpper K rho Pg H hrho hP hPP hH.isHermitian hZ M b hM hbound hmass
  have hsq := LTI.Kraus.boundarySquareEnergyUpper K rho Pg H hrho hP hPP hH.isHermitian hZ M b hbound2 hmass
  have hint := LTI.Kraus.interiorSquareUpper K rho A B hrho hA hB.isHermitian hK b hmass
  have hb1 : energy sigma H≤(M*b)*e := hbnd.trans (mul_le_mul_of_nonneg_left he (mul_nonneg hM hb))
  have hb2 : energy sigma (H*H)≤(M^2*b)*e := hsq.trans (mul_le_mul_of_nonneg_left he (mul_nonneg (sq_nonneg M) hb))
  refine ⟨?_,?_,?_⟩
  · change a*energy rho A≤energy sigma (B+H+C)
    rw [hfirst]
    linarith only [hlo,energyNonneg sigma H hs hH]
  · change energy sigma (B+H+C)≤b*energy rho A+(M*b)*e
    rw [hfirst]
    linarith only [hhi,hb1]
  · change energy sigma ((B+H+C)*(B+H+C))≤_
    rw [killedSquare sigma (B+H) C hCL hCR]
    have hh := squareTriangle sigma B H hs hB.isHermitian hH.isHermitian
    refine hh.trans ?_
    have hsum := add_le_add (Real.sqrt_le_sqrt hint) (Real.sqrt_le_sqrt hb2)
    have hnn : 0≤Real.sqrt (energy sigma (B*B))+Real.sqrt (energy sigma (H*H)) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    simpa only [pow_two] using mul_self_le_mul_self hnn hsum
end LTI.SewingEnergyAssembly

#print axioms LTI.SewingEnergyAssembly.pullbackGram
#print axioms LTI.SewingEnergyAssembly.gramEnergyBounds
#print axioms LTI.SewingEnergyAssembly.interiorAdjoint
#print axioms LTI.SewingEnergyAssembly.interiorMul
#print axioms LTI.SewingEnergyAssembly.exteriorFirstMoments
#print axioms LTI.SewingEnergyAssembly.energyAdd
#print axioms LTI.SewingEnergyAssembly.channelKilled
#print axioms LTI.SewingEnergyAssembly.killedEnergy
#print axioms LTI.SewingEnergyAssembly.killedSquare
#print axioms LTI.SewingEnergyAssembly.squareTriangle
#print axioms LTI.SewingEnergyAssembly.bufferedEnergyBounds
