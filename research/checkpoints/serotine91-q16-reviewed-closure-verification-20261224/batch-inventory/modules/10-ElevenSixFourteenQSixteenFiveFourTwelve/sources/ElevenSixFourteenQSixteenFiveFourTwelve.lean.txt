import P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveTwoExclusion
import P196.Direct196Nongrowth.Q1127161716FourTailStep

/-! Actual Q11=4 continuation after the Q16 five-exit. Entire predecessor statement and full generic coefficient-four profile retained. Source-only until original native verification. -/
namespace P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveFourTwelve
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem next_agrees
    (n : Nat) (e d : Nat → Nat) (W L : Nat)
    (he : Canonical n e W) (hd : Canonical (step n) d L) :
    nextWidth (columnSum e W) W = L ∧
      ∀ i, i < L → nextColumns (columnSum e W) W i = columnSum d L i := by
  let q := columnSum e W
  obtain ⟨f,hf,hrep⟩ := representation_next n e q W he (fun _ _ => rfl)
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step n) f d (nextWidth q W) L hf hd
  refine ⟨hw,?_⟩
  intro i hi
  exact (hrep i (by omega)).symm.trans (hcols i (by omega))

private theorem back_equation (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hi : i < N) :
    carry q (N-i) = (q i + carry q (N-(i+1))) / 10 := by
  have h := (folded_carry_transition q N i hi hq.2.2.2.1).2
  have he : N-1-i = N-(i+1) := by omega
  simpa only [he] using h

private theorem growth_identity (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hg : carry q N = 1)
    (hi0 : 0 < i) (hi : i < N) :
    nextColumns q N i + 10 * carry q (N-(i-1)) =
      output q i + q (i-1) + carry q (N-i) := by
  have he := next_column_overflow_interior q N i hi0 hi hq.2.2.2.1 hg
  have hc := column_equation q i
  have hind : N-i+1 = N-(i-1) := by omega
  rw [hind] at he
  omega



private theorem incoming_twelve_lower_five
    (a e : Nat → Nat) (A E u12 : Nat)
    (ha : Admissible A a) (he : Admissible E e)
    (hA : 12 < A) (hE : 12 < E)
    (hag : carry a A = 1) (heg : carry e E = 1)
    (hae12 : nextColumns a A 12 = e 12)
    (heu12 : nextColumns e E 12 = u12)
    (ha11 : a 11 = 14) (hab11 : carry a (A-11) = 1)
    (he11 : e 11 = 4) (hel12 : carry e 12 = 0)
    (heb11 : carry e (E-11) = 0) : 5 ≤ u12 := by
  have hABalance := growth_identity a A 12 ha hag (by decide) hA
  change nextColumns a A 12+10*carry a (A-11) =
    output a 12+a 11+carry a (A-12) at hABalance
  rw [hae12,ha11,hab11] at hABalance
  have heLower : 4 ≤ e 12 := by omega
  have hEBalance := growth_identity e E 12 he heg (by decide) hE
  change nextColumns e E 12+10*carry e (E-11) =
    output e 12+e 11+carry e (E-12) at hEBalance
  rw [heu12,he11,heb11] at hEBalance
  by_cases hFive : 5 ≤ u12
  · exact hFive
  · have hOutputZero : output e 12 = 0 := by omega
    have hBackZero : carry e (E-12) = 0 := by omega
    have hReflection := back_equation e E 12 he hE
    change carry e (E-12) = (e 12+carry e (E-13))/10 at hReflection
    rw [hBackZero] at hReflection
    have hColumn := column_equation e 12
    rw [hOutputZero,hel12] at hColumn
    omega



private theorem four_branch_twelve_scalar
    (x a b q eta theta phi : Nat)
    (hEta : eta ≤ 1) (hTheta : theta ≤ 1) (hPhi : phi ≤ 1)
    (hLower : 5 ≤ x)
    (hUB : 0 = (x+eta)/10)
    (hT : a = (x+1)%10+(x+eta)%10)
    (hTB : 1 = (a+theta)/10)
    (hR : b = a%10+(a+theta)%10)
    (hRB : 0 = (b+phi)/10)
    (hQ : q = b%10+(b+phi)%10)
    (hCover : q=5 ∨ q=6 ∨ q=7 ∨ q=9 ∨ q=14 ∨ q=15 ∨ q=16) :
    (x=5 ∨ x=6) ∧
    (x=5 →
      a=11+eta ∧ b=2+2*eta+theta ∧ q=4+4*eta+2*theta+phi ∧
      ((eta=0 ∧ ((theta=0 ∧ phi=1 ∧ q=5) ∨
                  (theta=1 ∧ q=6+phi ∧ (q=6 ∨ q=7)))) ∨
       (eta=1 ∧ theta=0 ∧ phi=1 ∧ a=12 ∧ b=4 ∧ q=9))) ∧
    (x=6 →
      a=13+eta ∧ b=6+2*eta+theta ∧ q=12+4*eta+2*theta+phi ∧
      ((eta=0 ∧ theta=1 ∧ q=14+phi ∧ (q=14 ∨ q=15)) ∨
       (eta=1 ∧ theta=0 ∧ phi=0 ∧ a=14 ∧ b=8 ∧ q=16))) := by
  have hxRight : x+eta < 10 := by omega
  have hbRight : b+phi < 10 := by omega
  have hbSmall : b < 10 := by omega
  have hQLinear : q = 2*b+phi := by
    rw [Nat.mod_eq_of_lt hbSmall,Nat.mod_eq_of_lt hbRight] at hQ
    omega
  have hxNotNine : x ≠ 9 := by
    intro hNine
    have hEtaZero : eta=0 := by omega
    have haNine : a=9 := by
      rw [hNine,hEtaZero] at hT
      omega
    have hThetaOne : theta=1 := by omega
    have hbNine : b=9 := by
      rw [haNine,hThetaOne] at hR
      omega
    have hPhiZero : phi=0 := by omega
    have hQ18 : q=18 := by omega
    omega
  have hxLeft : x+1 < 10 := by omega
  have hALinear : a = 2*x+1+eta := by
    rw [Nat.mod_eq_of_lt hxLeft,Nat.mod_eq_of_lt hxRight] at hT
    omega
  have haLower : 10 ≤ a := by omega
  have haUpper : a+theta < 20 := by omega
  have hBLinear : b+20 = 2*a+theta := by omega
  have hxCases : x=5 ∨ x=6 := by omega
  refine ⟨hxCases,?_,?_⟩
  · intro hxFive
    have ha : a=11+eta := by omega
    have hb : b=2+2*eta+theta := by omega
    have hq : q=4+4*eta+2*theta+phi := by omega
    refine ⟨ha,hb,hq,?_⟩
    have heCases : eta=0 ∨ eta=1 := by omega
    rcases heCases with heZero | heOne
    · left
      refine ⟨heZero,?_⟩
      have htCases : theta=0 ∨ theta=1 := by omega
      rcases htCases with htZero | htOne
      · exact Or.inl ⟨htZero,by omega,by omega⟩
      · exact Or.inr ⟨htOne,by omega,by omega⟩
    · exact Or.inr ⟨heOne,by omega,by omega,by omega,by omega,by omega⟩
  · intro hxSix
    have ha : a=13+eta := by omega
    have hb : b=6+2*eta+theta := by omega
    have hq : q=12+4*eta+2*theta+phi := by omega
    refine ⟨ha,hb,hq,?_⟩
    have heCases : eta=0 ∨ eta=1 := by omega
    rcases heCases with heZero | heOne
    · exact Or.inl ⟨heZero,by omega,by omega,by omega⟩
    · exact Or.inr ⟨heOne,by omega,by omega,by omega,by omega,by omega⟩



private theorem physical_four_branch_twelve
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hi : 12 < L)
    (hU0 : carry u L = 0)
    (hT0 : carry (nextColumns u L) L = 0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L = 0)
    (hUL : carry u 12 = 1) (hUB : carry u (L-12) = 0)
    (hTL : carry (nextColumns u L) 12 = 0)
    (hTB : carry (nextColumns u L) (L-12) = 1)
    (hRL : carry (nextColumns (nextColumns u L) L) 12 = 0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-12) = 0)
    (hLower : 5 ≤ u 12)
    (hCover :
      let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q 12=5 ∨ Q 12=6 ∨ Q 12=7 ∨ Q 12=9 ∨ Q 12=14 ∨ Q 12=15 ∨ Q 12=16) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    let eta := carry u (L-13)
    let theta := carry T (L-13)
    let phi := carry R (L-13)
    (u 12=5 ∨ u 12=6) ∧
    (u 12=5 →
      T 12=11+eta ∧ R 12=2+2*eta+theta ∧ Q 12=4+4*eta+2*theta+phi ∧
      ((eta=0 ∧ ((theta=0 ∧ phi=1 ∧ Q 12=5) ∨
                  (theta=1 ∧ Q 12=6+phi ∧ (Q 12=6 ∨ Q 12=7)))) ∨
       (eta=1 ∧ theta=0 ∧ phi=1 ∧ T 12=12 ∧ R 12=4 ∧ Q 12=9))) ∧
    (u 12=6 →
      T 12=13+eta ∧ R 12=6+2*eta+theta ∧ Q 12=12+4*eta+2*theta+phi ∧
      ((eta=0 ∧ theta=1 ∧ Q 12=14+phi ∧ (Q 12=14 ∨ Q 12=15)) ∨
       (eta=1 ∧ theta=0 ∧ phi=0 ∧ T 12=14 ∧ R 12=8 ∧ Q 12=16))) := by

  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hTNG : carry T L = 0 := hT0
  have hRNG : carry R L = 0 := hR0
  have hTLow : carry T 12 = 0 := hTL
  have hTBack : carry T (L-12) = 1 := hTB
  have hRLow : carry R 12 = 0 := hRL
  have hRBack : carry R (L-12) = 0 := hRB
  have hTAdm : Admissible L T := by
    simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa [nextWidth,hTNG] using NormalizationBridge.admissible_next T L hTAdm
  have hEta := carry_bounded u L hu.2.2.1 (L-13) (Nat.sub_le L 13)
  have hTheta := carry_bounded T L hTAdm.2.2.1 (L-13) (Nat.sub_le L 13)
  have hPhi := carry_bounded R L hRAdm.2.2.1 (L-13) (Nat.sub_le L 13)
  have hUBalance := back_equation u L 12 hu hi
  have hTBalance := back_equation T L 12 hTAdm hi
  have hRBalance := back_equation R L 12 hRAdm hi
  rw [hUB] at hUBalance
  rw [hTBack] at hTBalance
  rw [hRBack] at hRBalance
  have hind : L-1-12 = L-13 := by omega
  have hTFormula := folded_emission_no_overflow u L 12 hi hu.2.2.2.1 hU0
  rw [hind] at hTFormula
  change T 12 = (u 12+carry u 12)%10+(u 12+carry u (L-13))%10 at hTFormula
  rw [hUL] at hTFormula
  have hRFormula := folded_emission_no_overflow T L 12 hi hTAdm.2.2.2.1 hTNG
  rw [hind] at hRFormula
  change R 12 = (T 12+carry T 12)%10+(T 12+carry T (L-13))%10 at hRFormula
  rw [hTLow,Nat.add_zero] at hRFormula
  have hQFormula := folded_emission_no_overflow R L 12 hi hRAdm.2.2.2.1 hRNG
  rw [hind] at hQFormula
  change Q 12 = (R 12+carry R 12)%10+(R 12+carry R (L-13))%10 at hQFormula
  rw [hRLow,Nat.add_zero] at hQFormula
  exact four_branch_twelve_scalar (u 12) (T 12) (R 12) (Q 12)
    (carry u (L-13)) (carry T (L-13)) (carry R (L-13))
    hEta hTheta hPhi hLower hUBalance hTFormula hTBalance hRFormula
    hRBalance hQFormula hCover


private theorem canonical_incoming_twelve_lower_five
    (t : Nat) (f a e d : Nat → Nat) (F A E L : Nat)
    (hf : Canonical (orbit 196 (t-3)) f F)
    (ha : Canonical (orbit 196 (t-2)) a A)
    (he : Canonical (orbit 196 (t-1)) e E)
    (hd : Canonical (orbit 196 t) d L) (hL : 21 ≤ L)
    (hp : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5] = [1,7,15,11,6,14])
    (hU6 : columnSum d L 6 = 9) (hU7 : columnSum d L 7 = 9)
    (hU8 : columnSum d L 8 = 9) (hU9 : columnSum d L 9 = 9)
    (hU10 : columnSum d L 10 = 5) (hU11 : columnSum d L 11 = 10)
    (hA11 : columnSum a A 11 = 14)
    (hE11 : columnSum e E 11 = 4) :
    5 ≤ columnSum d L 12 := by

  have hIncoming := ElevenSixFourteenIncomingFiveExit.actual196_same_predecessors_five_exit
    t f a e d F A E L hf ha he hd (by omega) hp hU6 hU7 hU8 hU9
  have hExit := hIncoming.2 hU10
  obtain ⟨_hF12,_ha9,_hf8,_hf9,_hf10,_ha10,_he10,_hfLow10,_hfLow11,
    _hfBack10,_hfBack11,_haLow10,_haLow11,_haBack10,hAB11,
    _heLow10,hEL11,_he11,_hf11Bound,_ha11,_hu11,_hLower,_hUpper,hCond⟩ := hExit
  obtain ⟨_heSmall,_hfSmall,hEB11,_huRelation,_heLower⟩ := hCond (by omega)
  have hEL12 : carry (columnSum e E) 12 = 0 := by
    change (columnSum e E 11+carry (columnSum e E) 11)/10 = 0
    rw [hE11,hEL11]
  have hcurrent5 := congrArg (fun w : List Nat => w.take 5) hp
  change [columnSum d L 0,columnSum d L 1,columnSum d L 2,
    columnSum d L 3,columnSum d L 4] = [1,7,15,11,6] at hcurrent5
  have hthree := ActualElevenFifthThirdGrowth.actual196_three_incoming_growths
    t f a e d F A E L 6 hf ha he hd (by omega) (by decide) (by decide) hcurrent5
  obtain ⟨hbase,_hap,_hF,_hf0,_hfg,_hAF,_hLF,_hpairs⟩ := hthree
  unfold ElevenFifthSamePredecessors.FifthHistory at hbase
  obtain ⟨_hA5,_hE6,hEA,hLE,hHistory,_hep,hag,_hel5,_heb4,_hacases⟩ := hbase
  have heg : carry (columnSum e E) E = 1 := hHistory.2.2.1
  obtain ⟨z,N,hz,_hlo,hhi⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have hLN : L = N := (DecimalPrefixObstruction.canonical_columns_agree
    (orbit 196 t) d z L N hd hz).1
  have ht2 : 2 ≤ t := by omega
  have hstepAE : step (orbit 196 (t-2)) = orbit 196 (t-1) := by
    change orbit 196 (t-2+1) = orbit 196 (t-1)
    have hi : t-2+1 = t-1 := by omega
    rw [hi]
  have hstepED : step (orbit 196 (t-1)) = orbit 196 t := by
    change orbit 196 (t-1+1) = orbit 196 t
    have hi : t-1+1 = t := by omega
    rw [hi]
  have heStep : Canonical (step (orbit 196 (t-2))) e E := by
    rw [hstepAE]
    exact he
  have hdStep : Canonical (step (orbit 196 (t-1))) d L := by
    rw [hstepED]
    exact hd
  have hae := (next_agrees (orbit 196 (t-2)) a e A E ha heStep).2
  have hed := (next_agrees (orbit 196 (t-1)) e d E L he hdStep).2
  have haAdm := NormalizationBridge.canonical_admissible (orbit 196 (t-2)) a A ha
  have heAdm := NormalizationBridge.canonical_admissible (orbit 196 (t-1)) e E he
  have hAroom : 12 < A := by omega
  have hEroom : 12 < E := by omega
  exact incoming_twelve_lower_five (columnSum a A) (columnSum e E) A E
    (columnSum d L 12) haAdm heAdm hAroom hEroom hag heg
    (hae 12 (by omega)) (hed 12 (by omega)) hA11 hAB11 hE11 hEL12 hEB11


theorem actual196_q_sixteen_five_four_twelve
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (hp : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = [1,7,15,11,6,14])
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (nextColumns (columnSum d L) L) L = 0)
    (hcR : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L = 1)
    (hcS : carry (nextColumns (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L) (L+1) = 0)
    (hcZ : carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L) (L+1)) (L+1) = 0)
    (hpal : Palindrome (orbit 196 (t+7))) :
    (
(
    (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    let eta := carry u (L-11)
    let theta := carry T (L-11)
    let phi := carry R (L-11)
    (
    ((((10 ≤ L ∧ (Q 5 = 15 ∨ Q 5 = 16 ∨ Q 5 = 17) ∧
    (u 6 = 1 ∨ u 6 = 2 ∨ u 6 = 3 ∨ u 6 = 9) ∧
    (Q 5 = 16 →
      u 6 = 9 ∧ carry u (L-7) = 0 ∧ T 6 = 9 ∧
      carry T (L-7) = 1 ∧ R 6 = 9 ∧ carry R (L-7) = 0) ∧
    (Q 5 = 17 →
      u 6 = 9 ∧ carry u (L-7) = 0 ∧ T 6 = 9 ∧
      carry T (L-7) = 1 ∧ R 6 = 9 ∧ carry R (L-7) = 1)) ∧
    (Q 5 = 16 ∨ Q 5 = 17 →
      11 ≤ L ∧ u 7 = 9 ∧ T 7 = 9 ∧ R 7 = 9 ∧
      carry u (L-8) = 0 ∧ carry T (L-8) = 1 ∧
      carry R (L-8) = Q 5 - 16 ∧
      carry u 8 = 1 ∧ carry T 8 = 0)) ∧
    (Q 5 = 16 ∨ Q 5 = 17 →
      12 ≤ L ∧ u 8 = 9 ∧ T 8 = 9 ∧ R 8 = 9 ∧
      carry u (L-9) = 0 ∧ carry T (L-9) = 1 ∧
      carry R (L-9) = Q 5 - 16 ∧
      carry u 9 = 1 ∧ carry T 9 = 0)) ∧
    (Q 5 = 16 ∨ Q 5 = 17 →
      16 ≤ L ∧ u 9 = 9 ∧ T 9 = 9 ∧ R 9 = 9 ∧
      carry u (L-10) = 0 ∧ carry T (L-10) = 1 ∧
      carry R (L-10) = Q 5 - 16 ∧
      carry u 10 = 1 ∧ carry T 10 = 0)) ∧
    (Q 5 = 16 ∨ Q 5 = 17 →
      18 ≤ L ∧ (eta ≤ 1 ∧ theta ≤ 1 ∧ phi ≤ 1 ∧
    (u 10 = 4 ∨ u 10 = 5 ∨ u 10 = 9) ∧
    (u 10 = 9 →
      eta = 0 ∧ T 10 = 9 ∧ theta = 1 ∧ R 10 = 9 ∧
      carry R (L-10) = phi ∧ carry u 11 = 1 ∧ carry T 11 = 0) ∧
    (u 10 = 4 → eta = 0 →
      T 10 = 9 ∧ R 10 = 9 ∧ theta = 1 ∧ carry R (L-10) = phi ∧
      carry u 11 = 0 ∧ carry T 11 = 0) ∧
    (u 10 = 4 → eta = 1 →
      T 10 = 10 ∧ R 10 = theta ∧ carry R (L-10) = 0 ∧
      carry u 11 = 0 ∧ carry T 11 = 1) ∧
    (u 10 = 5 →
      T 10 = 11+eta ∧ R 10 = 2+2*eta+theta ∧ R 10 ≤ 5 ∧
      carry R (L-10) = 0 ∧ carry u 11 = 0 ∧ carry T 11 = 1)) ∧
      carry R (L-10) = Q 5 - 16 ∧
      (u 10 = 5 → Q 5 = 16) ∧
      (u 10 = 4 → eta = 1 → Q 5 = 16) ∧
      (Q 5 = 17 →
        eta = 0 ∧ theta = 1 ∧ phi = 1 ∧ T 10 = 9 ∧ R 10 = 9 ∧
        carry T 11 = 0 ∧
        ((u 10 = 4 ∧ carry u 11 = 0) ∨ (u 10 = 9 ∧ carry u 11 = 1))))
    ) ∧
    (Q 5 = 16 ∨ Q 5 = 17 → 21 ≤ L ∧ (Q 5 = 17 → 23 ≤ L)) ∧
    (Q 5 = 16 →
      let S := nextColumns Q L
      let Z := nextColumns S (L+1)
      let W := nextColumns Z (L+1)
      (
    W 0 = 9 ∧ (∀ i, i < L+1 → W i ≤ 9) ∧
      carry Q (L-6) = 0 ∧ carry S (L+1-7) = 1 ∧ carry Z (L+1-7) = 0 ∧
      carry Q (L-10) = 0 ∧ carry S (L+1-10) = 1 ∧ carry Z (L+1-10) = 0 ∧
      (Q 10 = 0 ∨ Q 10 = 1 ∨ Q 10 = 2 ∨ Q 10 = 4 ∨ Q 10 = 9) ∧
      (Q 10 = 2 → carry S (L+1-11) = 0 ∧ carry Z (L+1-11) = 0) ∧
      (Q 10 = 4 → carry S (L+1-11) = 1 ∧ carry Z (L+1-11) = 0) ∧
      (Q 10 = 9 → carry Q (L-11) = 0 ∧ carry S (L+1-11) = 1 ∧
        carry Z (L+1-11) = 0 ∧ S 10 = 9 ∧ Z 10 = 9 ∧ W 10 = 9 ∧
        carry Q 11 = 1 ∧ carry S 11 = 0 ∧ carry Z 11 = 1)
      ) ∧
      1 ≤ Q 10 ∧ (Q 10 = 1 ∨ Q 10 = 2 ∨ Q 10 = 4 ∨ Q 10 = 9) ∧
      (u 10 = 9 → Q 10 = 9) ∧
      (u 10 = 4 → eta = 0 → Q 10 = 9) ∧
      (u 10 = 4 → eta = 1 →
        Q 10 = 1+2*theta+phi ∧ (Q 10 = 1 ∨ Q 10 = 2 ∨ Q 10 = 4)) ∧
      (u 10 = 5 →
        Q 10 = 9 ∧ T 10 = 12 ∧ R 10 = 4 ∧
        eta = 1 ∧ theta = 0 ∧ phi = 0 ∧ carry R 11 = 0))
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5 = 16 → u 10 = 5 →
    let S := nextColumns Q L
    let Z := nextColumns S (L+1)
    let W := nextColumns Z (L+1)
    let eta := carry u (L-12)
    let theta := carry T (L-12)
    let phi := carry R (L-12)
    (
    (Q 11 = 0 ∨ Q 11 = 1 ∨ Q 11 = 2 ∨ Q 11 = 4 ∨ Q 11 = 9) ∧
    (Q 11 = 2 → carry S (L+1-(11+1)) = 0 ∧ carry Z (L+1-(11+1)) = 0) ∧
    (Q 11 = 4 → carry S (L+1-(11+1)) = 1 ∧ carry Z (L+1-(11+1)) = 0) ∧
    (Q 11 = 9 → carry Q (L-(11+1)) = 0 ∧ carry S (L+1-(11+1)) = 1 ∧
      carry Z (L+1-(11+1)) = 0 ∧ S 11 = 9 ∧ Z 11 = 9 ∧ W 11 = 9 ∧
      carry Q (11+1) = 1 ∧ carry S (11+1) = 0 ∧ carry Z (11+1) = 1)
    ) ∧ (
    u 11 = 10 ∧ (Q 11 = 2 ∨ Q 11 = 4 ∨ Q 11 = 9) ∧
    carry u 12 = 1 ∧ carry T 12 = 0 ∧ carry R 12 = 0 ∧
    ((eta = 0 ∧ T 11 = 0 ∧ phi = 0 ∧ R 11 = 1+theta ∧
        Q 11 = 2+2*theta ∧ (Q 11 = 2 ∨ Q 11 = 4)) ∨
     (eta = 1 ∧ theta = 1 ∧ phi = 1 ∧ T 11 = 1 ∧ R 11 = 4 ∧ Q 11 = 9))
    ) ∧
    (∀ (f a e : Nat → Nat) (F A E : Nat),
      Canonical (orbit 196 (t-3)) f F →
      Canonical (orbit 196 (t-2)) a A →
      Canonical (orbit 196 (t-1)) e E →
      columnSum f F 11 = 4 ∧ columnSum a A 11 = 14 ∧ columnSum e E 11 = 4)
    )
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5 = 16 → u 10 = 5 → Q 11 = 4 ∨ Q 11 = 9)
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5 = 16 → u 10 = 5 → Q 11 = 4 →
    let S := nextColumns Q L
    let Z := nextColumns S (L+1)
    let W := nextColumns Z (L+1)
    let eta := carry u (L-13)
    let theta := carry T (L-13)
    let phi := carry R (L-13)
    (
    (u 12=5 ∨ u 12=6) ∧
    (u 12=5 →
      T 12=11+eta ∧ R 12=2+2*eta+theta ∧ Q 12=4+4*eta+2*theta+phi ∧
      ((eta=0 ∧ ((theta=0 ∧ phi=1 ∧ Q 12=5) ∨
                  (theta=1 ∧ Q 12=6+phi ∧ (Q 12=6 ∨ Q 12=7)))) ∨
       (eta=1 ∧ theta=0 ∧ phi=1 ∧ T 12=12 ∧ R 12=4 ∧ Q 12=9))) ∧
    (u 12=6 →
      T 12=13+eta ∧ R 12=6+2*eta+theta ∧ Q 12=12+4*eta+2*theta+phi ∧
      ((eta=0 ∧ theta=1 ∧ Q 12=14+phi ∧ (Q 12=14 ∨ Q 12=15)) ∨
       (eta=1 ∧ theta=0 ∧ phi=0 ∧ T 12=14 ∧ R 12=8 ∧ Q 12=16)))
    ) ∧ (
    (Q 12=5 ∨ Q 12=6 ∨ Q 12=7 ∨ Q 12=9 ∨ Q 12=14 ∨ Q 12=15 ∨ Q 12=16) ∧
    (S 12=9 ∨ S 12=10 ∨ S 12=11 ∨ S 12=14) ∧ carry S (12+1)=1 ∧
    (Q 12=5 ∨ Q 12=14 → S 12=9 ∧ carry S (L+1-(12+1))=1 ∧
      Z 12=0 ∧ W 12=1+carry Z (L+1-(12+1)) ∧ carry Z (12+1)=0) ∧
    (Q 12=6 ∨ Q 12=15 → S 12=10 ∧ Z 12=1+carry S (L+1-(12+1)) ∧
      W 12=3+2*carry S (L+1-(12+1))+carry Z (L+1-(12+1)) ∧
      carry Z (12+1)=0) ∧
    (Q 12=7 ∨ Q 12=16 → S 12=11 ∧ Z 12=3+carry S (L+1-(12+1)) ∧
      W 12=7+2*carry S (L+1-(12+1))+carry Z (L+1-(12+1)) ∧
      carry S (L+1-(12+1))+carry Z (L+1-(12+1))≤1 ∧ carry Z (12+1)=0) ∧
    (Q 12=9 → carry Q (L-(12+1))=1 ∧ carry Q (L-12)=1 ∧
      carry Q (12+1)=0 ∧ S 12=14 ∧ carry S (L+1-(12+1))=0 ∧
      carry Z (L+1-(12+1))=0 ∧ Z 12=9 ∧ W 12=9 ∧ carry Z (12+1)=1)
    )
    ) := by
  have hparent := ElevenSixFourteenQSixteenFiveTwoExclusion.actual196_q_sixteen_five_excludes_two
    t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal
  let u := columnSum d L
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  change carry u L = 0 at hcU
  change carry T L = 0 at hcT
  change carry R L = 0 at hcR
  change carry Q L = 1 at hcQ
  refine ⟨hparent,?_⟩
  dsimp only
  intro h16 hU10 hQ11
  change Q 5 = 16 at h16
  change u 10 = 5 at hU10
  change Q 11 = 4 at hQ11
  let S := nextColumns Q L
  let Z := nextColumns S (L+1)
  change carry S (L+1) = 0 at hcS
  change carry Z (L+1) = 0 at hcZ
  let W := nextColumns Z (L+1)
  have hNext := hparent.1.2 h16 hU10
  obtain ⟨hU11,_hQCases,hUL12,hTL12,hRL12,hProfile⟩ := hNext.2.1
  have hBacks :
      carry u (L-12) = 0 ∧ carry T (L-12) = 1 ∧ carry R (L-12) = 0 := by
    rcases hProfile with hz | hone
    · have hQEq : Q 11 = 2+2*carry T (L-12) := hz.2.2.2.2.1
      have hThetaOne : carry T (L-12) = 1 := by omega
      exact ⟨hz.1,hThetaOne,hz.2.2.1⟩
    · have hQNine : Q 11 = 9 := hone.2.2.2.2.2
      omega
  have hAttachment := hparent.1.1
  have hFuture := hAttachment.1
  have hhigh : Q 5 = 16 ∨ Q 5 = 17 := Or.inl h16
  have hL21 : 21 ≤ L := (hAttachment.2.1 hhigh).1
  have hU6 : u 6 = 9 := (hFuture.1.1.1.1.2.2.2.1 h16).1
  have hU7 : u 7 = 9 := (hFuture.1.1.1.2 hhigh).2.1
  have hU8 : u 8 = 9 := (hFuture.1.1.2 hhigh).2.1
  have hU9 : u 9 = 9 := (hFuture.1.2 hhigh).2.1
  obtain ⟨f,F,hf⟩ := canonical_exists (orbit 196 (t-3))
    (orbit_positive 196 (by decide) (t-3))
  obtain ⟨a,A,ha⟩ := canonical_exists (orbit 196 (t-2))
    (orbit_positive 196 (by decide) (t-2))
  obtain ⟨e,E,he⟩ := canonical_exists (orbit 196 (t-1))
    (orbit_positive 196 (by decide) (t-1))
  have hIncomingColumns := hNext.2.2 f a e F A E hf ha he
  have hLower : 5 ≤ u 12 := canonical_incoming_twelve_lower_five
    t f a e d F A E L hf ha he hd hL21 hp hU6 hU7 hU8 hU9
    hU10 hU11 hIncomingColumns.2.1 hIncomingColumns.2.2
  have hAttach := hAttachment.2.2 h16
  obtain ⟨hGeneric,_hPos,_hQ10Cases,_hNineU,_hFour0,_hFour1,hFive⟩ := hAttach
  have hQ10 : Q 10 = 9 := (hFive hU10).1
  obtain ⟨_hW0,hSmall,_hQB6,_hSB7,_hZB7,hQB10,_hSB10,_hZB10,
    _hCases10,_hTwo10,_hFour10,hNine10⟩ := hGeneric
  obtain ⟨hQB11,_hSB11,_hZB11,_hS10,_hZ10,_hW10,hQL11,hSL11,hZL11⟩ :=
    hNine10 hQ10
  change carry Q (L-10) = 0 at hQB10
  change carry Q (L-11) = 0 at hQB11
  change carry Q 11 = 1 at hQL11
  change carry S 11 = 0 at hSL11
  change carry Z 11 = 1 at hZL11
  have hStep11 := hNext.1
  have hNextBacks : carry S (L+1-12) = 1 ∧ carry Z (L+1-12) = 0 :=
    hStep11.2.2.1 hQ11
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hd
  have wU : nextWidth u L = L := by simp [nextWidth,hcU]
  have wT : nextWidth T L = L := by simp [nextWidth,hcT]
  have wR : nextWidth R L = L := by simp [nextWidth,hcR]
  have wQ : nextWidth Q L = L+1 := by simp [nextWidth,hcQ]
  have hTAdm : Admissible L T := by
    simpa only [wU] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa only [wT] using NormalizationBridge.admissible_next T L hTAdm
  have hQAdm : Admissible L Q := by
    simpa only [wR] using NormalizationBridge.admissible_next R L hRAdm
  have hSAdm : Admissible (L+1) S := by
    simpa only [wQ] using NormalizationBridge.admissible_next Q L hQAdm
  have hOutput11 : output Q 11 = 5 := by
    change (Q 11+carry Q 11)%10 = 5
    rw [hQ11,hQL11]
  have hGrowth := growth_identity Q L 11 hQAdm hcQ (by decide) (by omega)
  change S 11+10*carry Q (L-10) =
    output Q 11+Q 10+carry Q (L-11) at hGrowth
  rw [hQB10,hOutput11,hQ10,hQB11] at hGrowth
  have hS11 : S 11 = 14 := by omega
  have hQL12 : carry Q 12 = 0 := by
    change (Q 11+carry Q 11)/10 = 0
    rw [hQ11,hQL11]
  have hSL12 : carry S 12 = 1 := by
    change (S 11+carry S 11)/10 = 1
    rw [hS11,hSL11]
  have hSNG : carry S (L+1) = 0 := hcS
  have hZFormula := folded_emission_no_overflow S (L+1) 11
    (by omega) hSAdm.2.2.2.1 hSNG
  have hind : L+1-1-11 = L+1-12 := by omega
  rw [hind] at hZFormula
  change Z 11 = (S 11+carry S 11)%10+
    (S 11+carry S (L+1-12))%10 at hZFormula
  rw [hS11,hSL11,hNextBacks.1] at hZFormula
  have hZ11 : Z 11 = 9 := by omega
  have hZL12 : carry Z 12 = 1 := by
    change (Z 11+carry Z 11)/10 = 1
    rw [hZ11,hZL11]
  have hSmall12 : W 12 ≤ 9 := hSmall 12 (by omega)
  have hStep := Q1127161716FourTailStep.growth_two_nongrowths_four_tail_step
    Q L 12 hQAdm (by decide) (by omega) hcQ hcS hcZ
    hQ11 hQL12 hQB11 hSL12 hNextBacks.1 hZL12 hNextBacks.2 hSmall12
  have hActual := physical_four_branch_twelve u L hu (by omega) hcU hcT hcR
    hUL12 hBacks.1 hTL12 hBacks.2.1 hRL12 hBacks.2.2 hLower hStep.1
  exact ⟨hActual,hStep⟩

#print axioms actual196_q_sixteen_five_four_twelve

end P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveFourTwelve
