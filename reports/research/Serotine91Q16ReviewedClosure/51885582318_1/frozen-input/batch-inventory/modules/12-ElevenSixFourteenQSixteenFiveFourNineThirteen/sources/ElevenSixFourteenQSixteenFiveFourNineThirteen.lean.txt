import P196.Direct196Nongrowth.ElevenSixFourteenIncomingFiveFourThirteen
import P196.Direct196Nongrowth.Q1127161716MirroredNineTailStep

/-! Actual Q11four/Q12nine continuation with a first mirrored exit.
Entire SAME predecessor statement and full mirrored point profile retained.
Source-only until original strict compilation, replay and audit. -/
namespace P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveFourNineThirteen
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem back_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) :
    carry q (L-i) = (q i + carry q (L-(i+1))) / 10 := by
  have he := (folded_carry_transition q L i hi hq.2.2.2.1).2
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using he


private theorem actual_reflected_one_small_inlet
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i < L)
    (hU0 : carry u L = 0)
    (hT0 : carry (nextColumns u L) L = 0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L = 0)
    (hULow : carry u i = 0) (hUBack : carry u (L-i) = 1)
    (hTLow : carry (nextColumns u L) i = 1)
    (hTBack : carry (nextColumns u L) (L-i) = 0)
    (hRLow : carry (nextColumns (nextColumns u L) L) i = 0)
    (hRBack : carry (nextColumns (nextColumns u L) L) (L-i) = 1)
    (hUpper : u i ≤ 10) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    u i=9 ∧ T i=9 ∧ R i=9 ∧ Q i=9 ∧
    carry u (L-(i+1))=1 ∧ carry T (L-(i+1))=0 ∧ carry R (L-(i+1))=1 ∧
    carry u (i+1)=0 ∧ carry T (i+1)=1 ∧ carry R (i+1)=0 := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-(i+1))
  let theta := carry T (L-(i+1))
  let phi := carry R (L-(i+1))
  have hTNG : carry T L = 0 := hT0
  have hRNG : carry R L = 0 := hR0
  have hTL : carry T i = 1 := hTLow
  have hTB : carry T (L-i) = 0 := hTBack
  have hRL : carry R i = 0 := hRLow
  have hRB : carry R (L-i) = 1 := hRBack
  have hTAdm : Admissible L T := by
    simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa [nextWidth,hTNG] using NormalizationBridge.admissible_next T L hTAdm
  have hEta : eta ≤ 1 := carry_bounded u L hu.2.2.1
    (L-(i+1)) (Nat.sub_le L (i+1))
  have hTheta : theta ≤ 1 := carry_bounded T L hTAdm.2.2.1
    (L-(i+1)) (Nat.sub_le L (i+1))
  have hPhi : phi ≤ 1 := carry_bounded R L hRAdm.2.2.1
    (L-(i+1)) (Nat.sub_le L (i+1))
  have hUB := back_equation u L i hu hi
  have hTBq := back_equation T L i hTAdm hi
  have hRBq := back_equation R L i hRAdm hi
  rw [hUBack] at hUB
  rw [hTB] at hTBq
  rw [hRB] at hRBq
  change 1 = (u i+eta)/10 at hUB
  change 0 = (T i+theta)/10 at hTBq
  change 1 = (R i+phi)/10 at hRBq
  have hind : L-1-i = L-(i+1) := by omega
  have hTF := folded_emission_no_overflow u L i hi hu.2.2.2.1 hU0
  have hRF := folded_emission_no_overflow T L i hi hTAdm.2.2.2.1 hTNG
  have hQF := folded_emission_no_overflow R L i hi hRAdm.2.2.2.1 hRNG
  rw [hind] at hTF hRF hQF
  change T i = (u i+carry u i)%10+(u i+eta)%10 at hTF
  change R i = (T i+carry T i)%10+(T i+theta)%10 at hRF
  change Q i = (R i+carry R i)%10+(R i+phi)%10 at hQF
  rw [hULow,Nat.add_zero] at hTF
  rw [hTL] at hRF
  rw [hRL,Nat.add_zero] at hQF
  have hUNine : u i=9 := by
    by_cases hNine : u i=9
    · exact hNine
    · have hTen : u i=10 := by omega
      have hTEta : T i=eta := by
        rw [hTen] at hTF
        omega
      have hTLe : T i≤1 := by omega
      have hRFirst : T i+1<10 := by omega
      have hRSecond : T i+theta<10 := by omega
      rw [Nat.mod_eq_of_lt hRFirst,Nat.mod_eq_of_lt hRSecond] at hRF
      have hRLe : R i≤4 := by omega
      omega
  have hEtaOne : eta=1 := by omega
  have hTNine : T i=9 := by
    rw [hUNine,hEtaOne] at hTF
    omega
  have hThetaZero : theta=0 := by omega
  have hRNine : R i=9 := by
    rw [hTNine,hThetaZero] at hRF
    omega
  have hPhiOne : phi=1 := by omega
  have hQNine : Q i=9 := by
    rw [hRNine,hPhiOne] at hQF
    omega
  have hUNext : carry u (i+1)=0 := by
    change (u i+carry u i)/10=0
    rw [hUNine,hULow]
  have hTNext : carry T (i+1)=1 := by
    change (T i+carry T i)/10=1
    rw [hTNine,hTL]
  have hRNext : carry R (i+1)=0 := by
    change (R i+carry R i)/10=0
    rw [hRNine,hRL]
  exact ⟨hUNine,hTNine,hRNine,hQNine,hEtaOne,hThetaZero,hPhiOne,hUNext,hTNext,hRNext⟩


theorem actual196_q_sixteen_five_four_nine_thirteen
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
    )
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5 = 16 → u 10 = 5 → Q 11 = 4 →
    u 13 ≤ u 12+5 ∧
    (∀ (f a e : Nat → Nat) (F A E : Nat),
      Canonical (orbit 196 (t-3)) f F →
      Canonical (orbit 196 (t-2)) a A →
      Canonical (orbit 196 (t-1)) e E →
    (columnSum e E) 12 = (columnSum d L) 12+5 ∧
    carry (columnSum e E) (E-12) = 1 ∧ carry (columnSum e E) 13 = 1 ∧
    (columnSum d L) 13 ≤ (columnSum d L) 12+5 ∧
    ((columnSum d L) 12 = 5 →
      (((columnSum a A) 12 = 5 ∧ carry (columnSum a A) (A-12) = 0 ∧ carry (columnSum a A) 13 = 0 ∧
        (((columnSum f F) 12 = 1 ∧ carry (columnSum f F) (F-12) = 0 ∧ carry (columnSum f F) 13 = 0) ∨
         ((columnSum f F) 12 = 10 ∧ carry (columnSum f F) (F-12) = 1 ∧ carry (columnSum f F) 13 = 1))) ∨
       ((columnSum a A) 12 = 14 ∧ carry (columnSum a A) (A-12) = 1 ∧ carry (columnSum a A) 13 = 1 ∧
        (columnSum f F) 12 = 9 ∧ carry (columnSum f F) (F-12) = 1 ∧
        carry (columnSum f F) (F-13) = 1 ∧ carry (columnSum f F) 13 = 0))) ∧
    ((columnSum d L) 12 = 6 →
      (columnSum a A) 12 = 6 ∧ carry (columnSum a A) (A-12) = 0 ∧ carry (columnSum a A) 13 = 0 ∧
      (((columnSum f F) 12 = 2 ∧ carry (columnSum f F) (F-12) = 0 ∧ carry (columnSum f F) 13 = 0) ∨
       ((columnSum f F) 12 = 11 ∧ carry (columnSum f F) (F-12) = 1 ∧ carry (columnSum f F) 13 = 1))))
    )
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5 = 16 → u 10 = 5 → Q 11 = 4 → Q 12 = 9 →
    let S := nextColumns Q L
    let Z := nextColumns S (L+1)
    let W := nextColumns Z (L+1)
    u 12=5 ∧ (
    u 13=9 ∧ T 13=9 ∧ R 13=9 ∧ Q 13=9 ∧
    carry u (L-(13+1))=1 ∧ carry T (L-(13+1))=0 ∧ carry R (L-(13+1))=1 ∧
    carry u (13+1)=0 ∧ carry T (13+1)=1 ∧ carry R (13+1)=0
    ) ∧ (
    carry Q (L-13)=1 ∧
    (Q 13=9 ∨ Q 13=10 ∨ Q 13=11 ∨ Q 13=14) ∧
    (S 13=0 ∨ S 13=1 ∨ S 13=4 ∨ S 13=9) ∧
    (Q 13=9 → carry Q (L-(13+1))=1 ∧ carry Q (13+1)=0 ∧
      S 13=9 ∧ carry S (L+1-(13+1))=0 ∧ Z 13=9 ∧
      carry Z (L+1-(13+1))=0 ∧ W 13=9 ∧ carry S (13+1)=1 ∧ carry Z (13+1)=1) ∧
    (Q 13=10 → carry Q (13+1)=1 ∧ S 13=0 ∧ carry S (13+1)=0 ∧
      Z 13=1+carry S (L+1-(13+1)) ∧
      W 13=3+2*carry S (L+1-(13+1))+carry Z (L+1-(13+1)) ∧ carry Z (13+1)=0) ∧
    (Q 13=11 → carry Q (13+1)=1 ∧ S 13=1 ∧ carry S (13+1)=0 ∧
      Z 13=3+carry S (L+1-(13+1)) ∧
      W 13=7+2*carry S (L+1-(13+1))+carry Z (L+1-(13+1)) ∧
      carry S (L+1-(13+1))+carry Z (L+1-(13+1))≤1 ∧ carry Z (13+1)=0) ∧
    (Q 13=14 → carry Q (13+1)=1 ∧ S 13=4 ∧ carry S (13+1)=0 ∧
      carry S (L+1-(13+1))=0 ∧ Z 13=9 ∧ carry Z (L+1-(13+1))=0 ∧
      W 13=9 ∧ carry Z (13+1)=1)
    ) ∧ (
    ∃ j, 14≤j ∧ j<L ∧ (Q j=10 ∨ Q j=11 ∨ Q j=14) ∧
      Q (j-1)=9 ∧ carry Q j=0 ∧ carry Q (L-(j-1))=1 ∧
      carry S j=1 ∧ carry S (L+1-j)=0 ∧
      carry Z j=1 ∧ carry Z (L+1-j)=0 ∧
      (∀ k, 13≤k → k<j → Q k=9)
    )
    ) := by
  have hparent := ElevenSixFourteenIncomingFiveFourThirteen.actual196_five_four_incoming_thirteen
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
  intro h16 hU10 hQ11 hQ12
  change Q 5 = 16 at h16
  change u 10 = 5 at hU10
  change Q 11 = 4 at hQ11
  change Q 12 = 9 at hQ12
  let S := nextColumns Q L
  let Z := nextColumns S (L+1)
  change carry S (L+1) = 0 at hcS
  change carry Z (L+1) = 0 at hcZ
  let W := nextColumns Z (L+1)
  have hFour := hparent.1
  have hFourProfile := hFour.2 h16 hU10 hQ11
  have hActual12 := hFourProfile.1
  have hU12Five : u 12 = 5 := by
    rcases hActual12.1 with hFive | hSix
    · exact hFive
    · have hQEq : Q 12 = 12+4*carry u (L-13)+2*carry T (L-13)+carry R (L-13) :=
        (hActual12.2.2 hSix).2.2.1
      omega
  have hActualBacks :
      carry u (L-13)=1 ∧ carry T (L-13)=0 ∧ carry R (L-13)=1 ∧
      T 12=12 ∧ R 12=4 ∧ Q 12=9 := by
    have hFive := hActual12.2.1 hU12Five
    rcases hFive.2.2.2 with hZero | hOne
    · rcases hZero.2 with hZeroZero | hZeroOne
      · have hQFive : Q 12=5 := hZeroZero.2.2
        omega
      · have hQCases : Q 12=6 ∨ Q 12=7 := hZeroOne.2.2
        omega
    · exact hOne
  have hNext := hFour.1.1.2 h16 hU10
  obtain ⟨_hU11,_hQ11Cases,hUL12,hTL12,hRL12,_hElevenProfile⟩ := hNext.2.1
  have hUL13 : carry u 13=0 := by
    change (u 12+carry u 12)/10=0
    rw [hU12Five,hUL12]
  have hTL13 : carry T 13=1 := by
    change (T 12+carry T 12)/10=1
    rw [hActualBacks.2.2.2.1,hTL12]
  have hRL13 : carry R 13=0 := by
    change (R 12+carry R 12)/10=0
    rw [hActualBacks.2.2.2.2.1,hRL12]
  have hUpper13 : u 13≤10 := by
    have hBound : u 13≤u 12+5 := (hparent.2 h16 hU10 hQ11).1
    rw [hU12Five] at hBound
    omega
  have hAttachment := hFour.1.1.1
  have hL21 : 21 ≤ L := (hAttachment.2.1 (Or.inl h16)).1
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hd
  have hActual13 := actual_reflected_one_small_inlet u L 13 hu (by omega)
    hcU hcT hcR hUL13 hActualBacks.1 hTL13 hActualBacks.2.1
    hRL13 hActualBacks.2.2.1 hUpper13
  have hQ13 : Q 13=9 := hActual13.2.2.2.1
  obtain ⟨_hQ12Cases,_hS12Cases,hSL13,_hP5,_hP6,_hP7,hNine12⟩ := hFourProfile.2
  obtain ⟨_hQB13,hQB12,hQL13,_hS12,hSB13,hZB13,_hZ12,_hW12,hZL13⟩ :=
    hNine12 hQ12
  have hGeneric := (hAttachment.2.2 h16).1
  have hSmall : ∀ j, j<L+1 → W j≤9 := hGeneric.2.1
  have wU : nextWidth u L = L := by simp [nextWidth,hcU]
  have wT : nextWidth T L = L := by simp [nextWidth,hcT]
  have wR : nextWidth R L = L := by simp [nextWidth,hcR]
  have hTAdm : Admissible L T := by
    simpa only [wU] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa only [wT] using NormalizationBridge.admissible_next T L hTAdm
  have hQAdm : Admissible L Q := by
    simpa only [wR] using NormalizationBridge.admissible_next R L hRAdm
  have hSmall13 : W 13≤9 := hSmall 13 (by omega)
  have hMirror13 := Q1127161716MirroredNineTailStep.growth_two_nongrowths_mirrored_nine_tail_step
    Q L 13 hQAdm (by decide) (by omega) hcQ hcS hcZ
    hQ12 hQL13 hQB12 hSL13 hSB13 hZL13 hZB13 hSmall13
  have hSmallInterior : ∀ j, j<L → W j≤9 := by
    intro j hj
    exact hSmall j (by omega)
  have hFinite := Q1127161716MirroredNineTailStep.mirrored_nine_run_has_first_exit
    Q L 13 hQAdm (by decide) (by omega) hcQ hcS hcZ
    hQ12 hQL13 hQB12 hSL13 hSB13 hZL13 hZB13 hSmallInterior
  refine ⟨hU12Five,hActual13,hMirror13,?_⟩
  obtain ⟨j,hjge,hjlt,hCases,hPrev,hLow,hBack,hSL,hSB,hZL,hZB,hBefore⟩ := hFinite
  have hj14 : 14≤j := by
    by_cases hEq : j=13
    · rw [hEq] at hCases
      omega
    · omega
  exact ⟨j,hj14,hjlt,hCases,hPrev,hLow,hBack,hSL,hSB,hZL,hZB,hBefore⟩

#print axioms actual196_q_sixteen_five_four_nine_thirteen

end P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveFourNineThirteen
