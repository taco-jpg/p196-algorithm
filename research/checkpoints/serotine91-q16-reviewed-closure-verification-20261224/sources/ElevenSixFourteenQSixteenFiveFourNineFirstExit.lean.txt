import P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveFourNineThirteen
import P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveWidth
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveFourNineFirstExit

theorem first_nine_run_exit_left_half
    (q : Nat → Nat) (L j : Nat) (hq : Admissible L q)
    (hL : 25 ≤ L) (hjL : j < L)
    (hEleven : q 11 = 4) (hTwelve : q 12 = 9)
    (hExit : q j = 10 ∨ q j = 11 ∨ q j = 14)
    (hRun : ∀ k, 13 ≤ k → k < j → q k = 9) :
    j < L-12 ∧ 2*j+1 ≤ L := by
  have hReflectEleven := hq.2.2.2.1 11 (by omega)
  have hIndex : L-1-11 = L-12 := by omega
  rw [hEleven,hIndex] at hReflectEleven
  have hRightFour : q (L-12) = 4 := hReflectEleven.symm
  have hBeforeRight : j < L-12 := by
    by_cases hBefore : j < L-12
    · exact hBefore
    · by_cases hAt : j = L-12
      · rw [hAt,hRightFour] at hExit
        omega
      · have hRightNine := hRun (L-12) (by omega) (by omega)
        omega
  refine ⟨hBeforeRight,?_⟩
  by_cases hLeft : 2*j+1 ≤ L
  · exact hLeft
  · have hMirrorLower : 12 ≤ L-1-j := by omega
    have hMirrorBefore : L-1-j < j := by omega
    have hMirrorNine : q (L-1-j) = 9 := by
      by_cases hTwelveIndex : L-1-j = 12
      · simpa only [hTwelveIndex] using hTwelve
      · exact hRun (L-1-j) (by omega) hMirrorBefore
    have hReflect := hq.2.2.2.1 j hjL
    rw [hMirrorNine] at hReflect
    omega

theorem actual196_five_four_nine_first_exit_left_half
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
    )
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5 = 16 → u 10 = 5 → Q 11 = 4 → Q 12 = 9 →
    let S := nextColumns Q L
    let Z := nextColumns S (L+1)
    29 ≤ L ∧
    ∃ j, 14≤j ∧ j<L-12 ∧ 2*j+1≤L ∧ j<L ∧
      (Q j=10 ∨ Q j=11 ∨ Q j=14) ∧
      Q (j-1)=9 ∧ carry Q j=0 ∧ carry Q (L-(j-1))=1 ∧
      carry S j=1 ∧ carry S (L+1-j)=0 ∧
      carry Z j=1 ∧ carry Z (L+1-j)=0 ∧
      (∀ k, 13≤k → k<j → Q k=9)
    ) := by
  have hparent := ElevenSixFourteenQSixteenFiveFourNineThirteen.actual196_q_sixteen_five_four_nine_thirteen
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
  have hWidth := ElevenSixFourteenQSixteenFiveWidth.actual196_q_sixteen_five_width
    t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal
  have hL26 : 26 ≤ L := hWidth.2 h16 hU10
  have hTail := hparent.2 h16 hU10 hQ11 hQ12
  obtain ⟨j,hj14,hjL,hCases,hPrev,hLow,hBack,hSL,hSB,hZL,hZB,hBefore⟩ :=
    hTail.2.2.2
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hd
  have wU : nextWidth u L = L := by simp [nextWidth,hcU]
  have wT : nextWidth T L = L := by simp [nextWidth,hcT]
  have wR : nextWidth R L = L := by simp [nextWidth,hcR]
  have hTAdm : Admissible L T := by
    simpa only [wU] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa only [wT] using NormalizationBridge.admissible_next T L hTAdm
  have hQAdm : Admissible L Q := by
    simpa only [wR] using NormalizationBridge.admissible_next R L hRAdm
  have hLeft := first_nine_run_exit_left_half Q L j hQAdm (by omega)
    hjL hQ11 hQ12 hCases hBefore
  have hL29 : 29 ≤ L := by
    have hHalf := hLeft.2
    omega
  exact ⟨hL29,j,hj14,hLeft.1,hLeft.2,hjL,hCases,hPrev,hLow,hBack,
    hSL,hSB,hZL,hZB,hBefore⟩

end P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveFourNineFirstExit

#print axioms P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveFourNineFirstExit.first_nine_run_exit_left_half
#print axioms P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveFourNineFirstExit.actual196_five_four_nine_first_exit_left_half
