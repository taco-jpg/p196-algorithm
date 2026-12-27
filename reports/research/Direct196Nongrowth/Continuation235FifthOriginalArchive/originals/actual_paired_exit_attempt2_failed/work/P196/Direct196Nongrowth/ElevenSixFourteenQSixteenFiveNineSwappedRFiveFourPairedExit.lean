import P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourMirroredInlet
import P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit

/-! Attach the existing paired first-exit theorem to the SAME actual196 inlet.
All original13 premises and every previous conclusion are retained. The last
selected-exit guarantee gains the full paired stop and its complete history. -/
namespace P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourPairedExit
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection
open P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun
open P196.Direct196Nongrowth.ElevenSixFourteenUniformFirstFourTransition
open P196.Direct196Nongrowth.ElevenSixFourteenAfterFirstFour
open P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineAfterFirstFourContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit

private theorem ng_emission (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hc : carry q L = 0) :
    nextColumns q L i = (q i + carry q i) % 10 +
      (q i + carry q (L-(i+1))) % 10 := by
  have h := folded_emission_no_overflow q L i hi ha.2.2.2.1 hc
  have he : L-1-i = L-(i+1) := by omega
  simpa only [he] using h

private theorem prefix_one_seven_t_carry_two
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u)
    (hL : 2≤L) (hU0 : carry u L=0) (hZero : u 0=1) (hOne : u 1=7) :
    carry (nextColumns u L) 2=1 := by
  let T := nextColumns u L
  have hBack0 := carry_bounded u L hu.2.2.1 (L-(0+1)) (Nat.sub_le L (0+1))
  have hBack1 := carry_bounded u L hu.2.2.1 (L-(1+1)) (Nat.sub_le L (1+1))
  have hULow1 : carry u 1=0 := by
    change (u 0+0)/10=0
    rw [hZero]
  have hEmission0 := ng_emission u L 0 hu (by omega) hU0
  have hEmission1 := ng_emission u L 1 hu (by omega) hU0
  rw [hZero] at hEmission0
  rw [hOne,hULow1] at hEmission1
  have hTBounds0 : 2≤T 0 ∧ T 0≤3 := by
    change T 0=(1+0)%10+(1+carry u (L-(0+1)))%10 at hEmission0
    omega
  have hTBounds1 : 14≤T 1 ∧ T 1≤15 := by
    change T 1=(7+0)%10+(7+carry u (L-(1+1)))%10 at hEmission1
    omega
  have hTLow1 : carry T 1=0 := by
    change (T 0+0)/10=0
    omega
  change (T 1+carry T 1)/10=1
  rw [hTLow1]
  omega

theorem actual196_q_sixteen_five_nine_swapped_r_five_four_paired_exit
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
    (
    (
    (
    (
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
    Q 5 = 16 → u 10 = 5 → Q 11 = 9 →
    let S := nextColumns Q L
    let Z := nextColumns S (L+1)
    let W := nextColumns Z (L+1)
    (
    u 12 = 14 ∧ T 12 = 9 ∧ R 12 = 9 ∧ Q 12 = 9 ∧
    carry u (L-13) = 0 ∧ carry T (L-13) = 1 ∧ carry R (L-13) = 1 ∧
    carry u 13 = 1 ∧ carry T 13 = 0 ∧ carry R 13 = 0
    ) ∧ (
(Q 12 = 0 ∨ Q 12 = 1 ∨ Q 12 = 2 ∨ Q 12 = 4 ∨ Q 12 = 9) ∧
    (Q 12 = 2 → carry S (L+1-(12+1)) = 0 ∧ carry Z (L+1-(12+1)) = 0) ∧
    (Q 12 = 4 → carry S (L+1-(12+1)) = 1 ∧ carry Z (L+1-(12+1)) = 0) ∧
    (Q 12 = 9 → carry Q (L-(12+1)) = 0 ∧ carry S (L+1-(12+1)) = 1 ∧
      carry Z (L+1-(12+1)) = 0 ∧ S 12 = 9 ∧ Z 12 = 9 ∧ W 12 = 9 ∧
      carry Q (12+1) = 1 ∧ carry S (12+1) = 0 ∧ carry Z (12+1) = 1)
    ) ∧
    (∀ (f a e : Nat → Nat) (F A E : Nat),
      Canonical (orbit 196 (t-3)) f F →
      Canonical (orbit 196 (t-2)) a A →
      Canonical (orbit 196 (t-1)) e E →
      columnSum e E 12 = 9 ∧ carry (columnSum e E) 12 = 0 ∧
      carry (columnSum e E) 13 = 0 ∧
      carry (columnSum e E) (E-12) = 1 ∧ carry (columnSum e E) (E-13) = 1)
    )
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5 = 16 → u 10 = 5 → Q 11 = 9 →
    (u 13 ≤ 4 ∨ u 13 = 9) ∧
    (∀ (f a e : Nat → Nat) (F A E : Nat),
      Canonical (orbit 196 (t-3)) f F →
      Canonical (orbit 196 (t-2)) a A →
      Canonical (orbit 196 (t-1)) e E →
      carry (columnSum f F) 12 = 0 ∧ carry (columnSum a A) 12 = 1 ∧
      9 ≤ (columnSum e E) 13 ∧ (columnSum e E) 13 ≤ 14 ∧ (columnSum d L) 13 = output (columnSum e E) 13 ∧
      (((columnSum a A) 12 = 4 ∧ (columnSum f F) 12 = 0 ∧
          carry (columnSum a A) 13 = 0 ∧ carry (columnSum a A) (A-12) = 0 ∧
          carry (columnSum f F) 13 = 0 ∧ carry (columnSum f F) (F-12) = 0) ∨
       ((columnSum a A) 12 = 13 ∧ carry (columnSum a A) 13 = 1 ∧ carry (columnSum a A) (A-12) = 1 ∧
          (((columnSum f F) 12 = 9 ∧ carry (columnSum f F) 13 = 0 ∧
             carry (columnSum f F) (F-12) = 0 ∧ carry (columnSum f F) (F-13) = 0) ∨
           ((columnSum f F) 12 = 18 ∧ carry (columnSum f F) 13 = 1 ∧ carry (columnSum f F) (F-12) = 1))))
    )
    )
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5 = 16 → u 10 = 5 → Q 11 = 9 →
    let S := nextColumns Q L
    let Z := nextColumns S (L+1)
    let W := nextColumns Z (L+1)
    (
    (u 13 = 4 ∨ u 13 = 9) ∧
    carry u (L-14) = 0 ∧ T 13 = 9 ∧ carry T (L-14) = 1 ∧
    R 13 = 9 ∧ carry R (L-14) = 1 ∧ Q 13 = 9 ∧
    carry T 14 = 0 ∧ carry R 14 = 0 ∧
    ((u 13 = 4 ∧ carry u 14 = 0) ∨
     (u 13 = 9 ∧ carry u 14 = 1))
    ) ∧ (
(Q 13 = 0 ∨ Q 13 = 1 ∨ Q 13 = 2 ∨ Q 13 = 4 ∨ Q 13 = 9) ∧
    (Q 13 = 2 → carry S (L+1-(13+1)) = 0 ∧ carry Z (L+1-(13+1)) = 0) ∧
    (Q 13 = 4 → carry S (L+1-(13+1)) = 1 ∧ carry Z (L+1-(13+1)) = 0) ∧
    (Q 13 = 9 → carry Q (L-(13+1)) = 0 ∧ carry S (L+1-(13+1)) = 1 ∧
      carry Z (L+1-(13+1)) = 0 ∧ S 13 = 9 ∧ Z 13 = 9 ∧ W 13 = 9 ∧
      carry Q (13+1) = 1 ∧ carry S (13+1) = 0 ∧ carry Z (13+1) = 1)
    ))
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5=16 → u 10=5 → Q 11=9 →
    ∀ (f a e : Nat → Nat) (F A E : Nat),
      Canonical (orbit 196 (t-3)) f F →
      Canonical (orbit 196 (t-2)) a A →
      Canonical (orbit 196 (t-1)) e E →
      30≤L ∧
      ∃ x r, x=13+r ∧ 13≤x ∧ x<(E-1)/2 ∧ r<(E-1)/2-12 ∧
        NineRunState (columnSum a A) (columnSum e E) u A E L
          (12+r) (alternatingPhase 4 r) ∧
        u x=4 ∧
        (∀ j, 13≤j → j<x → u j=9) ∧
        (∀ j, 13≤j → j≤x → OutgoingNineProfile u L j)
    )
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5=16 → u 10=5 → Q 11=9 →
    ∀ (f a e : Nat → Nat) (F A E : Nat),
      Canonical (orbit 196 (t-3)) f F →
      Canonical (orbit 196 (t-2)) a A →
      Canonical (orbit 196 (t-1)) e E →
      30≤L ∧
      ∃ x r, x=13+r ∧ 13≤x ∧ x<(E-1)/2 ∧ r<(E-1)/2-12 ∧
        NineRunState (columnSum a A) (columnSum e E) u A E L
          (12+r) (alternatingPhase 4 r) ∧
        u x=4 ∧
        (∀ j, 13≤j → j<x → u j=9) ∧
        (∀ j, 13≤j → j≤x → OutgoingNineProfile u L j) ∧
        E=A+1 ∧ L=E+1 ∧
        x+1<A ∧ x+1<E ∧ x+1<L ∧
        Q1127161716OrdinaryNinePrefix.OrdinaryNinePorts Q L (x+1) ∧
        Q1127161716OrdinaryNinePrefix.OrdinaryNineStepProfile Q L (x+1)
    )
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5=16 → u 10=5 → Q 11=9 →
    ∀ (f a e : Nat → Nat) (F A E : Nat),
      Canonical (orbit 196 (t-3)) f F →
      Canonical (orbit 196 (t-2)) a A →
      Canonical (orbit 196 (t-1)) e E →
      30≤L ∧
      ∃ x r, x=13+r ∧ 13≤x ∧ x<(E-1)/2 ∧ r<(E-1)/2-12 ∧
        NineRunState (columnSum a A) (columnSum e E) u A E L
          (12+r) (alternatingPhase 4 r) ∧
        u x=4 ∧
        (∀ j, 13≤j → j<x → u j=9) ∧
        (∀ j, 13≤j → j≤x → OutgoingNineProfile u L j) ∧
        E=A+1 ∧ L=E+1 ∧
        x+1<A ∧ x+1<E ∧ x+1<L ∧
        Q1127161716OrdinaryNinePrefix.OrdinaryNinePorts Q L (x+1) ∧
        Q1127161716OrdinaryNinePrefix.OrdinaryNineStepProfile Q L (x+1) ∧
        (
        (NineRunState (columnSum a A) (columnSum e E) u A E L
            (12+r) (alternatingPhase 4 r) ∧
          OutgoingNineProfile u L x ∧
          FirstFourPhaseProfile (columnSum a A) (columnSum e E) A E
            (12+r) (alternatingPhase 4 r)) ∧
        AfterFourOutgoingProfile u L (x+1) ∧
        AfterFourEProfile (columnSum e E) u E (x+1) ∧
        AfterFourAProfile (columnSum a A) (columnSum e E) u A
          (12+r) (alternatingPhase 4 r)
        ) ∧
        (∀ nextPhase, ¬ NineRunState (columnSum a A) (columnSum e E) u A E L
          (x+1) nextPhase)
    )
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5=16 → u 10=5 → Q 11=9 →
    ∀ (f a e : Nat → Nat) (F A E : Nat),
      Canonical (orbit 196 (t-3)) f F →
      Canonical (orbit 196 (t-2)) a A →
      Canonical (orbit 196 (t-1)) e E →
      30≤L ∧
      ∃ x r, x=13+r ∧ 13≤x ∧ x<(E-1)/2 ∧ r<(E-1)/2-12 ∧
        NineRunState (columnSum a A) (columnSum e E) u A E L
          (12+r) (alternatingPhase 4 r) ∧
        u x=4 ∧
        (∀ j, 13≤j → j<x → u j=9) ∧
        (∀ j, 13≤j → j≤x → OutgoingNineProfile u L j) ∧
        E=A+1 ∧ L=E+1 ∧
        x+1<A ∧ x+1<E ∧ x+1<L ∧
        Q1127161716OrdinaryNinePrefix.OrdinaryNinePorts Q L (x+1) ∧
        Q1127161716OrdinaryNinePrefix.OrdinaryNineStepProfile Q L (x+1) ∧
        (
        (NineRunState (columnSum a A) (columnSum e E) u A E L
            (12+r) (alternatingPhase 4 r) ∧
          OutgoingNineProfile u L x ∧
          FirstFourPhaseProfile (columnSum a A) (columnSum e E) A E
            (12+r) (alternatingPhase 4 r)) ∧
        AfterFourOutgoingProfile u L (x+1) ∧
        AfterFourEProfile (columnSum e E) u E (x+1) ∧
        AfterFourAProfile (columnSum a A) (columnSum e E) u A
          (12+r) (alternatingPhase 4 r)
        ) ∧
        (∀ nextPhase, ¬ NineRunState (columnSum a A) (columnSum e E) u A E L
          (x+1) nextPhase) ∧
        (Q (x+1)=9 → x+2<A ∧ x+2<E ∧ x+2<L ∧
          Q1127161716OrdinaryNinePrefix.OrdinaryNinePorts Q L (x+2) ∧
          Q1127161716OrdinaryNinePrefix.OrdinaryNineStepProfile Q L (x+2) ∧
          AfterFourNineContinuation (columnSum a A) (columnSum e E) u A E L
            (x+1) (alternatingPhase 4 r))
    )
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5=16 → u 10=5 → Q 11=9 →
    ∀ (f a e : Nat → Nat) (F A E : Nat),
      Canonical (orbit 196 (t-3)) f F →
      Canonical (orbit 196 (t-2)) a A →
      Canonical (orbit 196 (t-1)) e E →
      30≤L ∧
      ∃ x r, x=13+r ∧ 13≤x ∧ x<(E-1)/2 ∧ r<(E-1)/2-12 ∧
        NineRunState (columnSum a A) (columnSum e E) u A E L
          (12+r) (alternatingPhase 4 r) ∧
        u x=4 ∧
        (∀ j, 13≤j → j<x → u j=9) ∧
        (∀ j, 13≤j → j≤x → OutgoingNineProfile u L j) ∧
        E=A+1 ∧ L=E+1 ∧
        x+1<A ∧ x+1<E ∧ x+1<L ∧
        Q1127161716OrdinaryNinePrefix.OrdinaryNinePorts Q L (x+1) ∧
        Q1127161716OrdinaryNinePrefix.OrdinaryNineStepProfile Q L (x+1) ∧
        (
        (NineRunState (columnSum a A) (columnSum e E) u A E L
            (12+r) (alternatingPhase 4 r) ∧
          OutgoingNineProfile u L x ∧
          FirstFourPhaseProfile (columnSum a A) (columnSum e E) A E
            (12+r) (alternatingPhase 4 r)) ∧
        AfterFourOutgoingProfile u L (x+1) ∧
        AfterFourEProfile (columnSum e E) u E (x+1) ∧
        AfterFourAProfile (columnSum a A) (columnSum e E) u A
          (12+r) (alternatingPhase 4 r)
        ) ∧
        (∀ nextPhase, ¬ NineRunState (columnSum a A) (columnSum e E) u A E L
          (x+1) nextPhase) ∧
        (Q (x+1)=9 → x+2<A ∧ x+2<E ∧ x+2<L ∧
          Q1127161716OrdinaryNinePrefix.OrdinaryNinePorts Q L (x+2) ∧
          Q1127161716OrdinaryNinePrefix.OrdinaryNineStepProfile Q L (x+2) ∧
          AfterFourNineContinuation (columnSum a A) (columnSum e E) u A E L
            (x+1) (alternatingPhase 4 r)) ∧
        (Q (x+1)=9 → x+2<A/2 ∧ 34≤L)
    )
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5=16 → u 10=5 → Q 11=9 →
    ∀ (f a e : Nat → Nat) (F A E : Nat),
      Canonical (orbit 196 (t-3)) f F →
      Canonical (orbit 196 (t-2)) a A →
      Canonical (orbit 196 (t-1)) e E →
      30≤L ∧
      ∃ x r, x=13+r ∧ 13≤x ∧ x<(E-1)/2 ∧ r<(E-1)/2-12 ∧
        NineRunState (columnSum a A) (columnSum e E) u A E L
          (12+r) (alternatingPhase 4 r) ∧
        u x=4 ∧
        (∀ j, 13≤j → j<x → u j=9) ∧
        (∀ j, 13≤j → j≤x → OutgoingNineProfile u L j) ∧
        E=A+1 ∧ L=E+1 ∧
        x+1<A ∧ x+1<E ∧ x+1<L ∧
        Q1127161716OrdinaryNinePrefix.OrdinaryNinePorts Q L (x+1) ∧
        Q1127161716OrdinaryNinePrefix.OrdinaryNineStepProfile Q L (x+1) ∧
        (
        (NineRunState (columnSum a A) (columnSum e E) u A E L
            (12+r) (alternatingPhase 4 r) ∧
          OutgoingNineProfile u L x ∧
          FirstFourPhaseProfile (columnSum a A) (columnSum e E) A E
            (12+r) (alternatingPhase 4 r)) ∧
        AfterFourOutgoingProfile u L (x+1) ∧
        AfterFourEProfile (columnSum e E) u E (x+1) ∧
        AfterFourAProfile (columnSum a A) (columnSum e E) u A
          (12+r) (alternatingPhase 4 r)
        ) ∧
        (∀ nextPhase, ¬ NineRunState (columnSum a A) (columnSum e E) u A E L
          (x+1) nextPhase) ∧
        (Q (x+1)=9 → x+2<A ∧ x+2<E ∧ x+2<L ∧
          Q1127161716OrdinaryNinePrefix.OrdinaryNinePorts Q L (x+2) ∧
          Q1127161716OrdinaryNinePrefix.OrdinaryNineStepProfile Q L (x+2) ∧
          AfterFourNineContinuation (columnSum a A) (columnSum e E) u A E L
            (x+1) (alternatingPhase 4 r)) ∧
        (Q (x+1)=9 → x+2<A/2 ∧ 34≤L) ∧
        (Q (x+1)=9 → ∀ nextPhase, ¬ NineRunState (columnSum a A) (columnSum e E) u A E L (x+2) nextPhase)
    )
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5=16 → u 10=5 → Q 11=9 →
    ∀ (f a e : Nat → Nat) (F A E : Nat),
      Canonical (orbit 196 (t-3)) f F →
      Canonical (orbit 196 (t-2)) a A →
      Canonical (orbit 196 (t-1)) e E →
      30≤L ∧
      ∃ x r, x=13+r ∧ 13≤x ∧ x<(E-1)/2 ∧ r<(E-1)/2-12 ∧
        NineRunState (columnSum a A) (columnSum e E) u A E L
          (12+r) (alternatingPhase 4 r) ∧
        u x=4 ∧
        (∀ j, 13≤j → j<x → u j=9) ∧
        (∀ j, 13≤j → j≤x → OutgoingNineProfile u L j) ∧
        E=A+1 ∧ L=E+1 ∧
        x+1<A ∧ x+1<E ∧ x+1<L ∧
        Q1127161716OrdinaryNinePrefix.OrdinaryNinePorts Q L (x+1) ∧
        Q1127161716OrdinaryNinePrefix.OrdinaryNineStepProfile Q L (x+1) ∧
        (
        (NineRunState (columnSum a A) (columnSum e E) u A E L
            (12+r) (alternatingPhase 4 r) ∧
          OutgoingNineProfile u L x ∧
          FirstFourPhaseProfile (columnSum a A) (columnSum e E) A E
            (12+r) (alternatingPhase 4 r)) ∧
        AfterFourOutgoingProfile u L (x+1) ∧
        AfterFourEProfile (columnSum e E) u E (x+1) ∧
        AfterFourAProfile (columnSum a A) (columnSum e E) u A
          (12+r) (alternatingPhase 4 r)
        ) ∧
        (∀ nextPhase, ¬ NineRunState (columnSum a A) (columnSum e E) u A E L
          (x+1) nextPhase) ∧
        (Q (x+1)=9 → x+2<A ∧ x+2<E ∧ x+2<L ∧
          Q1127161716OrdinaryNinePrefix.OrdinaryNinePorts Q L (x+2) ∧
          Q1127161716OrdinaryNinePrefix.OrdinaryNineStepProfile Q L (x+2) ∧
          AfterFourNineContinuation (columnSum a A) (columnSum e E) u A E L
            (x+1) (alternatingPhase 4 r)) ∧
        (Q (x+1)=9 → x+2<A/2 ∧ 34≤L) ∧
        (Q (x+1)=9 → ∀ nextPhase, ¬ NineRunState (columnSum a A) (columnSum e E) u A E L (x+2) nextPhase) ∧
        (Q (x+1)=9 → u (x+2)=13 →
          u (x+1)=8 ∧ alternatingPhase 4 r=4 ∧
          A=F+1 ∧
          carry (columnSum f F) F=1 ∧
          carry (columnSum a A) A=1 ∧
          carry (columnSum e E) E=1 ∧
          (∀ j, j<A → nextColumns (columnSum f F) F j=columnSum a A j) ∧
          (∀ j, j<E → nextColumns (columnSum a A) A j=columnSum e E j) ∧
          (∀ j, j<L → nextColumns (columnSum e E) E j=u j) ∧
          ElevenSixFourteenSwappedRNineRun.SwappedRFrame
            (columnSum a A) (columnSum e E) u A E L (x+2) 5 ∧
          ∃ n, n<A/2-(x+2) ∧
            ElevenSixFourteenSwappedRNineRun.SwappedRFrame
              (columnSum a A) (columnSum e E) u A E L ((x+2)+n)
              (ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 n) ∧
            (u (((x+2)+n)+1)=4 ∨ u (((x+2)+n)+1)=5) ∧
            (∀ j, j<n → u (((x+2)+j)+1)=9) ∧
            (∀ j, j≤n → ElevenSixFourteenSwappedRNineRun.SwappedRPoint
              (columnSum a A) (columnSum e E) u A E L ((x+2)+j)
              (ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 j)) ∧
            ((((x+2)+n)+1<A/2) ∨
              (((x+2)+n)+1=A/2 ∧
                ElevenSixFourteenSwappedRNineRun.OddCenterExitProfile
                  (columnSum f F) (columnSum a A) (columnSum e E) u
                  F A E L ((x+2)+n)
                  (ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 n))) ∧
            (u (((x+2)+n)+1)=5 →
              ElevenSixFourteenSwappedRNineRun.FiveFollowingProfile
                (columnSum a A) (columnSum e E) u A E L ((x+2)+n)))
    )
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5=16 → u 10=5 → Q 11=9 →
    ∀ (f a e : Nat → Nat) (F A E : Nat),
      Canonical (orbit 196 (t-3)) f F →
      Canonical (orbit 196 (t-2)) a A →
      Canonical (orbit 196 (t-1)) e E →
      30≤L ∧
      ∃ x r, x=13+r ∧ 13≤x ∧ x<(E-1)/2 ∧ r<(E-1)/2-12 ∧
        NineRunState (columnSum a A) (columnSum e E) u A E L
          (12+r) (alternatingPhase 4 r) ∧
        u x=4 ∧
        (∀ j, 13≤j → j<x → u j=9) ∧
        (∀ j, 13≤j → j≤x → OutgoingNineProfile u L j) ∧
        E=A+1 ∧ L=E+1 ∧
        x+1<A ∧ x+1<E ∧ x+1<L ∧
        Q1127161716OrdinaryNinePrefix.OrdinaryNinePorts Q L (x+1) ∧
        Q1127161716OrdinaryNinePrefix.OrdinaryNineStepProfile Q L (x+1) ∧
        (
        (NineRunState (columnSum a A) (columnSum e E) u A E L
            (12+r) (alternatingPhase 4 r) ∧
          OutgoingNineProfile u L x ∧
          FirstFourPhaseProfile (columnSum a A) (columnSum e E) A E
            (12+r) (alternatingPhase 4 r)) ∧
        AfterFourOutgoingProfile u L (x+1) ∧
        AfterFourEProfile (columnSum e E) u E (x+1) ∧
        AfterFourAProfile (columnSum a A) (columnSum e E) u A
          (12+r) (alternatingPhase 4 r)
        ) ∧
        (∀ nextPhase, ¬ NineRunState (columnSum a A) (columnSum e E) u A E L
          (x+1) nextPhase) ∧
        (Q (x+1)=9 → x+2<A ∧ x+2<E ∧ x+2<L ∧
          Q1127161716OrdinaryNinePrefix.OrdinaryNinePorts Q L (x+2) ∧
          Q1127161716OrdinaryNinePrefix.OrdinaryNineStepProfile Q L (x+2) ∧
          AfterFourNineContinuation (columnSum a A) (columnSum e E) u A E L
            (x+1) (alternatingPhase 4 r)) ∧
        (Q (x+1)=9 → x+2<A/2 ∧ 34≤L) ∧
        (Q (x+1)=9 → ∀ nextPhase, ¬ NineRunState (columnSum a A) (columnSum e E) u A E L (x+2) nextPhase) ∧
        (Q (x+1)=9 → u (x+2)=13 →
          u (x+1)=8 ∧ alternatingPhase 4 r=4 ∧
          A=F+1 ∧
          carry (columnSum f F) F=1 ∧
          carry (columnSum a A) A=1 ∧
          carry (columnSum e E) E=1 ∧
          (∀ j, j<A → nextColumns (columnSum f F) F j=columnSum a A j) ∧
          (∀ j, j<E → nextColumns (columnSum a A) A j=columnSum e E j) ∧
          (∀ j, j<L → nextColumns (columnSum e E) E j=u j) ∧
          ElevenSixFourteenSwappedRNineRun.SwappedRFrame
            (columnSum a A) (columnSum e E) u A E L (x+2) 5 ∧
          ∃ n, n<A/2-(x+2) ∧
            ElevenSixFourteenSwappedRNineRun.SwappedRFrame
              (columnSum a A) (columnSum e E) u A E L ((x+2)+n)
              (ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 n) ∧
            (u (((x+2)+n)+1)=4 ∨ u (((x+2)+n)+1)=5) ∧
            (∀ j, j<n → u (((x+2)+j)+1)=9) ∧
            (∀ j, j≤n → ElevenSixFourteenSwappedRNineRun.SwappedRPoint
              (columnSum a A) (columnSum e E) u A E L ((x+2)+j)
              (ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 j)) ∧
            ((((x+2)+n)+1<A/2) ∨
              (((x+2)+n)+1=A/2 ∧
                ElevenSixFourteenSwappedRNineRun.OddCenterExitProfile
                  (columnSum f F) (columnSum a A) (columnSum e E) u
                  F A E L ((x+2)+n)
                  (ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 n))) ∧
            (u (((x+2)+n)+1)=5 →
              ElevenSixFourteenSwappedRNineRun.FiveFollowingProfile
                (columnSum a A) (columnSum e E) u A E L ((x+2)+n)) ∧
            (u (((x+2)+n)+1)=5 →
              Q ((((x+2)+n)+1)+1)=9 →
              ElevenSixFourteenSwappedRFiveNineReturn.FiveNineReturnProfile
                (columnSum a A) (columnSum e E) u A E L ((x+2)+n)))
    )
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5=16 → u 10=5 → Q 11=9 →
    ∀ (f a e : Nat → Nat) (F A E : Nat),
      Canonical (orbit 196 (t-3)) f F →
      Canonical (orbit 196 (t-2)) a A →
      Canonical (orbit 196 (t-1)) e E →
      30≤L ∧
      ∃ x r, x=13+r ∧ 13≤x ∧ x<(E-1)/2 ∧ r<(E-1)/2-12 ∧
        NineRunState (columnSum a A) (columnSum e E) u A E L
          (12+r) (alternatingPhase 4 r) ∧
        u x=4 ∧
        (∀ j, 13≤j → j<x → u j=9) ∧
        (∀ j, 13≤j → j≤x → OutgoingNineProfile u L j) ∧
        E=A+1 ∧ L=E+1 ∧
        x+1<A ∧ x+1<E ∧ x+1<L ∧
        Q1127161716OrdinaryNinePrefix.OrdinaryNinePorts Q L (x+1) ∧
        Q1127161716OrdinaryNinePrefix.OrdinaryNineStepProfile Q L (x+1) ∧
        (
        (NineRunState (columnSum a A) (columnSum e E) u A E L
            (12+r) (alternatingPhase 4 r) ∧
          OutgoingNineProfile u L x ∧
          FirstFourPhaseProfile (columnSum a A) (columnSum e E) A E
            (12+r) (alternatingPhase 4 r)) ∧
        AfterFourOutgoingProfile u L (x+1) ∧
        AfterFourEProfile (columnSum e E) u E (x+1) ∧
        AfterFourAProfile (columnSum a A) (columnSum e E) u A
          (12+r) (alternatingPhase 4 r)
        ) ∧
        (∀ nextPhase, ¬ NineRunState (columnSum a A) (columnSum e E) u A E L
          (x+1) nextPhase) ∧
        (Q (x+1)=9 → x+2<A ∧ x+2<E ∧ x+2<L ∧
          Q1127161716OrdinaryNinePrefix.OrdinaryNinePorts Q L (x+2) ∧
          Q1127161716OrdinaryNinePrefix.OrdinaryNineStepProfile Q L (x+2) ∧
          AfterFourNineContinuation (columnSum a A) (columnSum e E) u A E L
            (x+1) (alternatingPhase 4 r)) ∧
        (Q (x+1)=9 → x+2<A/2 ∧ 34≤L) ∧
        (Q (x+1)=9 → ∀ nextPhase, ¬ NineRunState (columnSum a A) (columnSum e E) u A E L (x+2) nextPhase) ∧
        (Q (x+1)=9 → u (x+2)=13 →
          u (x+1)=8 ∧ alternatingPhase 4 r=4 ∧
          A=F+1 ∧
          carry (columnSum f F) F=1 ∧
          carry (columnSum a A) A=1 ∧
          carry (columnSum e E) E=1 ∧
          (∀ j, j<A → nextColumns (columnSum f F) F j=columnSum a A j) ∧
          (∀ j, j<E → nextColumns (columnSum a A) A j=columnSum e E j) ∧
          (∀ j, j<L → nextColumns (columnSum e E) E j=u j) ∧
          ElevenSixFourteenSwappedRNineRun.SwappedRFrame
            (columnSum a A) (columnSum e E) u A E L (x+2) 5 ∧
          ∃ n, n<A/2-(x+2) ∧
            ElevenSixFourteenSwappedRNineRun.SwappedRFrame
              (columnSum a A) (columnSum e E) u A E L ((x+2)+n)
              (ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 n) ∧
            (u (((x+2)+n)+1)=4 ∨ u (((x+2)+n)+1)=5) ∧
            (∀ j, j<n → u (((x+2)+j)+1)=9) ∧
            (∀ j, j≤n → ElevenSixFourteenSwappedRNineRun.SwappedRPoint
              (columnSum a A) (columnSum e E) u A E L ((x+2)+j)
              (ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 j)) ∧
            ((((x+2)+n)+1<A/2) ∨
              (((x+2)+n)+1=A/2 ∧
                ElevenSixFourteenSwappedRNineRun.OddCenterExitProfile
                  (columnSum f F) (columnSum a A) (columnSum e E) u
                  F A E L ((x+2)+n)
                  (ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 n))) ∧
            (u (((x+2)+n)+1)=5 →
              ElevenSixFourteenSwappedRNineRun.FiveFollowingProfile
                (columnSum a A) (columnSum e E) u A E L ((x+2)+n)) ∧
            (u (((x+2)+n)+1)=5 →
              Q ((((x+2)+n)+1)+1)=9 →
              ElevenSixFourteenSwappedRFiveNineReturn.FiveNineReturnProfile
                (columnSum a A) (columnSum e E) u A E L ((x+2)+n)) ∧
            (u (((x+2)+n)+1)=5 →
              Q ((((x+2)+n)+1)+1)=9 →
              40+2*r+2*n≤L ∧ 2*x+2*n+14≤L ∧
              r%2=0 ∧ n%2=0 ∧ (((((x+2)+n)+1)+1)+1)%2=0))
    )
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5=16 → u 10=5 → Q 11=9 →
    ∀ (f a e : Nat → Nat) (F A E : Nat),
      Canonical (orbit 196 (t-3)) f F →
      Canonical (orbit 196 (t-2)) a A →
      Canonical (orbit 196 (t-1)) e E →
      30≤L ∧
      ∃ x r, x=13+r ∧ 13≤x ∧ x<(E-1)/2 ∧ r<(E-1)/2-12 ∧
        NineRunState (columnSum a A) (columnSum e E) u A E L
          (12+r) (alternatingPhase 4 r) ∧
        u x=4 ∧
        (∀ j, 13≤j → j<x → u j=9) ∧
        (∀ j, 13≤j → j≤x → OutgoingNineProfile u L j) ∧
        E=A+1 ∧ L=E+1 ∧
        x+1<A ∧ x+1<E ∧ x+1<L ∧
        Q1127161716OrdinaryNinePrefix.OrdinaryNinePorts Q L (x+1) ∧
        Q1127161716OrdinaryNinePrefix.OrdinaryNineStepProfile Q L (x+1) ∧
        (
        (NineRunState (columnSum a A) (columnSum e E) u A E L
            (12+r) (alternatingPhase 4 r) ∧
          OutgoingNineProfile u L x ∧
          FirstFourPhaseProfile (columnSum a A) (columnSum e E) A E
            (12+r) (alternatingPhase 4 r)) ∧
        AfterFourOutgoingProfile u L (x+1) ∧
        AfterFourEProfile (columnSum e E) u E (x+1) ∧
        AfterFourAProfile (columnSum a A) (columnSum e E) u A
          (12+r) (alternatingPhase 4 r)
        ) ∧
        (∀ nextPhase, ¬ NineRunState (columnSum a A) (columnSum e E) u A E L
          (x+1) nextPhase) ∧
        (Q (x+1)=9 → x+2<A ∧ x+2<E ∧ x+2<L ∧
          Q1127161716OrdinaryNinePrefix.OrdinaryNinePorts Q L (x+2) ∧
          Q1127161716OrdinaryNinePrefix.OrdinaryNineStepProfile Q L (x+2) ∧
          AfterFourNineContinuation (columnSum a A) (columnSum e E) u A E L
            (x+1) (alternatingPhase 4 r)) ∧
        (Q (x+1)=9 → x+2<A/2 ∧ 34≤L) ∧
        (Q (x+1)=9 → ∀ nextPhase, ¬ NineRunState (columnSum a A) (columnSum e E) u A E L (x+2) nextPhase) ∧
        (Q (x+1)=9 → u (x+2)=13 →
          u (x+1)=8 ∧ alternatingPhase 4 r=4 ∧
          A=F+1 ∧
          carry (columnSum f F) F=1 ∧
          carry (columnSum a A) A=1 ∧
          carry (columnSum e E) E=1 ∧
          (∀ j, j<A → nextColumns (columnSum f F) F j=columnSum a A j) ∧
          (∀ j, j<E → nextColumns (columnSum a A) A j=columnSum e E j) ∧
          (∀ j, j<L → nextColumns (columnSum e E) E j=u j) ∧
          ElevenSixFourteenSwappedRNineRun.SwappedRFrame
            (columnSum a A) (columnSum e E) u A E L (x+2) 5 ∧
          ∃ n, n<A/2-(x+2) ∧
            ElevenSixFourteenSwappedRNineRun.SwappedRFrame
              (columnSum a A) (columnSum e E) u A E L ((x+2)+n)
              (ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 n) ∧
            (u (((x+2)+n)+1)=4 ∨ u (((x+2)+n)+1)=5) ∧
            (∀ j, j<n → u (((x+2)+j)+1)=9) ∧
            (∀ j, j≤n → ElevenSixFourteenSwappedRNineRun.SwappedRPoint
              (columnSum a A) (columnSum e E) u A E L ((x+2)+j)
              (ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 j)) ∧
            ((((x+2)+n)+1<A/2) ∨
              (((x+2)+n)+1=A/2 ∧
                ElevenSixFourteenSwappedRNineRun.OddCenterExitProfile
                  (columnSum f F) (columnSum a A) (columnSum e E) u
                  F A E L ((x+2)+n)
                  (ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 n))) ∧
            (u (((x+2)+n)+1)=5 →
              ElevenSixFourteenSwappedRNineRun.FiveFollowingProfile
                (columnSum a A) (columnSum e E) u A E L ((x+2)+n)) ∧
            (u (((x+2)+n)+1)=5 →
              Q ((((x+2)+n)+1)+1)=9 →
              ElevenSixFourteenSwappedRFiveNineReturn.FiveNineReturnProfile
                (columnSum a A) (columnSum e E) u A E L ((x+2)+n)) ∧
            (u (((x+2)+n)+1)=5 →
              Q ((((x+2)+n)+1)+1)=9 →
              40+2*r+2*n≤L ∧ 2*x+2*n+14≤L ∧
              r%2=0 ∧ n%2=0 ∧ (((((x+2)+n)+1)+1)+1)%2=0) ∧
            (u (((x+2)+n)+1)=5 →
              (Q ((((x+2)+n)+1)+1)=4 ∨ Q ((((x+2)+n)+1)+1)=9) ∧
              (Q ((((x+2)+n)+1)+1)=4 →
                ElevenSixFourteenSwappedRFiveFourFollowing.FiveFourNextProfile
                (columnSum a A) (columnSum e E) u A E L ((x+2)+n))))
    )
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5=16 → u 10=5 → Q 11=9 →
    ∀ (f a e : Nat → Nat) (F A E : Nat),
      Canonical (orbit 196 (t-3)) f F →
      Canonical (orbit 196 (t-2)) a A →
      Canonical (orbit 196 (t-1)) e E →
      30≤L ∧
      ∃ x r, x=13+r ∧ 13≤x ∧ x<(E-1)/2 ∧ r<(E-1)/2-12 ∧
        NineRunState (columnSum a A) (columnSum e E) u A E L
          (12+r) (alternatingPhase 4 r) ∧
        u x=4 ∧
        (∀ j, 13≤j → j<x → u j=9) ∧
        (∀ j, 13≤j → j≤x → OutgoingNineProfile u L j) ∧
        E=A+1 ∧ L=E+1 ∧
        x+1<A ∧ x+1<E ∧ x+1<L ∧
        Q1127161716OrdinaryNinePrefix.OrdinaryNinePorts Q L (x+1) ∧
        Q1127161716OrdinaryNinePrefix.OrdinaryNineStepProfile Q L (x+1) ∧
        (
        (NineRunState (columnSum a A) (columnSum e E) u A E L
            (12+r) (alternatingPhase 4 r) ∧
          OutgoingNineProfile u L x ∧
          FirstFourPhaseProfile (columnSum a A) (columnSum e E) A E
            (12+r) (alternatingPhase 4 r)) ∧
        AfterFourOutgoingProfile u L (x+1) ∧
        AfterFourEProfile (columnSum e E) u E (x+1) ∧
        AfterFourAProfile (columnSum a A) (columnSum e E) u A
          (12+r) (alternatingPhase 4 r)
        ) ∧
        (∀ nextPhase, ¬ NineRunState (columnSum a A) (columnSum e E) u A E L
          (x+1) nextPhase) ∧
        (Q (x+1)=9 → x+2<A ∧ x+2<E ∧ x+2<L ∧
          Q1127161716OrdinaryNinePrefix.OrdinaryNinePorts Q L (x+2) ∧
          Q1127161716OrdinaryNinePrefix.OrdinaryNineStepProfile Q L (x+2) ∧
          AfterFourNineContinuation (columnSum a A) (columnSum e E) u A E L
            (x+1) (alternatingPhase 4 r)) ∧
        (Q (x+1)=9 → x+2<A/2 ∧ 34≤L) ∧
        (Q (x+1)=9 → ∀ nextPhase, ¬ NineRunState (columnSum a A) (columnSum e E) u A E L (x+2) nextPhase) ∧
        (Q (x+1)=9 → u (x+2)=13 →
          u (x+1)=8 ∧ alternatingPhase 4 r=4 ∧
          A=F+1 ∧
          carry (columnSum f F) F=1 ∧
          carry (columnSum a A) A=1 ∧
          carry (columnSum e E) E=1 ∧
          (∀ j, j<A → nextColumns (columnSum f F) F j=columnSum a A j) ∧
          (∀ j, j<E → nextColumns (columnSum a A) A j=columnSum e E j) ∧
          (∀ j, j<L → nextColumns (columnSum e E) E j=u j) ∧
          ElevenSixFourteenSwappedRNineRun.SwappedRFrame
            (columnSum a A) (columnSum e E) u A E L (x+2) 5 ∧
          ∃ n, n<A/2-(x+2) ∧
            ElevenSixFourteenSwappedRNineRun.SwappedRFrame
              (columnSum a A) (columnSum e E) u A E L ((x+2)+n)
              (ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 n) ∧
            (u (((x+2)+n)+1)=4 ∨ u (((x+2)+n)+1)=5) ∧
            (∀ j, j<n → u (((x+2)+j)+1)=9) ∧
            (∀ j, j≤n → ElevenSixFourteenSwappedRNineRun.SwappedRPoint
              (columnSum a A) (columnSum e E) u A E L ((x+2)+j)
              (ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 j)) ∧
            ((((x+2)+n)+1<A/2) ∨
              (((x+2)+n)+1=A/2 ∧
                ElevenSixFourteenSwappedRNineRun.OddCenterExitProfile
                  (columnSum f F) (columnSum a A) (columnSum e E) u
                  F A E L ((x+2)+n)
                  (ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 n))) ∧
            (u (((x+2)+n)+1)=5 →
              ElevenSixFourteenSwappedRNineRun.FiveFollowingProfile
                (columnSum a A) (columnSum e E) u A E L ((x+2)+n)) ∧
            (u (((x+2)+n)+1)=5 →
              Q ((((x+2)+n)+1)+1)=9 →
              ElevenSixFourteenSwappedRFiveNineReturn.FiveNineReturnProfile
                (columnSum a A) (columnSum e E) u A E L ((x+2)+n)) ∧
            (u (((x+2)+n)+1)=5 →
              Q ((((x+2)+n)+1)+1)=9 →
              40+2*r+2*n≤L ∧ 2*x+2*n+14≤L ∧
              r%2=0 ∧ n%2=0 ∧ (((((x+2)+n)+1)+1)+1)%2=0) ∧
            (u (((x+2)+n)+1)=5 →
              (Q ((((x+2)+n)+1)+1)=4 ∨ Q ((((x+2)+n)+1)+1)=9) ∧
              (Q ((((x+2)+n)+1)+1)=4 →
                ElevenSixFourteenSwappedRFiveFourFollowing.FiveFourNextProfile
                (columnSum a A) (columnSum e E) u A E L ((x+2)+n))) ∧
            (u (((x+2)+n)+1)=5 →
             (let i := ((x+2)+n);
                  (let Q := nextColumns (nextColumns (nextColumns u L) L) L
                   let j := (i+1)+1
                   let m := j+1
                   let k := m+1
                   Q j=4 → Q m=9 →
                   (let S := nextColumns Q L
                    let Z := nextColumns S (L+1)
                    ∃ t, k≤t ∧ t<L ∧ (Q t=10 ∨ Q t=11 ∨ Q t=14) ∧
                      Q (t-1)=9 ∧ carry Q t=0 ∧ carry Q (L-(t-1))=1 ∧
                      carry S t=1 ∧ carry S (L+1-t)=0 ∧
                      carry Z t=1 ∧ carry Z (L+1-t)=0 ∧
                      (∀ p, k≤p → p<t → Q p=9))))))
    )
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5=16 → u 10=5 → Q 11=9 →
    ∀ (f a e : Nat → Nat) (F A E : Nat),
      Canonical (orbit 196 (t-3)) f F →
      Canonical (orbit 196 (t-2)) a A →
      Canonical (orbit 196 (t-1)) e E →
      30≤L ∧
      ∃ x r, x=13+r ∧ 13≤x ∧ x<(E-1)/2 ∧ r<(E-1)/2-12 ∧
        NineRunState (columnSum a A) (columnSum e E) u A E L
          (12+r) (alternatingPhase 4 r) ∧
        u x=4 ∧
        (∀ j, 13≤j → j<x → u j=9) ∧
        (∀ j, 13≤j → j≤x → OutgoingNineProfile u L j) ∧
        E=A+1 ∧ L=E+1 ∧
        x+1<A ∧ x+1<E ∧ x+1<L ∧
        Q1127161716OrdinaryNinePrefix.OrdinaryNinePorts Q L (x+1) ∧
        Q1127161716OrdinaryNinePrefix.OrdinaryNineStepProfile Q L (x+1) ∧
        (
        (NineRunState (columnSum a A) (columnSum e E) u A E L
            (12+r) (alternatingPhase 4 r) ∧
          OutgoingNineProfile u L x ∧
          FirstFourPhaseProfile (columnSum a A) (columnSum e E) A E
            (12+r) (alternatingPhase 4 r)) ∧
        AfterFourOutgoingProfile u L (x+1) ∧
        AfterFourEProfile (columnSum e E) u E (x+1) ∧
        AfterFourAProfile (columnSum a A) (columnSum e E) u A
          (12+r) (alternatingPhase 4 r)
        ) ∧
        (∀ nextPhase, ¬ NineRunState (columnSum a A) (columnSum e E) u A E L
          (x+1) nextPhase) ∧
        (Q (x+1)=9 → x+2<A ∧ x+2<E ∧ x+2<L ∧
          Q1127161716OrdinaryNinePrefix.OrdinaryNinePorts Q L (x+2) ∧
          Q1127161716OrdinaryNinePrefix.OrdinaryNineStepProfile Q L (x+2) ∧
          AfterFourNineContinuation (columnSum a A) (columnSum e E) u A E L
            (x+1) (alternatingPhase 4 r)) ∧
        (Q (x+1)=9 → x+2<A/2 ∧ 34≤L) ∧
        (Q (x+1)=9 → ∀ nextPhase, ¬ NineRunState (columnSum a A) (columnSum e E) u A E L (x+2) nextPhase) ∧
        (Q (x+1)=9 → u (x+2)=13 →
          u (x+1)=8 ∧ alternatingPhase 4 r=4 ∧
          A=F+1 ∧
          carry (columnSum f F) F=1 ∧
          carry (columnSum a A) A=1 ∧
          carry (columnSum e E) E=1 ∧
          (∀ j, j<A → nextColumns (columnSum f F) F j=columnSum a A j) ∧
          (∀ j, j<E → nextColumns (columnSum a A) A j=columnSum e E j) ∧
          (∀ j, j<L → nextColumns (columnSum e E) E j=u j) ∧
          ElevenSixFourteenSwappedRNineRun.SwappedRFrame
            (columnSum a A) (columnSum e E) u A E L (x+2) 5 ∧
          ∃ n, n<A/2-(x+2) ∧
            ElevenSixFourteenSwappedRNineRun.SwappedRFrame
              (columnSum a A) (columnSum e E) u A E L ((x+2)+n)
              (ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 n) ∧
            (u (((x+2)+n)+1)=4 ∨ u (((x+2)+n)+1)=5) ∧
            (∀ j, j<n → u (((x+2)+j)+1)=9) ∧
            (∀ j, j≤n → ElevenSixFourteenSwappedRNineRun.SwappedRPoint
              (columnSum a A) (columnSum e E) u A E L ((x+2)+j)
              (ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 j)) ∧
            ((((x+2)+n)+1<A/2) ∨
              (((x+2)+n)+1=A/2 ∧
                ElevenSixFourteenSwappedRNineRun.OddCenterExitProfile
                  (columnSum f F) (columnSum a A) (columnSum e E) u
                  F A E L ((x+2)+n)
                  (ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 n))) ∧
            (u (((x+2)+n)+1)=5 →
              ElevenSixFourteenSwappedRNineRun.FiveFollowingProfile
                (columnSum a A) (columnSum e E) u A E L ((x+2)+n)) ∧
            (u (((x+2)+n)+1)=5 →
              Q ((((x+2)+n)+1)+1)=9 →
              ElevenSixFourteenSwappedRFiveNineReturn.FiveNineReturnProfile
                (columnSum a A) (columnSum e E) u A E L ((x+2)+n)) ∧
            (u (((x+2)+n)+1)=5 →
              Q ((((x+2)+n)+1)+1)=9 →
              40+2*r+2*n≤L ∧ 2*x+2*n+14≤L ∧
              r%2=0 ∧ n%2=0 ∧ (((((x+2)+n)+1)+1)+1)%2=0) ∧
            (u (((x+2)+n)+1)=5 →
              (Q ((((x+2)+n)+1)+1)=4 ∨ Q ((((x+2)+n)+1)+1)=9) ∧
              (Q ((((x+2)+n)+1)+1)=4 →
                ElevenSixFourteenSwappedRFiveFourFollowing.FiveFourNextProfile
                (columnSum a A) (columnSum e E) u A E L ((x+2)+n))) ∧
            (u (((x+2)+n)+1)=5 →
             (let i := ((x+2)+n);
                  (let Q := nextColumns (nextColumns (nextColumns u L) L) L
                   let j := (i+1)+1
                   let m := j+1
                   let k := m+1
                   Q j=4 → Q m=9 →
                   (let S := nextColumns Q L
                    let Z := nextColumns S (L+1)
                    ∃ t, k≤t ∧ t<L ∧ (Q t=10 ∨ Q t=11 ∨ Q t=14) ∧
                      Q (t-1)=9 ∧ carry Q t=0 ∧ carry Q (L-(t-1))=1 ∧
                      carry S t=1 ∧ carry S (L+1-t)=0 ∧
                      carry Z t=1 ∧ carry Z (L+1-t)=0 ∧
                      (∀ p, k≤p → p<t → Q p=9))))) ∧
            (u (((x+2)+n)+1)=5 →
             (let i := ((x+2)+n);
              let j := (i+1)+1
              let m := j+1
              let k := m+1
              Q j=4 → Q m=9 →
              (
                 u k=9 ∧ T k=9 ∧ R k=9 ∧ Q k=9 ∧
                 carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=1 ∧
                 carry u (k+1)=0 ∧ carry T (k+1)=1 ∧ carry R (k+1)=0 ∧
                 (columnSum e E) k=8 ∧ carry (columnSum e E) k=1 ∧ carry (columnSum e E) (E-k)=0 ∧ carry (columnSum e E) (k+1)=0 ∧
                 (columnSum a A) k=3+9*carry (columnSum a A) (A-k) ∧ carry (columnSum a A) (k+1)=carry (columnSum a A) (A-k) ∧
                 carry (columnSum a A) (A-k)≤1 ∧ carry (columnSum a A) k=carry (columnSum a A) (A-m) ∧
                 ((columnSum a A) m=5 ∨ (columnSum a A) m=14) ∧ carry (columnSum a A) (A-m)≤1
              ) ∧ (
                  let S := nextColumns Q L
                  let Z := nextColumns S (L+1)
                  ∀ selected, (k≤selected ∧ selected<L ∧ (Q selected=10 ∨ Q selected=11 ∨ Q selected=14) ∧
                    Q (selected-1)=9 ∧ carry Q selected=0 ∧ carry Q (L-(selected-1))=1 ∧
                    carry S selected=1 ∧ carry S (L+1-selected)=0 ∧
                    carry Z selected=1 ∧ carry Z (L+1-selected)=0 ∧
                    (∀ p, k≤p → p<selected → Q p=9)) → k<selected ∧ ∃ pairCount, MirroredPairedStop (columnSum e E) u E L k selected pairCount
              ))))
    ) := by
  have hparent :=
    ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourMirroredInlet.actual196_q_sixteen_five_nine_swapped_r_five_four_mirrored_inlet
      t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal
  let u := columnSum d L
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  change carry u L=0 at hcU
  change carry T L=0 at hcT
  change carry R L=0 at hcR
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hd
  have hZero : u 0=1 := by
    have hx := congrArg (fun w : List Nat => w.getD 0 0) hp
    exact hx
  have hOne : u 1=7 := by
    have hx := congrArg (fun w : List Nat => w.getD 1 0) hp
    exact hx
  have hTTwo : carry T 2=1 :=
    prefix_one_seven_t_carry_two u L hu (by omega) hcU hZero hOne
  refine ⟨hparent.1,?_⟩
  dsimp only
  intro h16 hU10 hQ11 f a e F A E hf ha he
  change Q 5=16 at h16
  change u 10=5 at hU10
  change Q 11=9 at hQ11
  obtain ⟨hL30,x,r,hxr,hx13,hcenter,hr,hState,hFour,hBefore,hProfiles,
    hEA,hLE,hroomA,hroomE,hroomL,hQPorts,hQProfile,hAfter,hNo,hNext,hSecondGap,hNoSecond,hRun⟩ :=
    hparent.2 h16 hU10 hQ11 f a e F A E hf ha he
  refine ⟨hL30,x,r,hxr,hx13,hcenter,hr,hState,hFour,hBefore,hProfiles,
    hEA,hLE,hroomA,hroomE,hroomL,hQPorts,hQProfile,hAfter,hNo,hNext,hSecondGap,hNoSecond,?_⟩
  intro hQNextNine hThirteen
  obtain ⟨hEightSeed,hPhaseFour,hFA,hfg,hag,heg,hfa,hae,heu,hFrame,
    n,hn,hFrameN,hExit,hEarlier,hPoints,hTerminal,hFiveFollowing,hReturned,hReturnedWidth,hFourFollowing,hMirrored,hAllInlet⟩ :=
    hRun hQNextNine hThirteen
  refine ⟨hEightSeed,hPhaseFour,hFA,hfg,hag,heg,hfa,hae,heu,hFrame,
    n,hn,hFrameN,hExit,hEarlier,hPoints,hTerminal,hFiveFollowing,hReturned,hReturnedWidth,hFourFollowing,hMirrored,?_⟩
  intro hFive
  let i := ((x+2)+n)
  let j := (i+1)+1
  let m := j+1
  let k := m+1
  intro hQFour hQNine
  obtain ⟨hInlet,hOldSelected⟩ := hAllInlet hFive hQFour hQNine
  refine ⟨hInlet,?_⟩
  intro selected hSelectedExit
  have hStrict : k<selected := hOldSelected selected hSelectedExit
  have hSelected : MirroredSelectedExit u L k selected := hSelectedExit
  have heAdm : Admissible E (columnSum e E) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-1)) e E he
  have hInletCopy := hInlet
  obtain ⟨_hUNine,_hTNine,_hRNine,_hQNine,hUB,hTB,hRB,hUL,hTL,hRL,
    hEValue,_hEL,hEB,hELNext,_hAncestorRest⟩ := hInletCopy
  change columnSum e E k=8 at hEValue
  change carry (columnSum e E) (E-k)=0 at hEB
  change carry (columnSum e E) (k+1)=0 at hELNext
  have hMatched : columnSum e E k=8+9*carry (columnSum e E) (E-k) := by
    simpa only [hEB,Nat.mul_zero,Nat.add_zero] using hEValue
  have hCarry : carry (columnSum e E) (k+1)=carry (columnSum e E) (E-k) :=
    hELNext.trans hEB.symm
  have hPairFrame : MirroredPairFrame (columnSum e E) u E L k :=
    ⟨hMatched,hCarry,hUL,hUB,hTL,hTB,hRL,hRB⟩
  have hPairExit := mirrored_paired_first_non_nine
    (columnSum e E) u E L k k selected heAdm hu hLE heg heu hcU hcT hcR
      hTTwo hPairFrame (Nat.le_succ k) (Nat.succ_le_of_lt hStrict) hSelected
  exact ⟨hStrict,hPairExit.2⟩

#print axioms actual196_q_sixteen_five_nine_swapped_r_five_four_paired_exit

end P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourPairedExit
