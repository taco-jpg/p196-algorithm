import P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourPairedThirteenReturn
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

example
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
        (
  ((alternatingPhase 4 r) = 4 ∨ (alternatingPhase 4 r) = 5) ∧
  (columnSum a A) (12+r) = (alternatingPhase 4 r) + 9 * carry (columnSum a A) (A-(12+r)) ∧
  carry (columnSum a A) ((12+r)+1) = carry (columnSum a A) (A-(12+r)) ∧
  (columnSum e E) (12+r) = 9 ∧ carry (columnSum e E) ((12+r)+1) = 0 ∧
  carry (columnSum e E) (E-(12+r)) = 1 ∧ carry (columnSum e E) (E-((12+r)+1)) = 1 ∧
  carry u ((12+r)+1) = 1 ∧ carry u (L-((12+r)+1)) = 0 ∧
  carry (nextColumns u L) ((12+r)+1) = 0 ∧
  carry (nextColumns u L) (L-((12+r)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) ((12+r)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((12+r)+1)) = 1
        ) ∧
        u x=4 ∧
        (∀ j, 13≤j → j<x → u j=9) ∧
        (∀ j, 13≤j → j≤x → (
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u j = 4 ∨ u j = 9) ∧
  carry u (L-(j+1)) = 0 ∧ T j = 9 ∧ carry T (L-(j+1)) = 1 ∧
  R j = 9 ∧ carry R (L-(j+1)) = 1 ∧ Q j = 9 ∧
  carry T (j+1) = 0 ∧ carry R (j+1) = 0 ∧
  ((u j = 4 ∧ carry u (j+1) = 0) ∨
   (u j = 9 ∧ carry u (j+1) = 1))
        ))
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
        (
  ((alternatingPhase 4 r) = 4 ∨ (alternatingPhase 4 r) = 5) ∧
  (columnSum a A) (12+r) = (alternatingPhase 4 r) + 9 * carry (columnSum a A) (A-(12+r)) ∧
  carry (columnSum a A) ((12+r)+1) = carry (columnSum a A) (A-(12+r)) ∧
  (columnSum e E) (12+r) = 9 ∧ carry (columnSum e E) ((12+r)+1) = 0 ∧
  carry (columnSum e E) (E-(12+r)) = 1 ∧ carry (columnSum e E) (E-((12+r)+1)) = 1 ∧
  carry u ((12+r)+1) = 1 ∧ carry u (L-((12+r)+1)) = 0 ∧
  carry (nextColumns u L) ((12+r)+1) = 0 ∧
  carry (nextColumns u L) (L-((12+r)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) ((12+r)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((12+r)+1)) = 1
        ) ∧
        u x=4 ∧
        (∀ j, 13≤j → j<x → u j=9) ∧
        (∀ j, 13≤j → j≤x → (
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u j = 4 ∨ u j = 9) ∧
  carry u (L-(j+1)) = 0 ∧ T j = 9 ∧ carry T (L-(j+1)) = 1 ∧
  R j = 9 ∧ carry R (L-(j+1)) = 1 ∧ Q j = 9 ∧
  carry T (j+1) = 0 ∧ carry R (j+1) = 0 ∧
  ((u j = 4 ∧ carry u (j+1) = 0) ∨
   (u j = 9 ∧ carry u (j+1) = 1))
        )) ∧
        E=A+1 ∧ L=E+1 ∧
        x+1<A ∧ x+1<E ∧ x+1<L ∧
        (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  Q ((x+1)-1)=9 ∧ carry Q (x+1)=1 ∧
  carry Q (L-((x+1)-1))=0 ∧ carry Q (L-(x+1))=0 ∧
  carry s (x+1)=0 ∧ carry s (L+1-(x+1))=1 ∧
  carry z (x+1)=1 ∧ carry z (L+1-(x+1))=0) ∧
        (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  let w := nextColumns z (L+1)
  (Q (x+1)=0 ∨ Q (x+1)=1 ∨ Q (x+1)=2 ∨ Q (x+1)=4 ∨ Q (x+1)=9) ∧
  (Q (x+1)=2 → carry s (L+1-((x+1)+1))=0 ∧ carry z (L+1-((x+1)+1))=0) ∧
  (Q (x+1)=4 → carry s (L+1-((x+1)+1))=1 ∧ carry z (L+1-((x+1)+1))=0) ∧
  (Q (x+1)=9 → carry Q (L-((x+1)+1))=0 ∧ carry s (L+1-((x+1)+1))=1 ∧
    carry z (L+1-((x+1)+1))=0 ∧ s (x+1)=9 ∧ z (x+1)=9 ∧ w (x+1)=9 ∧
    carry Q ((x+1)+1)=1 ∧ carry s ((x+1)+1)=0 ∧ carry z ((x+1)+1)=1))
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
        (
  ((alternatingPhase 4 r) = 4 ∨ (alternatingPhase 4 r) = 5) ∧
  (columnSum a A) (12+r) = (alternatingPhase 4 r) + 9 * carry (columnSum a A) (A-(12+r)) ∧
  carry (columnSum a A) ((12+r)+1) = carry (columnSum a A) (A-(12+r)) ∧
  (columnSum e E) (12+r) = 9 ∧ carry (columnSum e E) ((12+r)+1) = 0 ∧
  carry (columnSum e E) (E-(12+r)) = 1 ∧ carry (columnSum e E) (E-((12+r)+1)) = 1 ∧
  carry u ((12+r)+1) = 1 ∧ carry u (L-((12+r)+1)) = 0 ∧
  carry (nextColumns u L) ((12+r)+1) = 0 ∧
  carry (nextColumns u L) (L-((12+r)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) ((12+r)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((12+r)+1)) = 1
        ) ∧
        u x=4 ∧
        (∀ j, 13≤j → j<x → u j=9) ∧
        (∀ j, 13≤j → j≤x → (
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u j = 4 ∨ u j = 9) ∧
  carry u (L-(j+1)) = 0 ∧ T j = 9 ∧ carry T (L-(j+1)) = 1 ∧
  R j = 9 ∧ carry R (L-(j+1)) = 1 ∧ Q j = 9 ∧
  carry T (j+1) = 0 ∧ carry R (j+1) = 0 ∧
  ((u j = 4 ∧ carry u (j+1) = 0) ∨
   (u j = 9 ∧ carry u (j+1) = 1))
        )) ∧
        E=A+1 ∧ L=E+1 ∧
        x+1<A ∧ x+1<E ∧ x+1<L ∧
        (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  Q ((x+1)-1)=9 ∧ carry Q (x+1)=1 ∧
  carry Q (L-((x+1)-1))=0 ∧ carry Q (L-(x+1))=0 ∧
  carry s (x+1)=0 ∧ carry s (L+1-(x+1))=1 ∧
  carry z (x+1)=1 ∧ carry z (L+1-(x+1))=0) ∧
        (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  let w := nextColumns z (L+1)
  (Q (x+1)=0 ∨ Q (x+1)=1 ∨ Q (x+1)=2 ∨ Q (x+1)=4 ∨ Q (x+1)=9) ∧
  (Q (x+1)=2 → carry s (L+1-((x+1)+1))=0 ∧ carry z (L+1-((x+1)+1))=0) ∧
  (Q (x+1)=4 → carry s (L+1-((x+1)+1))=1 ∧ carry z (L+1-((x+1)+1))=0) ∧
  (Q (x+1)=9 → carry Q (L-((x+1)+1))=0 ∧ carry s (L+1-((x+1)+1))=1 ∧
    carry z (L+1-((x+1)+1))=0 ∧ s (x+1)=9 ∧ z (x+1)=9 ∧ w (x+1)=9 ∧
    carry Q ((x+1)+1)=1 ∧ carry s ((x+1)+1)=0 ∧ carry z ((x+1)+1)=1)) ∧
        (
        ((((alternatingPhase 4 r) = 4 ∨ (alternatingPhase 4 r) = 5) ∧
  (columnSum a A) (12+r) = (alternatingPhase 4 r) + 9 * carry (columnSum a A) (A-(12+r)) ∧
  carry (columnSum a A) ((12+r)+1) = carry (columnSum a A) (A-(12+r)) ∧
  (columnSum e E) (12+r) = 9 ∧ carry (columnSum e E) ((12+r)+1) = 0 ∧
  carry (columnSum e E) (E-(12+r)) = 1 ∧ carry (columnSum e E) (E-((12+r)+1)) = 1 ∧
  carry u ((12+r)+1) = 1 ∧ carry u (L-((12+r)+1)) = 0 ∧
  carry (nextColumns u L) ((12+r)+1) = 0 ∧
  carry (nextColumns u L) (L-((12+r)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) ((12+r)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((12+r)+1)) = 1) ∧
          (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u x = 4 ∨ u x = 9) ∧
  carry u (L-(x+1)) = 0 ∧ T x = 9 ∧ carry T (L-(x+1)) = 1 ∧
  R x = 9 ∧ carry R (L-(x+1)) = 1 ∧ Q x = 9 ∧
  carry T (x+1) = 0 ∧ carry R (x+1) = 0 ∧
  ((u x = 4 ∧ carry u (x+1) = 0) ∨
   (u x = 9 ∧ carry u (x+1) = 1))) ∧
          ((columnSum e E) ((12+r)+1) = 14 ∧ carry (columnSum e E) (((12+r)+1)+1) = 1 ∧
  carry (columnSum e E) (E-((12+r)+1)) = 1 ∧ carry (columnSum e E) (E-(((12+r)+1)+1)) ≤ 1 ∧
  carry (columnSum a A) ((12+r)+1) ≤ 1 ∧ carry (columnSum a A) (A-((12+r)+1)) ≤ 1 ∧
  carry (columnSum a A) (((12+r)+1)+1) ≤ 1 ∧ carry (columnSum a A) (A-(((12+r)+1)+1)) ≤ 1 ∧
  (((alternatingPhase 4 r) = 4 ∧ (columnSum a A) (12+r) = 4 ∧ (columnSum a A) ((12+r)+1) = 9 ∧
      carry (columnSum a A) ((12+r)+1) = 0 ∧ carry (columnSum a A) (A-(12+r)) = 0 ∧
      carry (columnSum a A) (A-((12+r)+1)) = 1 ∧ carry (columnSum a A) (((12+r)+1)+1) = 0 ∧
      carry (columnSum a A) (A-(((12+r)+1)+1)) = 1 ∧ ((12+r)+1)+1 < A) ∨
   ((alternatingPhase 4 r) = 5 ∧ (columnSum a A) (12+r) = 5 ∧ (columnSum a A) ((12+r)+1) = 9 ∧
      carry (columnSum a A) ((12+r)+1) = 0 ∧ carry (columnSum a A) (A-(12+r)) = 0 ∧
      carry (columnSum a A) (A-((12+r)+1)) = 0 ∧ carry (columnSum a A) (((12+r)+1)+1) = 0 ∧
      carry (columnSum a A) (A-(((12+r)+1)+1)) = 0 ∧ ((12+r)+1)+1 < A) ∨
   ((alternatingPhase 4 r) = 5 ∧ (columnSum a A) ((12+r)+1) = 18 ∧ carry (columnSum a A) (A-((12+r)+1)) = 1 ∧
      carry (columnSum a A) (((12+r)+1)+1) = 1 ∧ (columnSum a A) (12+r) = 5 + 9 * carry (columnSum a A) ((12+r)+1))))) ∧
        (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-((x+1)+1))
  let theta := carry T (L-((x+1)+1))
  let phi := carry R (L-((x+1)+1))
  (u (x+1)=4 ∨ u (x+1)=7 ∨ u (x+1)=8) ∧ carry u ((x+1)+1)=0 ∧
  ((u (x+1)=4 ∧ T (x+1)=9 ∧ R (x+1)=9 ∧ Q (x+1)=9 ∧ eta=1 ∧ theta=1 ∧ phi=1 ∧ carry T ((x+1)+1)=0 ∧ carry R ((x+1)+1)=0) ∨
   (u (x+1)=7 ∧ T (x+1)=14 ∧ R (x+1)=9 ∧ Q (x+1)=9 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=0) ∨
   (u (x+1)=7 ∧ T (x+1)=15 ∧ R (x+1)=10 ∧ Q (x+1)=0 ∧ eta=1 ∧ theta=0 ∧ phi=0 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=7 ∧ T (x+1)=15 ∧ R (x+1)=10 ∧ Q (x+1)=1 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=7 ∧ T (x+1)=15 ∧ R (x+1)=11 ∧ Q (x+1)=2 ∧ eta=1 ∧ theta=1 ∧ phi=0 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=8 ∧ T (x+1)=16 ∧ R (x+1)=12 ∧ Q (x+1)=4 ∧ eta=0 ∧ theta=0 ∧ phi=0 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=8 ∧ T (x+1)=17 ∧ R (x+1)=14 ∧ Q (x+1)=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1))) ∧
        ((u (x+1)=4 → (columnSum e E) (x+1)=9 ∧ carry (columnSum e E) (E-(x+1))=0 ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) ((x+1)+1)=1) ∧
  (u (x+1)=7 → ((columnSum e E) (x+1)=2 ∧ carry (columnSum e E) (E-(x+1))=0 ∧ carry (columnSum e E) ((x+1)+1)=0) ∨
    ((columnSum e E) (x+1)=11 ∧ carry (columnSum e E) (E-(x+1))=1 ∧ carry (columnSum e E) ((x+1)+1)=1)) ∧
  (u (x+1)=8 → ((columnSum e E) (x+1)=3 ∧ carry (columnSum e E) (E-(x+1))=0 ∧ carry (columnSum e E) ((x+1)+1)=0) ∨
    ((columnSum e E) (x+1)=12 ∧ carry (columnSum e E) (E-(x+1))=1 ∧ carry (columnSum e E) ((x+1)+1)=1))) ∧
        (let j := (12+r)+1
  let z := j+1
  ((alternatingPhase 4 r)=4 →
    (u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=9 ∧ carry (columnSum a A) (z+1)=0 ∧ carry (columnSum a A) (A-(z+1))=1) ∨
    (u z=7 ∧ (columnSum e E) z=2 ∧ (columnSum a A) z=12 ∧ carry (columnSum a A) (z+1)=1) ∨
    (u z=8 ∧ (columnSum e E) z=3 ∧ (columnSum a A) z=13 ∧ carry (columnSum a A) (z+1)=1)) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) j=9 →
    (u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=0 ∧ carry (columnSum a A) (z+1)=0) ∨
    (u z=7 ∧ (columnSum e E) z=11 ∧ (columnSum a A) z=2 ∧ carry (columnSum a A) (z+1)=0) ∨
    (u z=8 ∧ (columnSum e E) z=12 ∧ (columnSum a A) z=3 ∧ carry (columnSum a A) (z+1)=0)) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) j=18 →
    (carry (columnSum a A) (A-z)=0 ∧
      ((u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=0 ∧ carry (columnSum a A) (z+1)=0) ∨
       (u z=7 ∧ (columnSum e E) z=11 ∧ (columnSum a A) z=2 ∧ carry (columnSum a A) (z+1)=0) ∨
       (u z=8 ∧ (columnSum e E) z=12 ∧ (columnSum a A) z=3 ∧ carry (columnSum a A) (z+1)=0))) ∨
    (carry (columnSum a A) (A-z)=1 ∧
      ((u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=9 ∧ carry (columnSum a A) (z+1)=1 ∧ carry (columnSum a A) (A-(z+1))=1) ∨
       (u z=7 ∧ (columnSum e E) z=11 ∧ (columnSum a A) z=11 ∧ carry (columnSum a A) (z+1)=1) ∨
       (u z=8 ∧ (columnSum e E) z=12 ∧ (columnSum a A) z=12 ∧ carry (columnSum a A) (z+1)=1)))))
        ) ∧
        (∀ nextPhase, ¬ ((nextPhase = 4 ∨ nextPhase = 5) ∧
  (columnSum a A) (x+1) = nextPhase + 9 * carry (columnSum a A) (A-(x+1)) ∧
  carry (columnSum a A) ((x+1)+1) = carry (columnSum a A) (A-(x+1)) ∧
  (columnSum e E) (x+1) = 9 ∧ carry (columnSum e E) ((x+1)+1) = 0 ∧
  carry (columnSum e E) (E-(x+1)) = 1 ∧ carry (columnSum e E) (E-((x+1)+1)) = 1 ∧
  carry u ((x+1)+1) = 1 ∧ carry u (L-((x+1)+1)) = 0 ∧
  carry (nextColumns u L) ((x+1)+1) = 0 ∧
  carry (nextColumns u L) (L-((x+1)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) ((x+1)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((x+1)+1)) = 1))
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
        (
  ((alternatingPhase 4 r) = 4 ∨ (alternatingPhase 4 r) = 5) ∧
  (columnSum a A) (12+r) = (alternatingPhase 4 r) + 9 * carry (columnSum a A) (A-(12+r)) ∧
  carry (columnSum a A) ((12+r)+1) = carry (columnSum a A) (A-(12+r)) ∧
  (columnSum e E) (12+r) = 9 ∧ carry (columnSum e E) ((12+r)+1) = 0 ∧
  carry (columnSum e E) (E-(12+r)) = 1 ∧ carry (columnSum e E) (E-((12+r)+1)) = 1 ∧
  carry u ((12+r)+1) = 1 ∧ carry u (L-((12+r)+1)) = 0 ∧
  carry (nextColumns u L) ((12+r)+1) = 0 ∧
  carry (nextColumns u L) (L-((12+r)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) ((12+r)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((12+r)+1)) = 1
        ) ∧
        u x=4 ∧
        (∀ j, 13≤j → j<x → u j=9) ∧
        (∀ j, 13≤j → j≤x → (
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u j = 4 ∨ u j = 9) ∧
  carry u (L-(j+1)) = 0 ∧ T j = 9 ∧ carry T (L-(j+1)) = 1 ∧
  R j = 9 ∧ carry R (L-(j+1)) = 1 ∧ Q j = 9 ∧
  carry T (j+1) = 0 ∧ carry R (j+1) = 0 ∧
  ((u j = 4 ∧ carry u (j+1) = 0) ∨
   (u j = 9 ∧ carry u (j+1) = 1))
        )) ∧
        E=A+1 ∧ L=E+1 ∧
        x+1<A ∧ x+1<E ∧ x+1<L ∧
        (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  Q ((x+1)-1)=9 ∧ carry Q (x+1)=1 ∧
  carry Q (L-((x+1)-1))=0 ∧ carry Q (L-(x+1))=0 ∧
  carry s (x+1)=0 ∧ carry s (L+1-(x+1))=1 ∧
  carry z (x+1)=1 ∧ carry z (L+1-(x+1))=0) ∧
        (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  let w := nextColumns z (L+1)
  (Q (x+1)=0 ∨ Q (x+1)=1 ∨ Q (x+1)=2 ∨ Q (x+1)=4 ∨ Q (x+1)=9) ∧
  (Q (x+1)=2 → carry s (L+1-((x+1)+1))=0 ∧ carry z (L+1-((x+1)+1))=0) ∧
  (Q (x+1)=4 → carry s (L+1-((x+1)+1))=1 ∧ carry z (L+1-((x+1)+1))=0) ∧
  (Q (x+1)=9 → carry Q (L-((x+1)+1))=0 ∧ carry s (L+1-((x+1)+1))=1 ∧
    carry z (L+1-((x+1)+1))=0 ∧ s (x+1)=9 ∧ z (x+1)=9 ∧ w (x+1)=9 ∧
    carry Q ((x+1)+1)=1 ∧ carry s ((x+1)+1)=0 ∧ carry z ((x+1)+1)=1)) ∧
        (
        ((((alternatingPhase 4 r) = 4 ∨ (alternatingPhase 4 r) = 5) ∧
  (columnSum a A) (12+r) = (alternatingPhase 4 r) + 9 * carry (columnSum a A) (A-(12+r)) ∧
  carry (columnSum a A) ((12+r)+1) = carry (columnSum a A) (A-(12+r)) ∧
  (columnSum e E) (12+r) = 9 ∧ carry (columnSum e E) ((12+r)+1) = 0 ∧
  carry (columnSum e E) (E-(12+r)) = 1 ∧ carry (columnSum e E) (E-((12+r)+1)) = 1 ∧
  carry u ((12+r)+1) = 1 ∧ carry u (L-((12+r)+1)) = 0 ∧
  carry (nextColumns u L) ((12+r)+1) = 0 ∧
  carry (nextColumns u L) (L-((12+r)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) ((12+r)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((12+r)+1)) = 1) ∧
          (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u x = 4 ∨ u x = 9) ∧
  carry u (L-(x+1)) = 0 ∧ T x = 9 ∧ carry T (L-(x+1)) = 1 ∧
  R x = 9 ∧ carry R (L-(x+1)) = 1 ∧ Q x = 9 ∧
  carry T (x+1) = 0 ∧ carry R (x+1) = 0 ∧
  ((u x = 4 ∧ carry u (x+1) = 0) ∨
   (u x = 9 ∧ carry u (x+1) = 1))) ∧
          ((columnSum e E) ((12+r)+1) = 14 ∧ carry (columnSum e E) (((12+r)+1)+1) = 1 ∧
  carry (columnSum e E) (E-((12+r)+1)) = 1 ∧ carry (columnSum e E) (E-(((12+r)+1)+1)) ≤ 1 ∧
  carry (columnSum a A) ((12+r)+1) ≤ 1 ∧ carry (columnSum a A) (A-((12+r)+1)) ≤ 1 ∧
  carry (columnSum a A) (((12+r)+1)+1) ≤ 1 ∧ carry (columnSum a A) (A-(((12+r)+1)+1)) ≤ 1 ∧
  (((alternatingPhase 4 r) = 4 ∧ (columnSum a A) (12+r) = 4 ∧ (columnSum a A) ((12+r)+1) = 9 ∧
      carry (columnSum a A) ((12+r)+1) = 0 ∧ carry (columnSum a A) (A-(12+r)) = 0 ∧
      carry (columnSum a A) (A-((12+r)+1)) = 1 ∧ carry (columnSum a A) (((12+r)+1)+1) = 0 ∧
      carry (columnSum a A) (A-(((12+r)+1)+1)) = 1 ∧ ((12+r)+1)+1 < A) ∨
   ((alternatingPhase 4 r) = 5 ∧ (columnSum a A) (12+r) = 5 ∧ (columnSum a A) ((12+r)+1) = 9 ∧
      carry (columnSum a A) ((12+r)+1) = 0 ∧ carry (columnSum a A) (A-(12+r)) = 0 ∧
      carry (columnSum a A) (A-((12+r)+1)) = 0 ∧ carry (columnSum a A) (((12+r)+1)+1) = 0 ∧
      carry (columnSum a A) (A-(((12+r)+1)+1)) = 0 ∧ ((12+r)+1)+1 < A) ∨
   ((alternatingPhase 4 r) = 5 ∧ (columnSum a A) ((12+r)+1) = 18 ∧ carry (columnSum a A) (A-((12+r)+1)) = 1 ∧
      carry (columnSum a A) (((12+r)+1)+1) = 1 ∧ (columnSum a A) (12+r) = 5 + 9 * carry (columnSum a A) ((12+r)+1))))) ∧
        (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-((x+1)+1))
  let theta := carry T (L-((x+1)+1))
  let phi := carry R (L-((x+1)+1))
  (u (x+1)=4 ∨ u (x+1)=7 ∨ u (x+1)=8) ∧ carry u ((x+1)+1)=0 ∧
  ((u (x+1)=4 ∧ T (x+1)=9 ∧ R (x+1)=9 ∧ Q (x+1)=9 ∧ eta=1 ∧ theta=1 ∧ phi=1 ∧ carry T ((x+1)+1)=0 ∧ carry R ((x+1)+1)=0) ∨
   (u (x+1)=7 ∧ T (x+1)=14 ∧ R (x+1)=9 ∧ Q (x+1)=9 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=0) ∨
   (u (x+1)=7 ∧ T (x+1)=15 ∧ R (x+1)=10 ∧ Q (x+1)=0 ∧ eta=1 ∧ theta=0 ∧ phi=0 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=7 ∧ T (x+1)=15 ∧ R (x+1)=10 ∧ Q (x+1)=1 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=7 ∧ T (x+1)=15 ∧ R (x+1)=11 ∧ Q (x+1)=2 ∧ eta=1 ∧ theta=1 ∧ phi=0 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=8 ∧ T (x+1)=16 ∧ R (x+1)=12 ∧ Q (x+1)=4 ∧ eta=0 ∧ theta=0 ∧ phi=0 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=8 ∧ T (x+1)=17 ∧ R (x+1)=14 ∧ Q (x+1)=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1))) ∧
        ((u (x+1)=4 → (columnSum e E) (x+1)=9 ∧ carry (columnSum e E) (E-(x+1))=0 ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) ((x+1)+1)=1) ∧
  (u (x+1)=7 → ((columnSum e E) (x+1)=2 ∧ carry (columnSum e E) (E-(x+1))=0 ∧ carry (columnSum e E) ((x+1)+1)=0) ∨
    ((columnSum e E) (x+1)=11 ∧ carry (columnSum e E) (E-(x+1))=1 ∧ carry (columnSum e E) ((x+1)+1)=1)) ∧
  (u (x+1)=8 → ((columnSum e E) (x+1)=3 ∧ carry (columnSum e E) (E-(x+1))=0 ∧ carry (columnSum e E) ((x+1)+1)=0) ∨
    ((columnSum e E) (x+1)=12 ∧ carry (columnSum e E) (E-(x+1))=1 ∧ carry (columnSum e E) ((x+1)+1)=1))) ∧
        (let j := (12+r)+1
  let z := j+1
  ((alternatingPhase 4 r)=4 →
    (u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=9 ∧ carry (columnSum a A) (z+1)=0 ∧ carry (columnSum a A) (A-(z+1))=1) ∨
    (u z=7 ∧ (columnSum e E) z=2 ∧ (columnSum a A) z=12 ∧ carry (columnSum a A) (z+1)=1) ∨
    (u z=8 ∧ (columnSum e E) z=3 ∧ (columnSum a A) z=13 ∧ carry (columnSum a A) (z+1)=1)) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) j=9 →
    (u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=0 ∧ carry (columnSum a A) (z+1)=0) ∨
    (u z=7 ∧ (columnSum e E) z=11 ∧ (columnSum a A) z=2 ∧ carry (columnSum a A) (z+1)=0) ∨
    (u z=8 ∧ (columnSum e E) z=12 ∧ (columnSum a A) z=3 ∧ carry (columnSum a A) (z+1)=0)) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) j=18 →
    (carry (columnSum a A) (A-z)=0 ∧
      ((u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=0 ∧ carry (columnSum a A) (z+1)=0) ∨
       (u z=7 ∧ (columnSum e E) z=11 ∧ (columnSum a A) z=2 ∧ carry (columnSum a A) (z+1)=0) ∨
       (u z=8 ∧ (columnSum e E) z=12 ∧ (columnSum a A) z=3 ∧ carry (columnSum a A) (z+1)=0))) ∨
    (carry (columnSum a A) (A-z)=1 ∧
      ((u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=9 ∧ carry (columnSum a A) (z+1)=1 ∧ carry (columnSum a A) (A-(z+1))=1) ∨
       (u z=7 ∧ (columnSum e E) z=11 ∧ (columnSum a A) z=11 ∧ carry (columnSum a A) (z+1)=1) ∨
       (u z=8 ∧ (columnSum e E) z=12 ∧ (columnSum a A) z=12 ∧ carry (columnSum a A) (z+1)=1)))))
        ) ∧
        (∀ nextPhase, ¬ ((nextPhase = 4 ∨ nextPhase = 5) ∧
  (columnSum a A) (x+1) = nextPhase + 9 * carry (columnSum a A) (A-(x+1)) ∧
  carry (columnSum a A) ((x+1)+1) = carry (columnSum a A) (A-(x+1)) ∧
  (columnSum e E) (x+1) = 9 ∧ carry (columnSum e E) ((x+1)+1) = 0 ∧
  carry (columnSum e E) (E-(x+1)) = 1 ∧ carry (columnSum e E) (E-((x+1)+1)) = 1 ∧
  carry u ((x+1)+1) = 1 ∧ carry u (L-((x+1)+1)) = 0 ∧
  carry (nextColumns u L) ((x+1)+1) = 0 ∧
  carry (nextColumns u L) (L-((x+1)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) ((x+1)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((x+1)+1)) = 1)) ∧
        (Q (x+1)=9 → x+2<A ∧ x+2<E ∧ x+2<L ∧
          (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  Q ((x+2)-1)=9 ∧ carry Q (x+2)=1 ∧
  carry Q (L-((x+2)-1))=0 ∧ carry Q (L-(x+2))=0 ∧
  carry s (x+2)=0 ∧ carry s (L+1-(x+2))=1 ∧
  carry z (x+2)=1 ∧ carry z (L+1-(x+2))=0) ∧
          (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  let w := nextColumns z (L+1)
  (Q (x+2)=0 ∨ Q (x+2)=1 ∨ Q (x+2)=2 ∨ Q (x+2)=4 ∨ Q (x+2)=9) ∧
  (Q (x+2)=2 → carry s (L+1-((x+2)+1))=0 ∧ carry z (L+1-((x+2)+1))=0) ∧
  (Q (x+2)=4 → carry s (L+1-((x+2)+1))=1 ∧ carry z (L+1-((x+2)+1))=0) ∧
  (Q (x+2)=9 → carry Q (L-((x+2)+1))=0 ∧ carry s (L+1-((x+2)+1))=1 ∧
    carry z (L+1-((x+2)+1))=0 ∧ s (x+2)=9 ∧ z (x+2)=9 ∧ w (x+2)=9 ∧
    carry Q ((x+2)+1)=1 ∧ carry s ((x+2)+1)=0 ∧ carry z ((x+2)+1)=1)) ∧
          ((u (x+1)=4 → (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u ((x+1)+1)=9 ∨ u ((x+1)+1)=14 ∨ u ((x+1)+1)=17 ∨ u ((x+1)+1)=18) ∧
    ((u ((x+1)+1)=9 ∧ T ((x+1)+1)=9 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=0) ∨
     (u ((x+1)+1)=14 ∧ T ((x+1)+1)=9 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=0) ∨
     (u ((x+1)+1)=17 ∧ T ((x+1)+1)=14 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=0) ∨
     (u ((x+1)+1)=17 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=0 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=17 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=1 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=17 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=11 ∧ Q ((x+1)+1)=2 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=18 ∧ T ((x+1)+1)=16 ∧ R ((x+1)+1)=12 ∧ Q ((x+1)+1)=4 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=18 ∧ T ((x+1)+1)=17 ∧ R ((x+1)+1)=14 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1))) ∧
    (((u ((x+1)+1)=9 ∧ (columnSum e E) ((x+1)+1)=9 ∧ carry (columnSum e E) (((x+1)+1)+1)=1 ∧ carry (columnSum e E) (E-(((x+1)+1)+1))=0) ∨
   (u ((x+1)+1)=14 ∧ (columnSum e E) ((x+1)+1)=4 ∧ carry (columnSum e E) (((x+1)+1)+1)=0) ∨
   (u ((x+1)+1)=17 ∧ (columnSum e E) ((x+1)+1)=7 ∧ carry (columnSum e E) (((x+1)+1)+1)=0) ∨
   (u ((x+1)+1)=18 ∧ (columnSum e E) ((x+1)+1)=8 ∧ carry (columnSum e E) (((x+1)+1)+1)=0)) ∧
  carry (columnSum e E) (E-((x+1)+1))=0 ∧
  ((alternatingPhase 4 r)=4 → (columnSum a A) ((x+1)+1)=u ((x+1)+1) ∧ carry (columnSum a A) (A-((x+1)+1))=1 ∧ carry (columnSum a A) (((x+1)+1)+1)=u ((x+1)+1)/10 ∧
    (u ((x+1)+1)=9 → carry (columnSum a A) (A-(((x+1)+1)+1))=1)) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) ((x+1)+1)=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1)) ∧
    ((columnSum e E) ((x+1)+1)=9 → carry (columnSum a A) (A-((x+1)+1))=0 → carry (columnSum a A) (A-(((x+1)+1)+1))=0)))) ∧
  (u (x+1)=7 → (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u ((x+1)+1)=7 ∨ u ((x+1)+1)=8) ∧
    ((u ((x+1)+1)=7 ∧ T ((x+1)+1)=14 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=0) ∨
     (u ((x+1)+1)=7 ∧ T ((x+1)+1)=14 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=0 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=7 ∧ T ((x+1)+1)=14 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=1 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=7 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=11 ∧ Q ((x+1)+1)=2 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=7 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=12 ∧ Q ((x+1)+1)=4 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=8 ∧ T ((x+1)+1)=16 ∧ R ((x+1)+1)=14 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1))) ∧
    ((columnSum e E) ((x+1)+1)+2=u ((x+1)+1) ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) (((x+1)+1)+1)=0 ∧
  ((alternatingPhase 4 r)=4 → (columnSum a A) ((x+1)+1)+3=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1))) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) ((x+1)+1)+2=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1))))) ∧
  (u (x+1)=8 → (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u ((x+1)+1)=9 ∨ u ((x+1)+1)=12 ∨ u ((x+1)+1)=13) ∧
    ((u ((x+1)+1)=9 ∧ T ((x+1)+1)=9 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=0 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=12 ∧ T ((x+1)+1)=4 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=0 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=12 ∧ T ((x+1)+1)=4 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=1 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=12 ∧ T ((x+1)+1)=4 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=2 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=12 ∧ T ((x+1)+1)=5 ∧ R ((x+1)+1)=11 ∧ Q ((x+1)+1)=4 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=13 ∧ T ((x+1)+1)=6 ∧ R ((x+1)+1)=14 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1))) ∧
    (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  ((u ((x+1)+1)=9 ∧ (columnSum e E) ((x+1)+1)=6 ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) (((x+1)+1)+1)=0) ∨
   (u ((x+1)+1)=12 ∧ (columnSum e E) ((x+1)+1)=9 ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) (E-(((x+1)+1)+1))=0 ∧ carry (columnSum e E) (((x+1)+1)+1)=0) ∨
   (u ((x+1)+1)=13 ∧ (columnSum e E) ((x+1)+1)=9 ∧ carry (columnSum e E) (E-((x+1)+1))=1 ∧ carry (columnSum e E) (E-(((x+1)+1)+1))=1 ∧ carry (columnSum e E) (((x+1)+1)+1)=0)) ∧
  ((alternatingPhase 4 r)=4 → (columnSum a A) ((x+1)+1)+4=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1))) ∧
  ((alternatingPhase 4 r)=5 → u ((x+1)+1)=9 ∧ T ((x+1)+1)=9 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=0 ∧
    carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧
    carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1 ∧
    (columnSum e E) ((x+1)+1)=6 ∧ (columnSum a A) ((x+1)+1)+3=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1)))))))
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
        (
  ((alternatingPhase 4 r) = 4 ∨ (alternatingPhase 4 r) = 5) ∧
  (columnSum a A) (12+r) = (alternatingPhase 4 r) + 9 * carry (columnSum a A) (A-(12+r)) ∧
  carry (columnSum a A) ((12+r)+1) = carry (columnSum a A) (A-(12+r)) ∧
  (columnSum e E) (12+r) = 9 ∧ carry (columnSum e E) ((12+r)+1) = 0 ∧
  carry (columnSum e E) (E-(12+r)) = 1 ∧ carry (columnSum e E) (E-((12+r)+1)) = 1 ∧
  carry u ((12+r)+1) = 1 ∧ carry u (L-((12+r)+1)) = 0 ∧
  carry (nextColumns u L) ((12+r)+1) = 0 ∧
  carry (nextColumns u L) (L-((12+r)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) ((12+r)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((12+r)+1)) = 1
        ) ∧
        u x=4 ∧
        (∀ j, 13≤j → j<x → u j=9) ∧
        (∀ j, 13≤j → j≤x → (
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u j = 4 ∨ u j = 9) ∧
  carry u (L-(j+1)) = 0 ∧ T j = 9 ∧ carry T (L-(j+1)) = 1 ∧
  R j = 9 ∧ carry R (L-(j+1)) = 1 ∧ Q j = 9 ∧
  carry T (j+1) = 0 ∧ carry R (j+1) = 0 ∧
  ((u j = 4 ∧ carry u (j+1) = 0) ∨
   (u j = 9 ∧ carry u (j+1) = 1))
        )) ∧
        E=A+1 ∧ L=E+1 ∧
        x+1<A ∧ x+1<E ∧ x+1<L ∧
        (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  Q ((x+1)-1)=9 ∧ carry Q (x+1)=1 ∧
  carry Q (L-((x+1)-1))=0 ∧ carry Q (L-(x+1))=0 ∧
  carry s (x+1)=0 ∧ carry s (L+1-(x+1))=1 ∧
  carry z (x+1)=1 ∧ carry z (L+1-(x+1))=0) ∧
        (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  let w := nextColumns z (L+1)
  (Q (x+1)=0 ∨ Q (x+1)=1 ∨ Q (x+1)=2 ∨ Q (x+1)=4 ∨ Q (x+1)=9) ∧
  (Q (x+1)=2 → carry s (L+1-((x+1)+1))=0 ∧ carry z (L+1-((x+1)+1))=0) ∧
  (Q (x+1)=4 → carry s (L+1-((x+1)+1))=1 ∧ carry z (L+1-((x+1)+1))=0) ∧
  (Q (x+1)=9 → carry Q (L-((x+1)+1))=0 ∧ carry s (L+1-((x+1)+1))=1 ∧
    carry z (L+1-((x+1)+1))=0 ∧ s (x+1)=9 ∧ z (x+1)=9 ∧ w (x+1)=9 ∧
    carry Q ((x+1)+1)=1 ∧ carry s ((x+1)+1)=0 ∧ carry z ((x+1)+1)=1)) ∧
        (
        ((((alternatingPhase 4 r) = 4 ∨ (alternatingPhase 4 r) = 5) ∧
  (columnSum a A) (12+r) = (alternatingPhase 4 r) + 9 * carry (columnSum a A) (A-(12+r)) ∧
  carry (columnSum a A) ((12+r)+1) = carry (columnSum a A) (A-(12+r)) ∧
  (columnSum e E) (12+r) = 9 ∧ carry (columnSum e E) ((12+r)+1) = 0 ∧
  carry (columnSum e E) (E-(12+r)) = 1 ∧ carry (columnSum e E) (E-((12+r)+1)) = 1 ∧
  carry u ((12+r)+1) = 1 ∧ carry u (L-((12+r)+1)) = 0 ∧
  carry (nextColumns u L) ((12+r)+1) = 0 ∧
  carry (nextColumns u L) (L-((12+r)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) ((12+r)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((12+r)+1)) = 1) ∧
          (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u x = 4 ∨ u x = 9) ∧
  carry u (L-(x+1)) = 0 ∧ T x = 9 ∧ carry T (L-(x+1)) = 1 ∧
  R x = 9 ∧ carry R (L-(x+1)) = 1 ∧ Q x = 9 ∧
  carry T (x+1) = 0 ∧ carry R (x+1) = 0 ∧
  ((u x = 4 ∧ carry u (x+1) = 0) ∨
   (u x = 9 ∧ carry u (x+1) = 1))) ∧
          ((columnSum e E) ((12+r)+1) = 14 ∧ carry (columnSum e E) (((12+r)+1)+1) = 1 ∧
  carry (columnSum e E) (E-((12+r)+1)) = 1 ∧ carry (columnSum e E) (E-(((12+r)+1)+1)) ≤ 1 ∧
  carry (columnSum a A) ((12+r)+1) ≤ 1 ∧ carry (columnSum a A) (A-((12+r)+1)) ≤ 1 ∧
  carry (columnSum a A) (((12+r)+1)+1) ≤ 1 ∧ carry (columnSum a A) (A-(((12+r)+1)+1)) ≤ 1 ∧
  (((alternatingPhase 4 r) = 4 ∧ (columnSum a A) (12+r) = 4 ∧ (columnSum a A) ((12+r)+1) = 9 ∧
      carry (columnSum a A) ((12+r)+1) = 0 ∧ carry (columnSum a A) (A-(12+r)) = 0 ∧
      carry (columnSum a A) (A-((12+r)+1)) = 1 ∧ carry (columnSum a A) (((12+r)+1)+1) = 0 ∧
      carry (columnSum a A) (A-(((12+r)+1)+1)) = 1 ∧ ((12+r)+1)+1 < A) ∨
   ((alternatingPhase 4 r) = 5 ∧ (columnSum a A) (12+r) = 5 ∧ (columnSum a A) ((12+r)+1) = 9 ∧
      carry (columnSum a A) ((12+r)+1) = 0 ∧ carry (columnSum a A) (A-(12+r)) = 0 ∧
      carry (columnSum a A) (A-((12+r)+1)) = 0 ∧ carry (columnSum a A) (((12+r)+1)+1) = 0 ∧
      carry (columnSum a A) (A-(((12+r)+1)+1)) = 0 ∧ ((12+r)+1)+1 < A) ∨
   ((alternatingPhase 4 r) = 5 ∧ (columnSum a A) ((12+r)+1) = 18 ∧ carry (columnSum a A) (A-((12+r)+1)) = 1 ∧
      carry (columnSum a A) (((12+r)+1)+1) = 1 ∧ (columnSum a A) (12+r) = 5 + 9 * carry (columnSum a A) ((12+r)+1))))) ∧
        (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-((x+1)+1))
  let theta := carry T (L-((x+1)+1))
  let phi := carry R (L-((x+1)+1))
  (u (x+1)=4 ∨ u (x+1)=7 ∨ u (x+1)=8) ∧ carry u ((x+1)+1)=0 ∧
  ((u (x+1)=4 ∧ T (x+1)=9 ∧ R (x+1)=9 ∧ Q (x+1)=9 ∧ eta=1 ∧ theta=1 ∧ phi=1 ∧ carry T ((x+1)+1)=0 ∧ carry R ((x+1)+1)=0) ∨
   (u (x+1)=7 ∧ T (x+1)=14 ∧ R (x+1)=9 ∧ Q (x+1)=9 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=0) ∨
   (u (x+1)=7 ∧ T (x+1)=15 ∧ R (x+1)=10 ∧ Q (x+1)=0 ∧ eta=1 ∧ theta=0 ∧ phi=0 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=7 ∧ T (x+1)=15 ∧ R (x+1)=10 ∧ Q (x+1)=1 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=7 ∧ T (x+1)=15 ∧ R (x+1)=11 ∧ Q (x+1)=2 ∧ eta=1 ∧ theta=1 ∧ phi=0 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=8 ∧ T (x+1)=16 ∧ R (x+1)=12 ∧ Q (x+1)=4 ∧ eta=0 ∧ theta=0 ∧ phi=0 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=8 ∧ T (x+1)=17 ∧ R (x+1)=14 ∧ Q (x+1)=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1))) ∧
        ((u (x+1)=4 → (columnSum e E) (x+1)=9 ∧ carry (columnSum e E) (E-(x+1))=0 ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) ((x+1)+1)=1) ∧
  (u (x+1)=7 → ((columnSum e E) (x+1)=2 ∧ carry (columnSum e E) (E-(x+1))=0 ∧ carry (columnSum e E) ((x+1)+1)=0) ∨
    ((columnSum e E) (x+1)=11 ∧ carry (columnSum e E) (E-(x+1))=1 ∧ carry (columnSum e E) ((x+1)+1)=1)) ∧
  (u (x+1)=8 → ((columnSum e E) (x+1)=3 ∧ carry (columnSum e E) (E-(x+1))=0 ∧ carry (columnSum e E) ((x+1)+1)=0) ∨
    ((columnSum e E) (x+1)=12 ∧ carry (columnSum e E) (E-(x+1))=1 ∧ carry (columnSum e E) ((x+1)+1)=1))) ∧
        (let j := (12+r)+1
  let z := j+1
  ((alternatingPhase 4 r)=4 →
    (u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=9 ∧ carry (columnSum a A) (z+1)=0 ∧ carry (columnSum a A) (A-(z+1))=1) ∨
    (u z=7 ∧ (columnSum e E) z=2 ∧ (columnSum a A) z=12 ∧ carry (columnSum a A) (z+1)=1) ∨
    (u z=8 ∧ (columnSum e E) z=3 ∧ (columnSum a A) z=13 ∧ carry (columnSum a A) (z+1)=1)) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) j=9 →
    (u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=0 ∧ carry (columnSum a A) (z+1)=0) ∨
    (u z=7 ∧ (columnSum e E) z=11 ∧ (columnSum a A) z=2 ∧ carry (columnSum a A) (z+1)=0) ∨
    (u z=8 ∧ (columnSum e E) z=12 ∧ (columnSum a A) z=3 ∧ carry (columnSum a A) (z+1)=0)) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) j=18 →
    (carry (columnSum a A) (A-z)=0 ∧
      ((u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=0 ∧ carry (columnSum a A) (z+1)=0) ∨
       (u z=7 ∧ (columnSum e E) z=11 ∧ (columnSum a A) z=2 ∧ carry (columnSum a A) (z+1)=0) ∨
       (u z=8 ∧ (columnSum e E) z=12 ∧ (columnSum a A) z=3 ∧ carry (columnSum a A) (z+1)=0))) ∨
    (carry (columnSum a A) (A-z)=1 ∧
      ((u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=9 ∧ carry (columnSum a A) (z+1)=1 ∧ carry (columnSum a A) (A-(z+1))=1) ∨
       (u z=7 ∧ (columnSum e E) z=11 ∧ (columnSum a A) z=11 ∧ carry (columnSum a A) (z+1)=1) ∨
       (u z=8 ∧ (columnSum e E) z=12 ∧ (columnSum a A) z=12 ∧ carry (columnSum a A) (z+1)=1)))))
        ) ∧
        (∀ nextPhase, ¬ ((nextPhase = 4 ∨ nextPhase = 5) ∧
  (columnSum a A) (x+1) = nextPhase + 9 * carry (columnSum a A) (A-(x+1)) ∧
  carry (columnSum a A) ((x+1)+1) = carry (columnSum a A) (A-(x+1)) ∧
  (columnSum e E) (x+1) = 9 ∧ carry (columnSum e E) ((x+1)+1) = 0 ∧
  carry (columnSum e E) (E-(x+1)) = 1 ∧ carry (columnSum e E) (E-((x+1)+1)) = 1 ∧
  carry u ((x+1)+1) = 1 ∧ carry u (L-((x+1)+1)) = 0 ∧
  carry (nextColumns u L) ((x+1)+1) = 0 ∧
  carry (nextColumns u L) (L-((x+1)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) ((x+1)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((x+1)+1)) = 1)) ∧
        (Q (x+1)=9 → x+2<A ∧ x+2<E ∧ x+2<L ∧
          (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  Q ((x+2)-1)=9 ∧ carry Q (x+2)=1 ∧
  carry Q (L-((x+2)-1))=0 ∧ carry Q (L-(x+2))=0 ∧
  carry s (x+2)=0 ∧ carry s (L+1-(x+2))=1 ∧
  carry z (x+2)=1 ∧ carry z (L+1-(x+2))=0) ∧
          (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  let w := nextColumns z (L+1)
  (Q (x+2)=0 ∨ Q (x+2)=1 ∨ Q (x+2)=2 ∨ Q (x+2)=4 ∨ Q (x+2)=9) ∧
  (Q (x+2)=2 → carry s (L+1-((x+2)+1))=0 ∧ carry z (L+1-((x+2)+1))=0) ∧
  (Q (x+2)=4 → carry s (L+1-((x+2)+1))=1 ∧ carry z (L+1-((x+2)+1))=0) ∧
  (Q (x+2)=9 → carry Q (L-((x+2)+1))=0 ∧ carry s (L+1-((x+2)+1))=1 ∧
    carry z (L+1-((x+2)+1))=0 ∧ s (x+2)=9 ∧ z (x+2)=9 ∧ w (x+2)=9 ∧
    carry Q ((x+2)+1)=1 ∧ carry s ((x+2)+1)=0 ∧ carry z ((x+2)+1)=1)) ∧
          ((u (x+1)=4 → (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u ((x+1)+1)=9 ∨ u ((x+1)+1)=14 ∨ u ((x+1)+1)=17 ∨ u ((x+1)+1)=18) ∧
    ((u ((x+1)+1)=9 ∧ T ((x+1)+1)=9 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=0) ∨
     (u ((x+1)+1)=14 ∧ T ((x+1)+1)=9 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=0) ∨
     (u ((x+1)+1)=17 ∧ T ((x+1)+1)=14 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=0) ∨
     (u ((x+1)+1)=17 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=0 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=17 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=1 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=17 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=11 ∧ Q ((x+1)+1)=2 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=18 ∧ T ((x+1)+1)=16 ∧ R ((x+1)+1)=12 ∧ Q ((x+1)+1)=4 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=18 ∧ T ((x+1)+1)=17 ∧ R ((x+1)+1)=14 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1))) ∧
    (((u ((x+1)+1)=9 ∧ (columnSum e E) ((x+1)+1)=9 ∧ carry (columnSum e E) (((x+1)+1)+1)=1 ∧ carry (columnSum e E) (E-(((x+1)+1)+1))=0) ∨
   (u ((x+1)+1)=14 ∧ (columnSum e E) ((x+1)+1)=4 ∧ carry (columnSum e E) (((x+1)+1)+1)=0) ∨
   (u ((x+1)+1)=17 ∧ (columnSum e E) ((x+1)+1)=7 ∧ carry (columnSum e E) (((x+1)+1)+1)=0) ∨
   (u ((x+1)+1)=18 ∧ (columnSum e E) ((x+1)+1)=8 ∧ carry (columnSum e E) (((x+1)+1)+1)=0)) ∧
  carry (columnSum e E) (E-((x+1)+1))=0 ∧
  ((alternatingPhase 4 r)=4 → (columnSum a A) ((x+1)+1)=u ((x+1)+1) ∧ carry (columnSum a A) (A-((x+1)+1))=1 ∧ carry (columnSum a A) (((x+1)+1)+1)=u ((x+1)+1)/10 ∧
    (u ((x+1)+1)=9 → carry (columnSum a A) (A-(((x+1)+1)+1))=1)) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) ((x+1)+1)=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1)) ∧
    ((columnSum e E) ((x+1)+1)=9 → carry (columnSum a A) (A-((x+1)+1))=0 → carry (columnSum a A) (A-(((x+1)+1)+1))=0)))) ∧
  (u (x+1)=7 → (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u ((x+1)+1)=7 ∨ u ((x+1)+1)=8) ∧
    ((u ((x+1)+1)=7 ∧ T ((x+1)+1)=14 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=0) ∨
     (u ((x+1)+1)=7 ∧ T ((x+1)+1)=14 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=0 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=7 ∧ T ((x+1)+1)=14 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=1 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=7 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=11 ∧ Q ((x+1)+1)=2 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=7 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=12 ∧ Q ((x+1)+1)=4 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=8 ∧ T ((x+1)+1)=16 ∧ R ((x+1)+1)=14 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1))) ∧
    ((columnSum e E) ((x+1)+1)+2=u ((x+1)+1) ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) (((x+1)+1)+1)=0 ∧
  ((alternatingPhase 4 r)=4 → (columnSum a A) ((x+1)+1)+3=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1))) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) ((x+1)+1)+2=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1))))) ∧
  (u (x+1)=8 → (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u ((x+1)+1)=9 ∨ u ((x+1)+1)=12 ∨ u ((x+1)+1)=13) ∧
    ((u ((x+1)+1)=9 ∧ T ((x+1)+1)=9 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=0 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=12 ∧ T ((x+1)+1)=4 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=0 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=12 ∧ T ((x+1)+1)=4 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=1 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=12 ∧ T ((x+1)+1)=4 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=2 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=12 ∧ T ((x+1)+1)=5 ∧ R ((x+1)+1)=11 ∧ Q ((x+1)+1)=4 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=13 ∧ T ((x+1)+1)=6 ∧ R ((x+1)+1)=14 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1))) ∧
    (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  ((u ((x+1)+1)=9 ∧ (columnSum e E) ((x+1)+1)=6 ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) (((x+1)+1)+1)=0) ∨
   (u ((x+1)+1)=12 ∧ (columnSum e E) ((x+1)+1)=9 ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) (E-(((x+1)+1)+1))=0 ∧ carry (columnSum e E) (((x+1)+1)+1)=0) ∨
   (u ((x+1)+1)=13 ∧ (columnSum e E) ((x+1)+1)=9 ∧ carry (columnSum e E) (E-((x+1)+1))=1 ∧ carry (columnSum e E) (E-(((x+1)+1)+1))=1 ∧ carry (columnSum e E) (((x+1)+1)+1)=0)) ∧
  ((alternatingPhase 4 r)=4 → (columnSum a A) ((x+1)+1)+4=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1))) ∧
  ((alternatingPhase 4 r)=5 → u ((x+1)+1)=9 ∧ T ((x+1)+1)=9 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=0 ∧
    carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧
    carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1 ∧
    (columnSum e E) ((x+1)+1)=6 ∧ (columnSum a A) ((x+1)+1)+3=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1))))))) ∧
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
        (
  ((alternatingPhase 4 r) = 4 ∨ (alternatingPhase 4 r) = 5) ∧
  (columnSum a A) (12+r) = (alternatingPhase 4 r) + 9 * carry (columnSum a A) (A-(12+r)) ∧
  carry (columnSum a A) ((12+r)+1) = carry (columnSum a A) (A-(12+r)) ∧
  (columnSum e E) (12+r) = 9 ∧ carry (columnSum e E) ((12+r)+1) = 0 ∧
  carry (columnSum e E) (E-(12+r)) = 1 ∧ carry (columnSum e E) (E-((12+r)+1)) = 1 ∧
  carry u ((12+r)+1) = 1 ∧ carry u (L-((12+r)+1)) = 0 ∧
  carry (nextColumns u L) ((12+r)+1) = 0 ∧
  carry (nextColumns u L) (L-((12+r)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) ((12+r)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((12+r)+1)) = 1
        ) ∧
        u x=4 ∧
        (∀ j, 13≤j → j<x → u j=9) ∧
        (∀ j, 13≤j → j≤x → (
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u j = 4 ∨ u j = 9) ∧
  carry u (L-(j+1)) = 0 ∧ T j = 9 ∧ carry T (L-(j+1)) = 1 ∧
  R j = 9 ∧ carry R (L-(j+1)) = 1 ∧ Q j = 9 ∧
  carry T (j+1) = 0 ∧ carry R (j+1) = 0 ∧
  ((u j = 4 ∧ carry u (j+1) = 0) ∨
   (u j = 9 ∧ carry u (j+1) = 1))
        )) ∧
        E=A+1 ∧ L=E+1 ∧
        x+1<A ∧ x+1<E ∧ x+1<L ∧
        (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  Q ((x+1)-1)=9 ∧ carry Q (x+1)=1 ∧
  carry Q (L-((x+1)-1))=0 ∧ carry Q (L-(x+1))=0 ∧
  carry s (x+1)=0 ∧ carry s (L+1-(x+1))=1 ∧
  carry z (x+1)=1 ∧ carry z (L+1-(x+1))=0) ∧
        (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  let w := nextColumns z (L+1)
  (Q (x+1)=0 ∨ Q (x+1)=1 ∨ Q (x+1)=2 ∨ Q (x+1)=4 ∨ Q (x+1)=9) ∧
  (Q (x+1)=2 → carry s (L+1-((x+1)+1))=0 ∧ carry z (L+1-((x+1)+1))=0) ∧
  (Q (x+1)=4 → carry s (L+1-((x+1)+1))=1 ∧ carry z (L+1-((x+1)+1))=0) ∧
  (Q (x+1)=9 → carry Q (L-((x+1)+1))=0 ∧ carry s (L+1-((x+1)+1))=1 ∧
    carry z (L+1-((x+1)+1))=0 ∧ s (x+1)=9 ∧ z (x+1)=9 ∧ w (x+1)=9 ∧
    carry Q ((x+1)+1)=1 ∧ carry s ((x+1)+1)=0 ∧ carry z ((x+1)+1)=1)) ∧
        (
        ((((alternatingPhase 4 r) = 4 ∨ (alternatingPhase 4 r) = 5) ∧
  (columnSum a A) (12+r) = (alternatingPhase 4 r) + 9 * carry (columnSum a A) (A-(12+r)) ∧
  carry (columnSum a A) ((12+r)+1) = carry (columnSum a A) (A-(12+r)) ∧
  (columnSum e E) (12+r) = 9 ∧ carry (columnSum e E) ((12+r)+1) = 0 ∧
  carry (columnSum e E) (E-(12+r)) = 1 ∧ carry (columnSum e E) (E-((12+r)+1)) = 1 ∧
  carry u ((12+r)+1) = 1 ∧ carry u (L-((12+r)+1)) = 0 ∧
  carry (nextColumns u L) ((12+r)+1) = 0 ∧
  carry (nextColumns u L) (L-((12+r)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) ((12+r)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((12+r)+1)) = 1) ∧
          (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u x = 4 ∨ u x = 9) ∧
  carry u (L-(x+1)) = 0 ∧ T x = 9 ∧ carry T (L-(x+1)) = 1 ∧
  R x = 9 ∧ carry R (L-(x+1)) = 1 ∧ Q x = 9 ∧
  carry T (x+1) = 0 ∧ carry R (x+1) = 0 ∧
  ((u x = 4 ∧ carry u (x+1) = 0) ∨
   (u x = 9 ∧ carry u (x+1) = 1))) ∧
          ((columnSum e E) ((12+r)+1) = 14 ∧ carry (columnSum e E) (((12+r)+1)+1) = 1 ∧
  carry (columnSum e E) (E-((12+r)+1)) = 1 ∧ carry (columnSum e E) (E-(((12+r)+1)+1)) ≤ 1 ∧
  carry (columnSum a A) ((12+r)+1) ≤ 1 ∧ carry (columnSum a A) (A-((12+r)+1)) ≤ 1 ∧
  carry (columnSum a A) (((12+r)+1)+1) ≤ 1 ∧ carry (columnSum a A) (A-(((12+r)+1)+1)) ≤ 1 ∧
  (((alternatingPhase 4 r) = 4 ∧ (columnSum a A) (12+r) = 4 ∧ (columnSum a A) ((12+r)+1) = 9 ∧
      carry (columnSum a A) ((12+r)+1) = 0 ∧ carry (columnSum a A) (A-(12+r)) = 0 ∧
      carry (columnSum a A) (A-((12+r)+1)) = 1 ∧ carry (columnSum a A) (((12+r)+1)+1) = 0 ∧
      carry (columnSum a A) (A-(((12+r)+1)+1)) = 1 ∧ ((12+r)+1)+1 < A) ∨
   ((alternatingPhase 4 r) = 5 ∧ (columnSum a A) (12+r) = 5 ∧ (columnSum a A) ((12+r)+1) = 9 ∧
      carry (columnSum a A) ((12+r)+1) = 0 ∧ carry (columnSum a A) (A-(12+r)) = 0 ∧
      carry (columnSum a A) (A-((12+r)+1)) = 0 ∧ carry (columnSum a A) (((12+r)+1)+1) = 0 ∧
      carry (columnSum a A) (A-(((12+r)+1)+1)) = 0 ∧ ((12+r)+1)+1 < A) ∨
   ((alternatingPhase 4 r) = 5 ∧ (columnSum a A) ((12+r)+1) = 18 ∧ carry (columnSum a A) (A-((12+r)+1)) = 1 ∧
      carry (columnSum a A) (((12+r)+1)+1) = 1 ∧ (columnSum a A) (12+r) = 5 + 9 * carry (columnSum a A) ((12+r)+1))))) ∧
        (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-((x+1)+1))
  let theta := carry T (L-((x+1)+1))
  let phi := carry R (L-((x+1)+1))
  (u (x+1)=4 ∨ u (x+1)=7 ∨ u (x+1)=8) ∧ carry u ((x+1)+1)=0 ∧
  ((u (x+1)=4 ∧ T (x+1)=9 ∧ R (x+1)=9 ∧ Q (x+1)=9 ∧ eta=1 ∧ theta=1 ∧ phi=1 ∧ carry T ((x+1)+1)=0 ∧ carry R ((x+1)+1)=0) ∨
   (u (x+1)=7 ∧ T (x+1)=14 ∧ R (x+1)=9 ∧ Q (x+1)=9 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=0) ∨
   (u (x+1)=7 ∧ T (x+1)=15 ∧ R (x+1)=10 ∧ Q (x+1)=0 ∧ eta=1 ∧ theta=0 ∧ phi=0 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=7 ∧ T (x+1)=15 ∧ R (x+1)=10 ∧ Q (x+1)=1 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=7 ∧ T (x+1)=15 ∧ R (x+1)=11 ∧ Q (x+1)=2 ∧ eta=1 ∧ theta=1 ∧ phi=0 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=8 ∧ T (x+1)=16 ∧ R (x+1)=12 ∧ Q (x+1)=4 ∧ eta=0 ∧ theta=0 ∧ phi=0 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=8 ∧ T (x+1)=17 ∧ R (x+1)=14 ∧ Q (x+1)=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1))) ∧
        ((u (x+1)=4 → (columnSum e E) (x+1)=9 ∧ carry (columnSum e E) (E-(x+1))=0 ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) ((x+1)+1)=1) ∧
  (u (x+1)=7 → ((columnSum e E) (x+1)=2 ∧ carry (columnSum e E) (E-(x+1))=0 ∧ carry (columnSum e E) ((x+1)+1)=0) ∨
    ((columnSum e E) (x+1)=11 ∧ carry (columnSum e E) (E-(x+1))=1 ∧ carry (columnSum e E) ((x+1)+1)=1)) ∧
  (u (x+1)=8 → ((columnSum e E) (x+1)=3 ∧ carry (columnSum e E) (E-(x+1))=0 ∧ carry (columnSum e E) ((x+1)+1)=0) ∨
    ((columnSum e E) (x+1)=12 ∧ carry (columnSum e E) (E-(x+1))=1 ∧ carry (columnSum e E) ((x+1)+1)=1))) ∧
        (let j := (12+r)+1
  let z := j+1
  ((alternatingPhase 4 r)=4 →
    (u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=9 ∧ carry (columnSum a A) (z+1)=0 ∧ carry (columnSum a A) (A-(z+1))=1) ∨
    (u z=7 ∧ (columnSum e E) z=2 ∧ (columnSum a A) z=12 ∧ carry (columnSum a A) (z+1)=1) ∨
    (u z=8 ∧ (columnSum e E) z=3 ∧ (columnSum a A) z=13 ∧ carry (columnSum a A) (z+1)=1)) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) j=9 →
    (u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=0 ∧ carry (columnSum a A) (z+1)=0) ∨
    (u z=7 ∧ (columnSum e E) z=11 ∧ (columnSum a A) z=2 ∧ carry (columnSum a A) (z+1)=0) ∨
    (u z=8 ∧ (columnSum e E) z=12 ∧ (columnSum a A) z=3 ∧ carry (columnSum a A) (z+1)=0)) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) j=18 →
    (carry (columnSum a A) (A-z)=0 ∧
      ((u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=0 ∧ carry (columnSum a A) (z+1)=0) ∨
       (u z=7 ∧ (columnSum e E) z=11 ∧ (columnSum a A) z=2 ∧ carry (columnSum a A) (z+1)=0) ∨
       (u z=8 ∧ (columnSum e E) z=12 ∧ (columnSum a A) z=3 ∧ carry (columnSum a A) (z+1)=0))) ∨
    (carry (columnSum a A) (A-z)=1 ∧
      ((u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=9 ∧ carry (columnSum a A) (z+1)=1 ∧ carry (columnSum a A) (A-(z+1))=1) ∨
       (u z=7 ∧ (columnSum e E) z=11 ∧ (columnSum a A) z=11 ∧ carry (columnSum a A) (z+1)=1) ∨
       (u z=8 ∧ (columnSum e E) z=12 ∧ (columnSum a A) z=12 ∧ carry (columnSum a A) (z+1)=1)))))
        ) ∧
        (∀ nextPhase, ¬ ((nextPhase = 4 ∨ nextPhase = 5) ∧
  (columnSum a A) (x+1) = nextPhase + 9 * carry (columnSum a A) (A-(x+1)) ∧
  carry (columnSum a A) ((x+1)+1) = carry (columnSum a A) (A-(x+1)) ∧
  (columnSum e E) (x+1) = 9 ∧ carry (columnSum e E) ((x+1)+1) = 0 ∧
  carry (columnSum e E) (E-(x+1)) = 1 ∧ carry (columnSum e E) (E-((x+1)+1)) = 1 ∧
  carry u ((x+1)+1) = 1 ∧ carry u (L-((x+1)+1)) = 0 ∧
  carry (nextColumns u L) ((x+1)+1) = 0 ∧
  carry (nextColumns u L) (L-((x+1)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) ((x+1)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((x+1)+1)) = 1)) ∧
        (Q (x+1)=9 → x+2<A ∧ x+2<E ∧ x+2<L ∧
          (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  Q ((x+2)-1)=9 ∧ carry Q (x+2)=1 ∧
  carry Q (L-((x+2)-1))=0 ∧ carry Q (L-(x+2))=0 ∧
  carry s (x+2)=0 ∧ carry s (L+1-(x+2))=1 ∧
  carry z (x+2)=1 ∧ carry z (L+1-(x+2))=0) ∧
          (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  let w := nextColumns z (L+1)
  (Q (x+2)=0 ∨ Q (x+2)=1 ∨ Q (x+2)=2 ∨ Q (x+2)=4 ∨ Q (x+2)=9) ∧
  (Q (x+2)=2 → carry s (L+1-((x+2)+1))=0 ∧ carry z (L+1-((x+2)+1))=0) ∧
  (Q (x+2)=4 → carry s (L+1-((x+2)+1))=1 ∧ carry z (L+1-((x+2)+1))=0) ∧
  (Q (x+2)=9 → carry Q (L-((x+2)+1))=0 ∧ carry s (L+1-((x+2)+1))=1 ∧
    carry z (L+1-((x+2)+1))=0 ∧ s (x+2)=9 ∧ z (x+2)=9 ∧ w (x+2)=9 ∧
    carry Q ((x+2)+1)=1 ∧ carry s ((x+2)+1)=0 ∧ carry z ((x+2)+1)=1)) ∧
          ((u (x+1)=4 → (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u ((x+1)+1)=9 ∨ u ((x+1)+1)=14 ∨ u ((x+1)+1)=17 ∨ u ((x+1)+1)=18) ∧
    ((u ((x+1)+1)=9 ∧ T ((x+1)+1)=9 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=0) ∨
     (u ((x+1)+1)=14 ∧ T ((x+1)+1)=9 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=0) ∨
     (u ((x+1)+1)=17 ∧ T ((x+1)+1)=14 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=0) ∨
     (u ((x+1)+1)=17 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=0 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=17 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=1 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=17 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=11 ∧ Q ((x+1)+1)=2 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=18 ∧ T ((x+1)+1)=16 ∧ R ((x+1)+1)=12 ∧ Q ((x+1)+1)=4 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=18 ∧ T ((x+1)+1)=17 ∧ R ((x+1)+1)=14 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1))) ∧
    (((u ((x+1)+1)=9 ∧ (columnSum e E) ((x+1)+1)=9 ∧ carry (columnSum e E) (((x+1)+1)+1)=1 ∧ carry (columnSum e E) (E-(((x+1)+1)+1))=0) ∨
   (u ((x+1)+1)=14 ∧ (columnSum e E) ((x+1)+1)=4 ∧ carry (columnSum e E) (((x+1)+1)+1)=0) ∨
   (u ((x+1)+1)=17 ∧ (columnSum e E) ((x+1)+1)=7 ∧ carry (columnSum e E) (((x+1)+1)+1)=0) ∨
   (u ((x+1)+1)=18 ∧ (columnSum e E) ((x+1)+1)=8 ∧ carry (columnSum e E) (((x+1)+1)+1)=0)) ∧
  carry (columnSum e E) (E-((x+1)+1))=0 ∧
  ((alternatingPhase 4 r)=4 → (columnSum a A) ((x+1)+1)=u ((x+1)+1) ∧ carry (columnSum a A) (A-((x+1)+1))=1 ∧ carry (columnSum a A) (((x+1)+1)+1)=u ((x+1)+1)/10 ∧
    (u ((x+1)+1)=9 → carry (columnSum a A) (A-(((x+1)+1)+1))=1)) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) ((x+1)+1)=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1)) ∧
    ((columnSum e E) ((x+1)+1)=9 → carry (columnSum a A) (A-((x+1)+1))=0 → carry (columnSum a A) (A-(((x+1)+1)+1))=0)))) ∧
  (u (x+1)=7 → (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u ((x+1)+1)=7 ∨ u ((x+1)+1)=8) ∧
    ((u ((x+1)+1)=7 ∧ T ((x+1)+1)=14 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=0) ∨
     (u ((x+1)+1)=7 ∧ T ((x+1)+1)=14 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=0 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=7 ∧ T ((x+1)+1)=14 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=1 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=7 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=11 ∧ Q ((x+1)+1)=2 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=7 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=12 ∧ Q ((x+1)+1)=4 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=8 ∧ T ((x+1)+1)=16 ∧ R ((x+1)+1)=14 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1))) ∧
    ((columnSum e E) ((x+1)+1)+2=u ((x+1)+1) ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) (((x+1)+1)+1)=0 ∧
  ((alternatingPhase 4 r)=4 → (columnSum a A) ((x+1)+1)+3=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1))) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) ((x+1)+1)+2=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1))))) ∧
  (u (x+1)=8 → (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u ((x+1)+1)=9 ∨ u ((x+1)+1)=12 ∨ u ((x+1)+1)=13) ∧
    ((u ((x+1)+1)=9 ∧ T ((x+1)+1)=9 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=0 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=12 ∧ T ((x+1)+1)=4 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=0 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=12 ∧ T ((x+1)+1)=4 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=1 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=12 ∧ T ((x+1)+1)=4 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=2 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=12 ∧ T ((x+1)+1)=5 ∧ R ((x+1)+1)=11 ∧ Q ((x+1)+1)=4 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=13 ∧ T ((x+1)+1)=6 ∧ R ((x+1)+1)=14 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1))) ∧
    (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  ((u ((x+1)+1)=9 ∧ (columnSum e E) ((x+1)+1)=6 ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) (((x+1)+1)+1)=0) ∨
   (u ((x+1)+1)=12 ∧ (columnSum e E) ((x+1)+1)=9 ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) (E-(((x+1)+1)+1))=0 ∧ carry (columnSum e E) (((x+1)+1)+1)=0) ∨
   (u ((x+1)+1)=13 ∧ (columnSum e E) ((x+1)+1)=9 ∧ carry (columnSum e E) (E-((x+1)+1))=1 ∧ carry (columnSum e E) (E-(((x+1)+1)+1))=1 ∧ carry (columnSum e E) (((x+1)+1)+1)=0)) ∧
  ((alternatingPhase 4 r)=4 → (columnSum a A) ((x+1)+1)+4=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1))) ∧
  ((alternatingPhase 4 r)=5 → u ((x+1)+1)=9 ∧ T ((x+1)+1)=9 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=0 ∧
    carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧
    carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1 ∧
    (columnSum e E) ((x+1)+1)=6 ∧ (columnSum a A) ((x+1)+1)+3=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1))))))) ∧
        (Q (x+1)=9 → x+2<A/2 ∧ 34≤L) ∧
        (Q (x+1)=9 → ∀ nextPhase, ¬ (let a := columnSum a A
          let e := columnSum e E
          let i := x+2
          let k := nextPhase
  (k = 4 ∨ k = 5) ∧
  a i = k + 9 * carry a (A-i) ∧
  carry a (i+1) = carry a (A-i) ∧
  e i = 9 ∧ carry e (i+1) = 0 ∧
  carry e (E-i) = 1 ∧ carry e (E-(i+1)) = 1 ∧
  carry u (i+1) = 1 ∧ carry u (L-(i+1)) = 0 ∧
  carry (nextColumns u L) (i+1) = 0 ∧
  carry (nextColumns u L) (L-(i+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1)) = 1))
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
        (
  ((alternatingPhase 4 r) = 4 ∨ (alternatingPhase 4 r) = 5) ∧
  (columnSum a A) (12+r) = (alternatingPhase 4 r) + 9 * carry (columnSum a A) (A-(12+r)) ∧
  carry (columnSum a A) ((12+r)+1) = carry (columnSum a A) (A-(12+r)) ∧
  (columnSum e E) (12+r) = 9 ∧ carry (columnSum e E) ((12+r)+1) = 0 ∧
  carry (columnSum e E) (E-(12+r)) = 1 ∧ carry (columnSum e E) (E-((12+r)+1)) = 1 ∧
  carry u ((12+r)+1) = 1 ∧ carry u (L-((12+r)+1)) = 0 ∧
  carry (nextColumns u L) ((12+r)+1) = 0 ∧
  carry (nextColumns u L) (L-((12+r)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) ((12+r)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((12+r)+1)) = 1
        ) ∧
        u x=4 ∧
        (∀ j, 13≤j → j<x → u j=9) ∧
        (∀ j, 13≤j → j≤x → (
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u j = 4 ∨ u j = 9) ∧
  carry u (L-(j+1)) = 0 ∧ T j = 9 ∧ carry T (L-(j+1)) = 1 ∧
  R j = 9 ∧ carry R (L-(j+1)) = 1 ∧ Q j = 9 ∧
  carry T (j+1) = 0 ∧ carry R (j+1) = 0 ∧
  ((u j = 4 ∧ carry u (j+1) = 0) ∨
   (u j = 9 ∧ carry u (j+1) = 1))
        )) ∧
        E=A+1 ∧ L=E+1 ∧
        x+1<A ∧ x+1<E ∧ x+1<L ∧
        (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  Q ((x+1)-1)=9 ∧ carry Q (x+1)=1 ∧
  carry Q (L-((x+1)-1))=0 ∧ carry Q (L-(x+1))=0 ∧
  carry s (x+1)=0 ∧ carry s (L+1-(x+1))=1 ∧
  carry z (x+1)=1 ∧ carry z (L+1-(x+1))=0) ∧
        (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  let w := nextColumns z (L+1)
  (Q (x+1)=0 ∨ Q (x+1)=1 ∨ Q (x+1)=2 ∨ Q (x+1)=4 ∨ Q (x+1)=9) ∧
  (Q (x+1)=2 → carry s (L+1-((x+1)+1))=0 ∧ carry z (L+1-((x+1)+1))=0) ∧
  (Q (x+1)=4 → carry s (L+1-((x+1)+1))=1 ∧ carry z (L+1-((x+1)+1))=0) ∧
  (Q (x+1)=9 → carry Q (L-((x+1)+1))=0 ∧ carry s (L+1-((x+1)+1))=1 ∧
    carry z (L+1-((x+1)+1))=0 ∧ s (x+1)=9 ∧ z (x+1)=9 ∧ w (x+1)=9 ∧
    carry Q ((x+1)+1)=1 ∧ carry s ((x+1)+1)=0 ∧ carry z ((x+1)+1)=1)) ∧
        (
        ((((alternatingPhase 4 r) = 4 ∨ (alternatingPhase 4 r) = 5) ∧
  (columnSum a A) (12+r) = (alternatingPhase 4 r) + 9 * carry (columnSum a A) (A-(12+r)) ∧
  carry (columnSum a A) ((12+r)+1) = carry (columnSum a A) (A-(12+r)) ∧
  (columnSum e E) (12+r) = 9 ∧ carry (columnSum e E) ((12+r)+1) = 0 ∧
  carry (columnSum e E) (E-(12+r)) = 1 ∧ carry (columnSum e E) (E-((12+r)+1)) = 1 ∧
  carry u ((12+r)+1) = 1 ∧ carry u (L-((12+r)+1)) = 0 ∧
  carry (nextColumns u L) ((12+r)+1) = 0 ∧
  carry (nextColumns u L) (L-((12+r)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) ((12+r)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((12+r)+1)) = 1) ∧
          (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u x = 4 ∨ u x = 9) ∧
  carry u (L-(x+1)) = 0 ∧ T x = 9 ∧ carry T (L-(x+1)) = 1 ∧
  R x = 9 ∧ carry R (L-(x+1)) = 1 ∧ Q x = 9 ∧
  carry T (x+1) = 0 ∧ carry R (x+1) = 0 ∧
  ((u x = 4 ∧ carry u (x+1) = 0) ∨
   (u x = 9 ∧ carry u (x+1) = 1))) ∧
          ((columnSum e E) ((12+r)+1) = 14 ∧ carry (columnSum e E) (((12+r)+1)+1) = 1 ∧
  carry (columnSum e E) (E-((12+r)+1)) = 1 ∧ carry (columnSum e E) (E-(((12+r)+1)+1)) ≤ 1 ∧
  carry (columnSum a A) ((12+r)+1) ≤ 1 ∧ carry (columnSum a A) (A-((12+r)+1)) ≤ 1 ∧
  carry (columnSum a A) (((12+r)+1)+1) ≤ 1 ∧ carry (columnSum a A) (A-(((12+r)+1)+1)) ≤ 1 ∧
  (((alternatingPhase 4 r) = 4 ∧ (columnSum a A) (12+r) = 4 ∧ (columnSum a A) ((12+r)+1) = 9 ∧
      carry (columnSum a A) ((12+r)+1) = 0 ∧ carry (columnSum a A) (A-(12+r)) = 0 ∧
      carry (columnSum a A) (A-((12+r)+1)) = 1 ∧ carry (columnSum a A) (((12+r)+1)+1) = 0 ∧
      carry (columnSum a A) (A-(((12+r)+1)+1)) = 1 ∧ ((12+r)+1)+1 < A) ∨
   ((alternatingPhase 4 r) = 5 ∧ (columnSum a A) (12+r) = 5 ∧ (columnSum a A) ((12+r)+1) = 9 ∧
      carry (columnSum a A) ((12+r)+1) = 0 ∧ carry (columnSum a A) (A-(12+r)) = 0 ∧
      carry (columnSum a A) (A-((12+r)+1)) = 0 ∧ carry (columnSum a A) (((12+r)+1)+1) = 0 ∧
      carry (columnSum a A) (A-(((12+r)+1)+1)) = 0 ∧ ((12+r)+1)+1 < A) ∨
   ((alternatingPhase 4 r) = 5 ∧ (columnSum a A) ((12+r)+1) = 18 ∧ carry (columnSum a A) (A-((12+r)+1)) = 1 ∧
      carry (columnSum a A) (((12+r)+1)+1) = 1 ∧ (columnSum a A) (12+r) = 5 + 9 * carry (columnSum a A) ((12+r)+1))))) ∧
        (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-((x+1)+1))
  let theta := carry T (L-((x+1)+1))
  let phi := carry R (L-((x+1)+1))
  (u (x+1)=4 ∨ u (x+1)=7 ∨ u (x+1)=8) ∧ carry u ((x+1)+1)=0 ∧
  ((u (x+1)=4 ∧ T (x+1)=9 ∧ R (x+1)=9 ∧ Q (x+1)=9 ∧ eta=1 ∧ theta=1 ∧ phi=1 ∧ carry T ((x+1)+1)=0 ∧ carry R ((x+1)+1)=0) ∨
   (u (x+1)=7 ∧ T (x+1)=14 ∧ R (x+1)=9 ∧ Q (x+1)=9 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=0) ∨
   (u (x+1)=7 ∧ T (x+1)=15 ∧ R (x+1)=10 ∧ Q (x+1)=0 ∧ eta=1 ∧ theta=0 ∧ phi=0 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=7 ∧ T (x+1)=15 ∧ R (x+1)=10 ∧ Q (x+1)=1 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=7 ∧ T (x+1)=15 ∧ R (x+1)=11 ∧ Q (x+1)=2 ∧ eta=1 ∧ theta=1 ∧ phi=0 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=8 ∧ T (x+1)=16 ∧ R (x+1)=12 ∧ Q (x+1)=4 ∧ eta=0 ∧ theta=0 ∧ phi=0 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=8 ∧ T (x+1)=17 ∧ R (x+1)=14 ∧ Q (x+1)=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1))) ∧
        ((u (x+1)=4 → (columnSum e E) (x+1)=9 ∧ carry (columnSum e E) (E-(x+1))=0 ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) ((x+1)+1)=1) ∧
  (u (x+1)=7 → ((columnSum e E) (x+1)=2 ∧ carry (columnSum e E) (E-(x+1))=0 ∧ carry (columnSum e E) ((x+1)+1)=0) ∨
    ((columnSum e E) (x+1)=11 ∧ carry (columnSum e E) (E-(x+1))=1 ∧ carry (columnSum e E) ((x+1)+1)=1)) ∧
  (u (x+1)=8 → ((columnSum e E) (x+1)=3 ∧ carry (columnSum e E) (E-(x+1))=0 ∧ carry (columnSum e E) ((x+1)+1)=0) ∨
    ((columnSum e E) (x+1)=12 ∧ carry (columnSum e E) (E-(x+1))=1 ∧ carry (columnSum e E) ((x+1)+1)=1))) ∧
        (let j := (12+r)+1
  let z := j+1
  ((alternatingPhase 4 r)=4 →
    (u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=9 ∧ carry (columnSum a A) (z+1)=0 ∧ carry (columnSum a A) (A-(z+1))=1) ∨
    (u z=7 ∧ (columnSum e E) z=2 ∧ (columnSum a A) z=12 ∧ carry (columnSum a A) (z+1)=1) ∨
    (u z=8 ∧ (columnSum e E) z=3 ∧ (columnSum a A) z=13 ∧ carry (columnSum a A) (z+1)=1)) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) j=9 →
    (u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=0 ∧ carry (columnSum a A) (z+1)=0) ∨
    (u z=7 ∧ (columnSum e E) z=11 ∧ (columnSum a A) z=2 ∧ carry (columnSum a A) (z+1)=0) ∨
    (u z=8 ∧ (columnSum e E) z=12 ∧ (columnSum a A) z=3 ∧ carry (columnSum a A) (z+1)=0)) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) j=18 →
    (carry (columnSum a A) (A-z)=0 ∧
      ((u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=0 ∧ carry (columnSum a A) (z+1)=0) ∨
       (u z=7 ∧ (columnSum e E) z=11 ∧ (columnSum a A) z=2 ∧ carry (columnSum a A) (z+1)=0) ∨
       (u z=8 ∧ (columnSum e E) z=12 ∧ (columnSum a A) z=3 ∧ carry (columnSum a A) (z+1)=0))) ∨
    (carry (columnSum a A) (A-z)=1 ∧
      ((u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=9 ∧ carry (columnSum a A) (z+1)=1 ∧ carry (columnSum a A) (A-(z+1))=1) ∨
       (u z=7 ∧ (columnSum e E) z=11 ∧ (columnSum a A) z=11 ∧ carry (columnSum a A) (z+1)=1) ∨
       (u z=8 ∧ (columnSum e E) z=12 ∧ (columnSum a A) z=12 ∧ carry (columnSum a A) (z+1)=1)))))
        ) ∧
        (∀ nextPhase, ¬ ((nextPhase = 4 ∨ nextPhase = 5) ∧
  (columnSum a A) (x+1) = nextPhase + 9 * carry (columnSum a A) (A-(x+1)) ∧
  carry (columnSum a A) ((x+1)+1) = carry (columnSum a A) (A-(x+1)) ∧
  (columnSum e E) (x+1) = 9 ∧ carry (columnSum e E) ((x+1)+1) = 0 ∧
  carry (columnSum e E) (E-(x+1)) = 1 ∧ carry (columnSum e E) (E-((x+1)+1)) = 1 ∧
  carry u ((x+1)+1) = 1 ∧ carry u (L-((x+1)+1)) = 0 ∧
  carry (nextColumns u L) ((x+1)+1) = 0 ∧
  carry (nextColumns u L) (L-((x+1)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) ((x+1)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((x+1)+1)) = 1)) ∧
        (Q (x+1)=9 → x+2<A ∧ x+2<E ∧ x+2<L ∧
          (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  Q ((x+2)-1)=9 ∧ carry Q (x+2)=1 ∧
  carry Q (L-((x+2)-1))=0 ∧ carry Q (L-(x+2))=0 ∧
  carry s (x+2)=0 ∧ carry s (L+1-(x+2))=1 ∧
  carry z (x+2)=1 ∧ carry z (L+1-(x+2))=0) ∧
          (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  let w := nextColumns z (L+1)
  (Q (x+2)=0 ∨ Q (x+2)=1 ∨ Q (x+2)=2 ∨ Q (x+2)=4 ∨ Q (x+2)=9) ∧
  (Q (x+2)=2 → carry s (L+1-((x+2)+1))=0 ∧ carry z (L+1-((x+2)+1))=0) ∧
  (Q (x+2)=4 → carry s (L+1-((x+2)+1))=1 ∧ carry z (L+1-((x+2)+1))=0) ∧
  (Q (x+2)=9 → carry Q (L-((x+2)+1))=0 ∧ carry s (L+1-((x+2)+1))=1 ∧
    carry z (L+1-((x+2)+1))=0 ∧ s (x+2)=9 ∧ z (x+2)=9 ∧ w (x+2)=9 ∧
    carry Q ((x+2)+1)=1 ∧ carry s ((x+2)+1)=0 ∧ carry z ((x+2)+1)=1)) ∧
          ((u (x+1)=4 → (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u ((x+1)+1)=9 ∨ u ((x+1)+1)=14 ∨ u ((x+1)+1)=17 ∨ u ((x+1)+1)=18) ∧
    ((u ((x+1)+1)=9 ∧ T ((x+1)+1)=9 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=0) ∨
     (u ((x+1)+1)=14 ∧ T ((x+1)+1)=9 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=0) ∨
     (u ((x+1)+1)=17 ∧ T ((x+1)+1)=14 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=0) ∨
     (u ((x+1)+1)=17 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=0 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=17 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=1 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=17 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=11 ∧ Q ((x+1)+1)=2 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=18 ∧ T ((x+1)+1)=16 ∧ R ((x+1)+1)=12 ∧ Q ((x+1)+1)=4 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=18 ∧ T ((x+1)+1)=17 ∧ R ((x+1)+1)=14 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1))) ∧
    (((u ((x+1)+1)=9 ∧ (columnSum e E) ((x+1)+1)=9 ∧ carry (columnSum e E) (((x+1)+1)+1)=1 ∧ carry (columnSum e E) (E-(((x+1)+1)+1))=0) ∨
   (u ((x+1)+1)=14 ∧ (columnSum e E) ((x+1)+1)=4 ∧ carry (columnSum e E) (((x+1)+1)+1)=0) ∨
   (u ((x+1)+1)=17 ∧ (columnSum e E) ((x+1)+1)=7 ∧ carry (columnSum e E) (((x+1)+1)+1)=0) ∨
   (u ((x+1)+1)=18 ∧ (columnSum e E) ((x+1)+1)=8 ∧ carry (columnSum e E) (((x+1)+1)+1)=0)) ∧
  carry (columnSum e E) (E-((x+1)+1))=0 ∧
  ((alternatingPhase 4 r)=4 → (columnSum a A) ((x+1)+1)=u ((x+1)+1) ∧ carry (columnSum a A) (A-((x+1)+1))=1 ∧ carry (columnSum a A) (((x+1)+1)+1)=u ((x+1)+1)/10 ∧
    (u ((x+1)+1)=9 → carry (columnSum a A) (A-(((x+1)+1)+1))=1)) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) ((x+1)+1)=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1)) ∧
    ((columnSum e E) ((x+1)+1)=9 → carry (columnSum a A) (A-((x+1)+1))=0 → carry (columnSum a A) (A-(((x+1)+1)+1))=0)))) ∧
  (u (x+1)=7 → (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u ((x+1)+1)=7 ∨ u ((x+1)+1)=8) ∧
    ((u ((x+1)+1)=7 ∧ T ((x+1)+1)=14 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=0) ∨
     (u ((x+1)+1)=7 ∧ T ((x+1)+1)=14 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=0 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=7 ∧ T ((x+1)+1)=14 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=1 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=7 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=11 ∧ Q ((x+1)+1)=2 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=7 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=12 ∧ Q ((x+1)+1)=4 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=8 ∧ T ((x+1)+1)=16 ∧ R ((x+1)+1)=14 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1))) ∧
    ((columnSum e E) ((x+1)+1)+2=u ((x+1)+1) ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) (((x+1)+1)+1)=0 ∧
  ((alternatingPhase 4 r)=4 → (columnSum a A) ((x+1)+1)+3=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1))) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) ((x+1)+1)+2=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1))))) ∧
  (u (x+1)=8 → (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u ((x+1)+1)=9 ∨ u ((x+1)+1)=12 ∨ u ((x+1)+1)=13) ∧
    ((u ((x+1)+1)=9 ∧ T ((x+1)+1)=9 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=0 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=12 ∧ T ((x+1)+1)=4 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=0 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=12 ∧ T ((x+1)+1)=4 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=1 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=12 ∧ T ((x+1)+1)=4 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=2 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=12 ∧ T ((x+1)+1)=5 ∧ R ((x+1)+1)=11 ∧ Q ((x+1)+1)=4 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=13 ∧ T ((x+1)+1)=6 ∧ R ((x+1)+1)=14 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1))) ∧
    (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  ((u ((x+1)+1)=9 ∧ (columnSum e E) ((x+1)+1)=6 ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) (((x+1)+1)+1)=0) ∨
   (u ((x+1)+1)=12 ∧ (columnSum e E) ((x+1)+1)=9 ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) (E-(((x+1)+1)+1))=0 ∧ carry (columnSum e E) (((x+1)+1)+1)=0) ∨
   (u ((x+1)+1)=13 ∧ (columnSum e E) ((x+1)+1)=9 ∧ carry (columnSum e E) (E-((x+1)+1))=1 ∧ carry (columnSum e E) (E-(((x+1)+1)+1))=1 ∧ carry (columnSum e E) (((x+1)+1)+1)=0)) ∧
  ((alternatingPhase 4 r)=4 → (columnSum a A) ((x+1)+1)+4=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1))) ∧
  ((alternatingPhase 4 r)=5 → u ((x+1)+1)=9 ∧ T ((x+1)+1)=9 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=0 ∧
    carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧
    carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1 ∧
    (columnSum e E) ((x+1)+1)=6 ∧ (columnSum a A) ((x+1)+1)+3=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1))))))) ∧
        (Q (x+1)=9 → x+2<A/2 ∧ 34≤L) ∧
        (Q (x+1)=9 → ∀ nextPhase, ¬ (let a := columnSum a A
          let e := columnSum e E
          let i := x+2
          let k := nextPhase
  (k = 4 ∨ k = 5) ∧
  a i = k + 9 * carry a (A-i) ∧
  carry a (i+1) = carry a (A-i) ∧
  e i = 9 ∧ carry e (i+1) = 0 ∧
  carry e (E-i) = 1 ∧ carry e (E-(i+1)) = 1 ∧
  carry u (i+1) = 1 ∧ carry u (L-(i+1)) = 0 ∧
  carry (nextColumns u L) (i+1) = 0 ∧
  carry (nextColumns u L) (L-(i+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1)) = 1)) ∧
        (Q (x+1)=9 → u (x+2)=13 →
          u (x+1)=8 ∧ alternatingPhase 4 r=4 ∧
          A=F+1 ∧
          carry (columnSum f F) F=1 ∧
          carry (columnSum a A) A=1 ∧
          carry (columnSum e E) E=1 ∧
          (∀ j, j<A → nextColumns (columnSum f F) F j=columnSum a A j) ∧
          (∀ j, j<E → nextColumns (columnSum a A) A j=columnSum e E j) ∧
          (∀ j, j<L → nextColumns (columnSum e E) E j=u j) ∧
          (
let a := (columnSum a A);
let e := (columnSum e E);
let u := u;
let A := A;
let E := E;
let L := L;
let i := (x+2);
let k := 5;
  let Q := nextColumns (nextColumns (nextColumns u L) L) L;
  (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := i;
let k := k;
  (
let a := a;
let e := e;
let A := A;
let E := E;
let i := i;
let k := k;
  (k=4 ∨ k=5) ∧
  a i=k+9*carry a (A-i) ∧ carry a (i+1)=carry a (A-i) ∧
  e i=9 ∧ carry e (i+1)=0 ∧
  carry e (E-i)=1 ∧ carry e (E-(i+1))=1
) ∧
  carry u (i+1)=1 ∧ carry u (L-(i+1))=0 ∧
  carry (nextColumns u L) (i+1)=0 ∧
  carry (nextColumns u L) (L-(i+1))=1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1)=1 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1))=0
) ∧ (
let q := Q;
let L := L;
let i := i;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ Q i=9

) ∧
          ∃ n, n<A/2-(x+2) ∧
            (
let a := (columnSum a A);
let e := (columnSum e E);
let u := u;
let A := A;
let E := E;
let L := L;
let i := ((x+2)+n);
let k := (P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 n);
  let Q := nextColumns (nextColumns (nextColumns u L) L) L;
  (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := i;
let k := k;
  (
let a := a;
let e := e;
let A := A;
let E := E;
let i := i;
let k := k;
  (k=4 ∨ k=5) ∧
  a i=k+9*carry a (A-i) ∧ carry a (i+1)=carry a (A-i) ∧
  e i=9 ∧ carry e (i+1)=0 ∧
  carry e (E-i)=1 ∧ carry e (E-(i+1))=1
) ∧
  carry u (i+1)=1 ∧ carry u (L-(i+1))=0 ∧
  carry (nextColumns u L) (i+1)=0 ∧
  carry (nextColumns u L) (L-(i+1))=1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1)=1 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1))=0
) ∧ (
let q := Q;
let L := L;
let i := i;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ Q i=9

) ∧
            (u (((x+2)+n)+1)=4 ∨ u (((x+2)+n)+1)=5) ∧
            (∀ j, j<n → u (((x+2)+j)+1)=9) ∧
            (∀ j, j≤n → (
let a := (columnSum a A);
let e := (columnSum e E);
let u := u;
let A := A;
let E := E;
let L := L;
let i := ((x+2)+j);
let k := (P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 j);
  let Q := nextColumns (nextColumns (nextColumns u L) L) L;
  (
let u := u;
let L := L;
let j := (i+1);
  let T := nextColumns u L;
  let R := nextColumns T L;
  let Q := nextColumns R L;
  carry u (L-(j+1))≤1 ∧ carry T (L-(j+1))≤1 ∧
  carry R (L-(j+1))≤1 ∧
  (u j=4 ∨ u j=5 ∨ u j=9) ∧
  ((u j=4 ∧ T j=9 ∧ R j=9 ∧ Q j=9 ∧ carry u (L-(j+1))=0 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=0 ∧ carry u (j+1)=0 ∧ carry T (j+1)=0 ∧ carry R (j+1)=1) ∨
   (u j=4 ∧ T j=10 ∧ R j=0 ∧ Q j=1 ∧ carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=0 ∧ carry R (L-(j+1))=0 ∧ carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
   (u j=4 ∧ T j=10 ∧ R j=0 ∧ Q j=2 ∧ carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=0 ∧ carry R (L-(j+1))=1 ∧ carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
   (u j=4 ∧ T j=10 ∧ R j=1 ∧ Q j=4 ∧ carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=1 ∧ carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
   (u j=5 ∧ T j=12 ∧ R j=4 ∧ Q j=9 ∧ carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=0 ∧ carry R (L-(j+1))=0 ∧ carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
   (u j=9 ∧ T j=9 ∧ R j=9 ∧ Q j=9 ∧ carry u (L-(j+1))=0 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=0 ∧ carry u (j+1)=1 ∧ carry T (j+1)=0 ∧ carry R (j+1)=1))
) ∧
  (
let q := Q;
let L := L;
let i := (i+1);
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ (
let q := Q;
let L := L;
let i := (i+1);
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  let w := nextColumns z (L+1);
  (q i=0 ∨ q i=1 ∨ q i=2 ∨ q i=4 ∨ q i=9) ∧
  (q i=2 → carry s (L+1-(i+1))=0 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=4 → carry s (L+1-(i+1))=1 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=9 → carry q (L-(i+1))=0 ∧ carry s (L+1-(i+1))=1 ∧
    carry z (L+1-(i+1))=0 ∧ s i=9 ∧ z i=9 ∧ w i=9 ∧
    carry q (i+1)=1 ∧ carry s (i+1)=0 ∧ carry z (i+1)=1)
) ∧
  9≤e (i+1) ∧ e (i+1)≤k+10 ∧
  (u (i+1)=4 → (
let a := a;
let e := e;
let A := A;
let E := E;
let i := i;
let k := k;
  e (i+1) = 14 ∧ carry e ((i+1)+1) = 1 ∧
  carry e (E-(i+1)) = 1 ∧ carry e (E-((i+1)+1)) ≤ 1 ∧
  carry a (i+1) ≤ 1 ∧ carry a (A-(i+1)) ≤ 1 ∧
  carry a ((i+1)+1) ≤ 1 ∧ carry a (A-((i+1)+1)) ≤ 1 ∧
  ((k = 4 ∧ a i = 4 ∧ a (i+1) = 9 ∧
      carry a (i+1) = 0 ∧ carry a (A-i) = 0 ∧
      carry a (A-(i+1)) = 1 ∧ carry a ((i+1)+1) = 0 ∧
      carry a (A-((i+1)+1)) = 1 ∧ (i+1)+1 < A) ∨
   (k = 5 ∧ a i = 5 ∧ a (i+1) = 9 ∧
      carry a (i+1) = 0 ∧ carry a (A-i) = 0 ∧
      carry a (A-(i+1)) = 0 ∧ carry a ((i+1)+1) = 0 ∧
      carry a (A-((i+1)+1)) = 0 ∧ (i+1)+1 < A) ∨
   (k = 5 ∧ a (i+1) = 18 ∧ carry a (A-(i+1)) = 1 ∧
      carry a ((i+1)+1) = 1 ∧ a i = 5 + 9 * carry a (i+1)))
)) ∧
  (u (i+1)=5 → (
let a := a;
let e := e;
let A := A;
let E := E;
let i := i;
let k := k;
  k=5 ∧ a i=5 ∧ carry a (i+1)=0 ∧ carry a (A-i)=0 ∧
  a (i+1)=9 ∧ carry a (A-(i+1))=1 ∧
  carry a ((i+1)+1)=0 ∧ carry a (A-((i+1)+1))=1 ∧
  e (i+1)=15 ∧ carry e ((i+1)+1)=1 ∧ carry e (E-(i+1))=1
)) ∧
  (u (i+1)=9 → (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := (i+1);
let k := (9-k);
  let Q := nextColumns (nextColumns (nextColumns u L) L) L;
  (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := i;
let k := k;
  (
let a := a;
let e := e;
let A := A;
let E := E;
let i := i;
let k := k;
  (k=4 ∨ k=5) ∧
  a i=k+9*carry a (A-i) ∧ carry a (i+1)=carry a (A-i) ∧
  e i=9 ∧ carry e (i+1)=0 ∧
  carry e (E-i)=1 ∧ carry e (E-(i+1))=1
) ∧
  carry u (i+1)=1 ∧ carry u (L-(i+1))=0 ∧
  carry (nextColumns u L) (i+1)=0 ∧
  carry (nextColumns u L) (L-(i+1))=1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1)=1 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1))=0
) ∧ (
let q := Q;
let L := L;
let i := i;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ Q i=9

))
)) ∧
            ((((x+2)+n)+1<A/2) ∨
              (((x+2)+n)+1=A/2 ∧
                (
let f := (columnSum f F);
let a := (columnSum a A);
let e := (columnSum e E);
let u := u;
let F := F;
let A := A;
let E := E;
let L := L;
let i := ((x+2)+n);
let k := (P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 n);
  let T := nextColumns u L;
  let R := nextColumns T L;
  let Q := nextColumns R L;
  F=2*(i+1) ∧ A=2*(i+1)+1 ∧ E=2*(i+1)+2 ∧ L=2*(i+1)+3 ∧
  k=5 ∧ a i=14 ∧ a (i+1)=18 ∧ e (i+1)=14 ∧ e ((i+1)+1)=14 ∧
  u (i+1)=4 ∧ T (i+1)=10 ∧ R (i+1)=0 ∧ Q (i+1)=1 ∧
  u ((i+1)+1)=10 ∧ T ((i+1)+1)=0 ∧ R ((i+1)+1)=2 ∧ Q ((i+1)+1)=4 ∧
  carry u ((i+1)+1)=0 ∧ carry u (L-((i+1)+1))=1 ∧
  carry T ((i+1)+1)=1 ∧ carry T (L-((i+1)+1))=0 ∧
  carry R ((i+1)+1)=0 ∧ carry R (L-((i+1)+1))=0 ∧
  ((f i=9 ∧ f (i+1)=9 ∧ f (i-1)=5 ∧ carry f i=0 ∧ carry f (i+1)=0) ∨
   (f i=18 ∧ f (i+1)=18 ∧ f (i-1)=5 ∧ carry f i=0 ∧ carry f (i+1)=1) ∨
   (f i=18 ∧ f (i+1)=18 ∧ f (i-1)=14 ∧ carry f i=1 ∧ carry f (i+1)=1))
))) ∧
            (u (((x+2)+n)+1)=5 →
              (
let a := (columnSum a A);
let e := (columnSum e E);
let u := u;
let A := A;
let E := E;
let L := L;
let i := ((x+2)+n);
  let T := nextColumns u L;
  let R := nextColumns T L;
  let Q := nextColumns R L;
  let j := (i+1)+1;
  let eta := carry u (L-(j+1));
  let theta := carry T (L-(j+1));
  let phi := carry R (L-(j+1));
  a j=14 ∧ e j=4 ∧ u j=10 ∧
  carry a j=0 ∧ carry a (A-j)=1 ∧ carry a (j+1)=1 ∧ carry e (j+1)=0 ∧ carry e (E-j)=0 ∧
  (
let q := Q;
let L := L;
let i := j;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ (
let q := Q;
let L := L;
let i := j;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  let w := nextColumns z (L+1);
  (q i=0 ∨ q i=1 ∨ q i=2 ∨ q i=4 ∨ q i=9) ∧
  (q i=2 → carry s (L+1-(i+1))=0 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=4 → carry s (L+1-(i+1))=1 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=9 → carry q (L-(i+1))=0 ∧ carry s (L+1-(i+1))=1 ∧
    carry z (L+1-(i+1))=0 ∧ s i=9 ∧ z i=9 ∧ w i=9 ∧
    carry q (i+1)=1 ∧ carry s (i+1)=0 ∧ carry z (i+1)=1)
) ∧
  (Q j=2 ∨ Q j=4 ∨ Q j=9) ∧
  carry u (j+1)=1 ∧ carry T (j+1)=0 ∧ carry R (j+1)=0 ∧
  ((eta=0 ∧ T j=0 ∧ phi=0 ∧ R j=1+theta ∧
      Q j=2+2*theta ∧ (Q j=2 ∨ Q j=4)) ∨
   (eta=1 ∧ theta=1 ∧ phi=1 ∧ T j=1 ∧ R j=4 ∧ Q j=9))
)))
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
        (
  ((alternatingPhase 4 r) = 4 ∨ (alternatingPhase 4 r) = 5) ∧
  (columnSum a A) (12+r) = (alternatingPhase 4 r) + 9 * carry (columnSum a A) (A-(12+r)) ∧
  carry (columnSum a A) ((12+r)+1) = carry (columnSum a A) (A-(12+r)) ∧
  (columnSum e E) (12+r) = 9 ∧ carry (columnSum e E) ((12+r)+1) = 0 ∧
  carry (columnSum e E) (E-(12+r)) = 1 ∧ carry (columnSum e E) (E-((12+r)+1)) = 1 ∧
  carry u ((12+r)+1) = 1 ∧ carry u (L-((12+r)+1)) = 0 ∧
  carry (nextColumns u L) ((12+r)+1) = 0 ∧
  carry (nextColumns u L) (L-((12+r)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) ((12+r)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((12+r)+1)) = 1
        ) ∧
        u x=4 ∧
        (∀ j, 13≤j → j<x → u j=9) ∧
        (∀ j, 13≤j → j≤x → (
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u j = 4 ∨ u j = 9) ∧
  carry u (L-(j+1)) = 0 ∧ T j = 9 ∧ carry T (L-(j+1)) = 1 ∧
  R j = 9 ∧ carry R (L-(j+1)) = 1 ∧ Q j = 9 ∧
  carry T (j+1) = 0 ∧ carry R (j+1) = 0 ∧
  ((u j = 4 ∧ carry u (j+1) = 0) ∨
   (u j = 9 ∧ carry u (j+1) = 1))
        )) ∧
        E=A+1 ∧ L=E+1 ∧
        x+1<A ∧ x+1<E ∧ x+1<L ∧
        (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  Q ((x+1)-1)=9 ∧ carry Q (x+1)=1 ∧
  carry Q (L-((x+1)-1))=0 ∧ carry Q (L-(x+1))=0 ∧
  carry s (x+1)=0 ∧ carry s (L+1-(x+1))=1 ∧
  carry z (x+1)=1 ∧ carry z (L+1-(x+1))=0) ∧
        (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  let w := nextColumns z (L+1)
  (Q (x+1)=0 ∨ Q (x+1)=1 ∨ Q (x+1)=2 ∨ Q (x+1)=4 ∨ Q (x+1)=9) ∧
  (Q (x+1)=2 → carry s (L+1-((x+1)+1))=0 ∧ carry z (L+1-((x+1)+1))=0) ∧
  (Q (x+1)=4 → carry s (L+1-((x+1)+1))=1 ∧ carry z (L+1-((x+1)+1))=0) ∧
  (Q (x+1)=9 → carry Q (L-((x+1)+1))=0 ∧ carry s (L+1-((x+1)+1))=1 ∧
    carry z (L+1-((x+1)+1))=0 ∧ s (x+1)=9 ∧ z (x+1)=9 ∧ w (x+1)=9 ∧
    carry Q ((x+1)+1)=1 ∧ carry s ((x+1)+1)=0 ∧ carry z ((x+1)+1)=1)) ∧
        (
        ((((alternatingPhase 4 r) = 4 ∨ (alternatingPhase 4 r) = 5) ∧
  (columnSum a A) (12+r) = (alternatingPhase 4 r) + 9 * carry (columnSum a A) (A-(12+r)) ∧
  carry (columnSum a A) ((12+r)+1) = carry (columnSum a A) (A-(12+r)) ∧
  (columnSum e E) (12+r) = 9 ∧ carry (columnSum e E) ((12+r)+1) = 0 ∧
  carry (columnSum e E) (E-(12+r)) = 1 ∧ carry (columnSum e E) (E-((12+r)+1)) = 1 ∧
  carry u ((12+r)+1) = 1 ∧ carry u (L-((12+r)+1)) = 0 ∧
  carry (nextColumns u L) ((12+r)+1) = 0 ∧
  carry (nextColumns u L) (L-((12+r)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) ((12+r)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((12+r)+1)) = 1) ∧
          (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u x = 4 ∨ u x = 9) ∧
  carry u (L-(x+1)) = 0 ∧ T x = 9 ∧ carry T (L-(x+1)) = 1 ∧
  R x = 9 ∧ carry R (L-(x+1)) = 1 ∧ Q x = 9 ∧
  carry T (x+1) = 0 ∧ carry R (x+1) = 0 ∧
  ((u x = 4 ∧ carry u (x+1) = 0) ∨
   (u x = 9 ∧ carry u (x+1) = 1))) ∧
          ((columnSum e E) ((12+r)+1) = 14 ∧ carry (columnSum e E) (((12+r)+1)+1) = 1 ∧
  carry (columnSum e E) (E-((12+r)+1)) = 1 ∧ carry (columnSum e E) (E-(((12+r)+1)+1)) ≤ 1 ∧
  carry (columnSum a A) ((12+r)+1) ≤ 1 ∧ carry (columnSum a A) (A-((12+r)+1)) ≤ 1 ∧
  carry (columnSum a A) (((12+r)+1)+1) ≤ 1 ∧ carry (columnSum a A) (A-(((12+r)+1)+1)) ≤ 1 ∧
  (((alternatingPhase 4 r) = 4 ∧ (columnSum a A) (12+r) = 4 ∧ (columnSum a A) ((12+r)+1) = 9 ∧
      carry (columnSum a A) ((12+r)+1) = 0 ∧ carry (columnSum a A) (A-(12+r)) = 0 ∧
      carry (columnSum a A) (A-((12+r)+1)) = 1 ∧ carry (columnSum a A) (((12+r)+1)+1) = 0 ∧
      carry (columnSum a A) (A-(((12+r)+1)+1)) = 1 ∧ ((12+r)+1)+1 < A) ∨
   ((alternatingPhase 4 r) = 5 ∧ (columnSum a A) (12+r) = 5 ∧ (columnSum a A) ((12+r)+1) = 9 ∧
      carry (columnSum a A) ((12+r)+1) = 0 ∧ carry (columnSum a A) (A-(12+r)) = 0 ∧
      carry (columnSum a A) (A-((12+r)+1)) = 0 ∧ carry (columnSum a A) (((12+r)+1)+1) = 0 ∧
      carry (columnSum a A) (A-(((12+r)+1)+1)) = 0 ∧ ((12+r)+1)+1 < A) ∨
   ((alternatingPhase 4 r) = 5 ∧ (columnSum a A) ((12+r)+1) = 18 ∧ carry (columnSum a A) (A-((12+r)+1)) = 1 ∧
      carry (columnSum a A) (((12+r)+1)+1) = 1 ∧ (columnSum a A) (12+r) = 5 + 9 * carry (columnSum a A) ((12+r)+1))))) ∧
        (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-((x+1)+1))
  let theta := carry T (L-((x+1)+1))
  let phi := carry R (L-((x+1)+1))
  (u (x+1)=4 ∨ u (x+1)=7 ∨ u (x+1)=8) ∧ carry u ((x+1)+1)=0 ∧
  ((u (x+1)=4 ∧ T (x+1)=9 ∧ R (x+1)=9 ∧ Q (x+1)=9 ∧ eta=1 ∧ theta=1 ∧ phi=1 ∧ carry T ((x+1)+1)=0 ∧ carry R ((x+1)+1)=0) ∨
   (u (x+1)=7 ∧ T (x+1)=14 ∧ R (x+1)=9 ∧ Q (x+1)=9 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=0) ∨
   (u (x+1)=7 ∧ T (x+1)=15 ∧ R (x+1)=10 ∧ Q (x+1)=0 ∧ eta=1 ∧ theta=0 ∧ phi=0 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=7 ∧ T (x+1)=15 ∧ R (x+1)=10 ∧ Q (x+1)=1 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=7 ∧ T (x+1)=15 ∧ R (x+1)=11 ∧ Q (x+1)=2 ∧ eta=1 ∧ theta=1 ∧ phi=0 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=8 ∧ T (x+1)=16 ∧ R (x+1)=12 ∧ Q (x+1)=4 ∧ eta=0 ∧ theta=0 ∧ phi=0 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=8 ∧ T (x+1)=17 ∧ R (x+1)=14 ∧ Q (x+1)=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1))) ∧
        ((u (x+1)=4 → (columnSum e E) (x+1)=9 ∧ carry (columnSum e E) (E-(x+1))=0 ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) ((x+1)+1)=1) ∧
  (u (x+1)=7 → ((columnSum e E) (x+1)=2 ∧ carry (columnSum e E) (E-(x+1))=0 ∧ carry (columnSum e E) ((x+1)+1)=0) ∨
    ((columnSum e E) (x+1)=11 ∧ carry (columnSum e E) (E-(x+1))=1 ∧ carry (columnSum e E) ((x+1)+1)=1)) ∧
  (u (x+1)=8 → ((columnSum e E) (x+1)=3 ∧ carry (columnSum e E) (E-(x+1))=0 ∧ carry (columnSum e E) ((x+1)+1)=0) ∨
    ((columnSum e E) (x+1)=12 ∧ carry (columnSum e E) (E-(x+1))=1 ∧ carry (columnSum e E) ((x+1)+1)=1))) ∧
        (let j := (12+r)+1
  let z := j+1
  ((alternatingPhase 4 r)=4 →
    (u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=9 ∧ carry (columnSum a A) (z+1)=0 ∧ carry (columnSum a A) (A-(z+1))=1) ∨
    (u z=7 ∧ (columnSum e E) z=2 ∧ (columnSum a A) z=12 ∧ carry (columnSum a A) (z+1)=1) ∨
    (u z=8 ∧ (columnSum e E) z=3 ∧ (columnSum a A) z=13 ∧ carry (columnSum a A) (z+1)=1)) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) j=9 →
    (u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=0 ∧ carry (columnSum a A) (z+1)=0) ∨
    (u z=7 ∧ (columnSum e E) z=11 ∧ (columnSum a A) z=2 ∧ carry (columnSum a A) (z+1)=0) ∨
    (u z=8 ∧ (columnSum e E) z=12 ∧ (columnSum a A) z=3 ∧ carry (columnSum a A) (z+1)=0)) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) j=18 →
    (carry (columnSum a A) (A-z)=0 ∧
      ((u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=0 ∧ carry (columnSum a A) (z+1)=0) ∨
       (u z=7 ∧ (columnSum e E) z=11 ∧ (columnSum a A) z=2 ∧ carry (columnSum a A) (z+1)=0) ∨
       (u z=8 ∧ (columnSum e E) z=12 ∧ (columnSum a A) z=3 ∧ carry (columnSum a A) (z+1)=0))) ∨
    (carry (columnSum a A) (A-z)=1 ∧
      ((u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=9 ∧ carry (columnSum a A) (z+1)=1 ∧ carry (columnSum a A) (A-(z+1))=1) ∨
       (u z=7 ∧ (columnSum e E) z=11 ∧ (columnSum a A) z=11 ∧ carry (columnSum a A) (z+1)=1) ∨
       (u z=8 ∧ (columnSum e E) z=12 ∧ (columnSum a A) z=12 ∧ carry (columnSum a A) (z+1)=1)))))
        ) ∧
        (∀ nextPhase, ¬ ((nextPhase = 4 ∨ nextPhase = 5) ∧
  (columnSum a A) (x+1) = nextPhase + 9 * carry (columnSum a A) (A-(x+1)) ∧
  carry (columnSum a A) ((x+1)+1) = carry (columnSum a A) (A-(x+1)) ∧
  (columnSum e E) (x+1) = 9 ∧ carry (columnSum e E) ((x+1)+1) = 0 ∧
  carry (columnSum e E) (E-(x+1)) = 1 ∧ carry (columnSum e E) (E-((x+1)+1)) = 1 ∧
  carry u ((x+1)+1) = 1 ∧ carry u (L-((x+1)+1)) = 0 ∧
  carry (nextColumns u L) ((x+1)+1) = 0 ∧
  carry (nextColumns u L) (L-((x+1)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) ((x+1)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((x+1)+1)) = 1)) ∧
        (Q (x+1)=9 → x+2<A ∧ x+2<E ∧ x+2<L ∧
          (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  Q ((x+2)-1)=9 ∧ carry Q (x+2)=1 ∧
  carry Q (L-((x+2)-1))=0 ∧ carry Q (L-(x+2))=0 ∧
  carry s (x+2)=0 ∧ carry s (L+1-(x+2))=1 ∧
  carry z (x+2)=1 ∧ carry z (L+1-(x+2))=0) ∧
          (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  let w := nextColumns z (L+1)
  (Q (x+2)=0 ∨ Q (x+2)=1 ∨ Q (x+2)=2 ∨ Q (x+2)=4 ∨ Q (x+2)=9) ∧
  (Q (x+2)=2 → carry s (L+1-((x+2)+1))=0 ∧ carry z (L+1-((x+2)+1))=0) ∧
  (Q (x+2)=4 → carry s (L+1-((x+2)+1))=1 ∧ carry z (L+1-((x+2)+1))=0) ∧
  (Q (x+2)=9 → carry Q (L-((x+2)+1))=0 ∧ carry s (L+1-((x+2)+1))=1 ∧
    carry z (L+1-((x+2)+1))=0 ∧ s (x+2)=9 ∧ z (x+2)=9 ∧ w (x+2)=9 ∧
    carry Q ((x+2)+1)=1 ∧ carry s ((x+2)+1)=0 ∧ carry z ((x+2)+1)=1)) ∧
          ((u (x+1)=4 → (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u ((x+1)+1)=9 ∨ u ((x+1)+1)=14 ∨ u ((x+1)+1)=17 ∨ u ((x+1)+1)=18) ∧
    ((u ((x+1)+1)=9 ∧ T ((x+1)+1)=9 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=0) ∨
     (u ((x+1)+1)=14 ∧ T ((x+1)+1)=9 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=0) ∨
     (u ((x+1)+1)=17 ∧ T ((x+1)+1)=14 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=0) ∨
     (u ((x+1)+1)=17 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=0 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=17 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=1 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=17 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=11 ∧ Q ((x+1)+1)=2 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=18 ∧ T ((x+1)+1)=16 ∧ R ((x+1)+1)=12 ∧ Q ((x+1)+1)=4 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=18 ∧ T ((x+1)+1)=17 ∧ R ((x+1)+1)=14 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1))) ∧
    (((u ((x+1)+1)=9 ∧ (columnSum e E) ((x+1)+1)=9 ∧ carry (columnSum e E) (((x+1)+1)+1)=1 ∧ carry (columnSum e E) (E-(((x+1)+1)+1))=0) ∨
   (u ((x+1)+1)=14 ∧ (columnSum e E) ((x+1)+1)=4 ∧ carry (columnSum e E) (((x+1)+1)+1)=0) ∨
   (u ((x+1)+1)=17 ∧ (columnSum e E) ((x+1)+1)=7 ∧ carry (columnSum e E) (((x+1)+1)+1)=0) ∨
   (u ((x+1)+1)=18 ∧ (columnSum e E) ((x+1)+1)=8 ∧ carry (columnSum e E) (((x+1)+1)+1)=0)) ∧
  carry (columnSum e E) (E-((x+1)+1))=0 ∧
  ((alternatingPhase 4 r)=4 → (columnSum a A) ((x+1)+1)=u ((x+1)+1) ∧ carry (columnSum a A) (A-((x+1)+1))=1 ∧ carry (columnSum a A) (((x+1)+1)+1)=u ((x+1)+1)/10 ∧
    (u ((x+1)+1)=9 → carry (columnSum a A) (A-(((x+1)+1)+1))=1)) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) ((x+1)+1)=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1)) ∧
    ((columnSum e E) ((x+1)+1)=9 → carry (columnSum a A) (A-((x+1)+1))=0 → carry (columnSum a A) (A-(((x+1)+1)+1))=0)))) ∧
  (u (x+1)=7 → (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u ((x+1)+1)=7 ∨ u ((x+1)+1)=8) ∧
    ((u ((x+1)+1)=7 ∧ T ((x+1)+1)=14 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=0) ∨
     (u ((x+1)+1)=7 ∧ T ((x+1)+1)=14 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=0 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=7 ∧ T ((x+1)+1)=14 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=1 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=7 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=11 ∧ Q ((x+1)+1)=2 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=7 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=12 ∧ Q ((x+1)+1)=4 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=8 ∧ T ((x+1)+1)=16 ∧ R ((x+1)+1)=14 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1))) ∧
    ((columnSum e E) ((x+1)+1)+2=u ((x+1)+1) ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) (((x+1)+1)+1)=0 ∧
  ((alternatingPhase 4 r)=4 → (columnSum a A) ((x+1)+1)+3=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1))) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) ((x+1)+1)+2=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1))))) ∧
  (u (x+1)=8 → (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u ((x+1)+1)=9 ∨ u ((x+1)+1)=12 ∨ u ((x+1)+1)=13) ∧
    ((u ((x+1)+1)=9 ∧ T ((x+1)+1)=9 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=0 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=12 ∧ T ((x+1)+1)=4 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=0 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=12 ∧ T ((x+1)+1)=4 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=1 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=12 ∧ T ((x+1)+1)=4 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=2 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=12 ∧ T ((x+1)+1)=5 ∧ R ((x+1)+1)=11 ∧ Q ((x+1)+1)=4 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=13 ∧ T ((x+1)+1)=6 ∧ R ((x+1)+1)=14 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1))) ∧
    (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  ((u ((x+1)+1)=9 ∧ (columnSum e E) ((x+1)+1)=6 ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) (((x+1)+1)+1)=0) ∨
   (u ((x+1)+1)=12 ∧ (columnSum e E) ((x+1)+1)=9 ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) (E-(((x+1)+1)+1))=0 ∧ carry (columnSum e E) (((x+1)+1)+1)=0) ∨
   (u ((x+1)+1)=13 ∧ (columnSum e E) ((x+1)+1)=9 ∧ carry (columnSum e E) (E-((x+1)+1))=1 ∧ carry (columnSum e E) (E-(((x+1)+1)+1))=1 ∧ carry (columnSum e E) (((x+1)+1)+1)=0)) ∧
  ((alternatingPhase 4 r)=4 → (columnSum a A) ((x+1)+1)+4=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1))) ∧
  ((alternatingPhase 4 r)=5 → u ((x+1)+1)=9 ∧ T ((x+1)+1)=9 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=0 ∧
    carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧
    carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1 ∧
    (columnSum e E) ((x+1)+1)=6 ∧ (columnSum a A) ((x+1)+1)+3=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1))))))) ∧
        (Q (x+1)=9 → x+2<A/2 ∧ 34≤L) ∧
        (Q (x+1)=9 → ∀ nextPhase, ¬ (let a := columnSum a A
          let e := columnSum e E
          let i := x+2
          let k := nextPhase
  (k = 4 ∨ k = 5) ∧
  a i = k + 9 * carry a (A-i) ∧
  carry a (i+1) = carry a (A-i) ∧
  e i = 9 ∧ carry e (i+1) = 0 ∧
  carry e (E-i) = 1 ∧ carry e (E-(i+1)) = 1 ∧
  carry u (i+1) = 1 ∧ carry u (L-(i+1)) = 0 ∧
  carry (nextColumns u L) (i+1) = 0 ∧
  carry (nextColumns u L) (L-(i+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1)) = 1)) ∧
        (Q (x+1)=9 → u (x+2)=13 →
          u (x+1)=8 ∧ alternatingPhase 4 r=4 ∧
          A=F+1 ∧
          carry (columnSum f F) F=1 ∧
          carry (columnSum a A) A=1 ∧
          carry (columnSum e E) E=1 ∧
          (∀ j, j<A → nextColumns (columnSum f F) F j=columnSum a A j) ∧
          (∀ j, j<E → nextColumns (columnSum a A) A j=columnSum e E j) ∧
          (∀ j, j<L → nextColumns (columnSum e E) E j=u j) ∧
          (
let a := (columnSum a A);
let e := (columnSum e E);
let u := u;
let A := A;
let E := E;
let L := L;
let i := (x+2);
let k := 5;
  let Q := nextColumns (nextColumns (nextColumns u L) L) L;
  (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := i;
let k := k;
  (
let a := a;
let e := e;
let A := A;
let E := E;
let i := i;
let k := k;
  (k=4 ∨ k=5) ∧
  a i=k+9*carry a (A-i) ∧ carry a (i+1)=carry a (A-i) ∧
  e i=9 ∧ carry e (i+1)=0 ∧
  carry e (E-i)=1 ∧ carry e (E-(i+1))=1
) ∧
  carry u (i+1)=1 ∧ carry u (L-(i+1))=0 ∧
  carry (nextColumns u L) (i+1)=0 ∧
  carry (nextColumns u L) (L-(i+1))=1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1)=1 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1))=0
) ∧ (
let q := Q;
let L := L;
let i := i;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ Q i=9

) ∧
          ∃ n, n<A/2-(x+2) ∧
            (
let a := (columnSum a A);
let e := (columnSum e E);
let u := u;
let A := A;
let E := E;
let L := L;
let i := ((x+2)+n);
let k := (P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 n);
  let Q := nextColumns (nextColumns (nextColumns u L) L) L;
  (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := i;
let k := k;
  (
let a := a;
let e := e;
let A := A;
let E := E;
let i := i;
let k := k;
  (k=4 ∨ k=5) ∧
  a i=k+9*carry a (A-i) ∧ carry a (i+1)=carry a (A-i) ∧
  e i=9 ∧ carry e (i+1)=0 ∧
  carry e (E-i)=1 ∧ carry e (E-(i+1))=1
) ∧
  carry u (i+1)=1 ∧ carry u (L-(i+1))=0 ∧
  carry (nextColumns u L) (i+1)=0 ∧
  carry (nextColumns u L) (L-(i+1))=1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1)=1 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1))=0
) ∧ (
let q := Q;
let L := L;
let i := i;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ Q i=9

) ∧
            (u (((x+2)+n)+1)=4 ∨ u (((x+2)+n)+1)=5) ∧
            (∀ j, j<n → u (((x+2)+j)+1)=9) ∧
            (∀ j, j≤n → (
let a := (columnSum a A);
let e := (columnSum e E);
let u := u;
let A := A;
let E := E;
let L := L;
let i := ((x+2)+j);
let k := (P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 j);
  let Q := nextColumns (nextColumns (nextColumns u L) L) L;
  (
let u := u;
let L := L;
let j := (i+1);
  let T := nextColumns u L;
  let R := nextColumns T L;
  let Q := nextColumns R L;
  carry u (L-(j+1))≤1 ∧ carry T (L-(j+1))≤1 ∧
  carry R (L-(j+1))≤1 ∧
  (u j=4 ∨ u j=5 ∨ u j=9) ∧
  ((u j=4 ∧ T j=9 ∧ R j=9 ∧ Q j=9 ∧ carry u (L-(j+1))=0 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=0 ∧ carry u (j+1)=0 ∧ carry T (j+1)=0 ∧ carry R (j+1)=1) ∨
   (u j=4 ∧ T j=10 ∧ R j=0 ∧ Q j=1 ∧ carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=0 ∧ carry R (L-(j+1))=0 ∧ carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
   (u j=4 ∧ T j=10 ∧ R j=0 ∧ Q j=2 ∧ carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=0 ∧ carry R (L-(j+1))=1 ∧ carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
   (u j=4 ∧ T j=10 ∧ R j=1 ∧ Q j=4 ∧ carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=1 ∧ carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
   (u j=5 ∧ T j=12 ∧ R j=4 ∧ Q j=9 ∧ carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=0 ∧ carry R (L-(j+1))=0 ∧ carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
   (u j=9 ∧ T j=9 ∧ R j=9 ∧ Q j=9 ∧ carry u (L-(j+1))=0 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=0 ∧ carry u (j+1)=1 ∧ carry T (j+1)=0 ∧ carry R (j+1)=1))
) ∧
  (
let q := Q;
let L := L;
let i := (i+1);
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ (
let q := Q;
let L := L;
let i := (i+1);
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  let w := nextColumns z (L+1);
  (q i=0 ∨ q i=1 ∨ q i=2 ∨ q i=4 ∨ q i=9) ∧
  (q i=2 → carry s (L+1-(i+1))=0 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=4 → carry s (L+1-(i+1))=1 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=9 → carry q (L-(i+1))=0 ∧ carry s (L+1-(i+1))=1 ∧
    carry z (L+1-(i+1))=0 ∧ s i=9 ∧ z i=9 ∧ w i=9 ∧
    carry q (i+1)=1 ∧ carry s (i+1)=0 ∧ carry z (i+1)=1)
) ∧
  9≤e (i+1) ∧ e (i+1)≤k+10 ∧
  (u (i+1)=4 → (
let a := a;
let e := e;
let A := A;
let E := E;
let i := i;
let k := k;
  e (i+1) = 14 ∧ carry e ((i+1)+1) = 1 ∧
  carry e (E-(i+1)) = 1 ∧ carry e (E-((i+1)+1)) ≤ 1 ∧
  carry a (i+1) ≤ 1 ∧ carry a (A-(i+1)) ≤ 1 ∧
  carry a ((i+1)+1) ≤ 1 ∧ carry a (A-((i+1)+1)) ≤ 1 ∧
  ((k = 4 ∧ a i = 4 ∧ a (i+1) = 9 ∧
      carry a (i+1) = 0 ∧ carry a (A-i) = 0 ∧
      carry a (A-(i+1)) = 1 ∧ carry a ((i+1)+1) = 0 ∧
      carry a (A-((i+1)+1)) = 1 ∧ (i+1)+1 < A) ∨
   (k = 5 ∧ a i = 5 ∧ a (i+1) = 9 ∧
      carry a (i+1) = 0 ∧ carry a (A-i) = 0 ∧
      carry a (A-(i+1)) = 0 ∧ carry a ((i+1)+1) = 0 ∧
      carry a (A-((i+1)+1)) = 0 ∧ (i+1)+1 < A) ∨
   (k = 5 ∧ a (i+1) = 18 ∧ carry a (A-(i+1)) = 1 ∧
      carry a ((i+1)+1) = 1 ∧ a i = 5 + 9 * carry a (i+1)))
)) ∧
  (u (i+1)=5 → (
let a := a;
let e := e;
let A := A;
let E := E;
let i := i;
let k := k;
  k=5 ∧ a i=5 ∧ carry a (i+1)=0 ∧ carry a (A-i)=0 ∧
  a (i+1)=9 ∧ carry a (A-(i+1))=1 ∧
  carry a ((i+1)+1)=0 ∧ carry a (A-((i+1)+1))=1 ∧
  e (i+1)=15 ∧ carry e ((i+1)+1)=1 ∧ carry e (E-(i+1))=1
)) ∧
  (u (i+1)=9 → (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := (i+1);
let k := (9-k);
  let Q := nextColumns (nextColumns (nextColumns u L) L) L;
  (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := i;
let k := k;
  (
let a := a;
let e := e;
let A := A;
let E := E;
let i := i;
let k := k;
  (k=4 ∨ k=5) ∧
  a i=k+9*carry a (A-i) ∧ carry a (i+1)=carry a (A-i) ∧
  e i=9 ∧ carry e (i+1)=0 ∧
  carry e (E-i)=1 ∧ carry e (E-(i+1))=1
) ∧
  carry u (i+1)=1 ∧ carry u (L-(i+1))=0 ∧
  carry (nextColumns u L) (i+1)=0 ∧
  carry (nextColumns u L) (L-(i+1))=1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1)=1 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1))=0
) ∧ (
let q := Q;
let L := L;
let i := i;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ Q i=9

))
)) ∧
            ((((x+2)+n)+1<A/2) ∨
              (((x+2)+n)+1=A/2 ∧
                (
let f := (columnSum f F);
let a := (columnSum a A);
let e := (columnSum e E);
let u := u;
let F := F;
let A := A;
let E := E;
let L := L;
let i := ((x+2)+n);
let k := (P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 n);
  let T := nextColumns u L;
  let R := nextColumns T L;
  let Q := nextColumns R L;
  F=2*(i+1) ∧ A=2*(i+1)+1 ∧ E=2*(i+1)+2 ∧ L=2*(i+1)+3 ∧
  k=5 ∧ a i=14 ∧ a (i+1)=18 ∧ e (i+1)=14 ∧ e ((i+1)+1)=14 ∧
  u (i+1)=4 ∧ T (i+1)=10 ∧ R (i+1)=0 ∧ Q (i+1)=1 ∧
  u ((i+1)+1)=10 ∧ T ((i+1)+1)=0 ∧ R ((i+1)+1)=2 ∧ Q ((i+1)+1)=4 ∧
  carry u ((i+1)+1)=0 ∧ carry u (L-((i+1)+1))=1 ∧
  carry T ((i+1)+1)=1 ∧ carry T (L-((i+1)+1))=0 ∧
  carry R ((i+1)+1)=0 ∧ carry R (L-((i+1)+1))=0 ∧
  ((f i=9 ∧ f (i+1)=9 ∧ f (i-1)=5 ∧ carry f i=0 ∧ carry f (i+1)=0) ∨
   (f i=18 ∧ f (i+1)=18 ∧ f (i-1)=5 ∧ carry f i=0 ∧ carry f (i+1)=1) ∨
   (f i=18 ∧ f (i+1)=18 ∧ f (i-1)=14 ∧ carry f i=1 ∧ carry f (i+1)=1))
))) ∧
            (u (((x+2)+n)+1)=5 →
              (
let a := (columnSum a A);
let e := (columnSum e E);
let u := u;
let A := A;
let E := E;
let L := L;
let i := ((x+2)+n);
  let T := nextColumns u L;
  let R := nextColumns T L;
  let Q := nextColumns R L;
  let j := (i+1)+1;
  let eta := carry u (L-(j+1));
  let theta := carry T (L-(j+1));
  let phi := carry R (L-(j+1));
  a j=14 ∧ e j=4 ∧ u j=10 ∧
  carry a j=0 ∧ carry a (A-j)=1 ∧ carry a (j+1)=1 ∧ carry e (j+1)=0 ∧ carry e (E-j)=0 ∧
  (
let q := Q;
let L := L;
let i := j;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ (
let q := Q;
let L := L;
let i := j;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  let w := nextColumns z (L+1);
  (q i=0 ∨ q i=1 ∨ q i=2 ∨ q i=4 ∨ q i=9) ∧
  (q i=2 → carry s (L+1-(i+1))=0 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=4 → carry s (L+1-(i+1))=1 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=9 → carry q (L-(i+1))=0 ∧ carry s (L+1-(i+1))=1 ∧
    carry z (L+1-(i+1))=0 ∧ s i=9 ∧ z i=9 ∧ w i=9 ∧
    carry q (i+1)=1 ∧ carry s (i+1)=0 ∧ carry z (i+1)=1)
) ∧
  (Q j=2 ∨ Q j=4 ∨ Q j=9) ∧
  carry u (j+1)=1 ∧ carry T (j+1)=0 ∧ carry R (j+1)=0 ∧
  ((eta=0 ∧ T j=0 ∧ phi=0 ∧ R j=1+theta ∧
      Q j=2+2*theta ∧ (Q j=2 ∨ Q j=4)) ∨
   (eta=1 ∧ theta=1 ∧ phi=1 ∧ T j=1 ∧ R j=4 ∧ Q j=9))
)) ∧
            (u (((x+2)+n)+1)=5 →
              Q ((((x+2)+n)+1)+1)=9 →
              (
let a := (columnSum a A);
let e := (columnSum e E);
let u := u;
let A := A;
let E := E;
let L := L;
let i := ((x+2)+n);
  let T := nextColumns u L;
  let R := nextColumns T L;
  let Q := nextColumns R L;
  let m := ((i+1)+1)+1;
  m<A/2 ∧ u m=14 ∧ T m=9 ∧ R m=9 ∧ Q m=9 ∧
  (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := m;
let k := 4;
  (k = 4 ∨ k = 5) ∧
  a i = k + 9 * carry a (A-i) ∧
  carry a (i+1) = carry a (A-i) ∧
  e i = 9 ∧ carry e (i+1) = 0 ∧
  carry e (E-i) = 1 ∧ carry e (E-(i+1)) = 1 ∧
  carry u (i+1) = 1 ∧ carry u (L-(i+1)) = 0 ∧
  carry (nextColumns u L) (i+1) = 0 ∧
  carry (nextColumns u L) (L-(i+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1)) = 1
) ∧
  (
let q := Q;
let L := L;
let i := m;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ (
let q := Q;
let L := L;
let i := m;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  let w := nextColumns z (L+1);
  (q i=0 ∨ q i=1 ∨ q i=2 ∨ q i=4 ∨ q i=9) ∧
  (q i=2 → carry s (L+1-(i+1))=0 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=4 → carry s (L+1-(i+1))=1 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=9 → carry q (L-(i+1))=0 ∧ carry s (L+1-(i+1))=1 ∧
    carry z (L+1-(i+1))=0 ∧ s i=9 ∧ z i=9 ∧ w i=9 ∧
    carry q (i+1)=1 ∧ carry s (i+1)=0 ∧ carry z (i+1)=1)
)
)))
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
        (
  ((alternatingPhase 4 r) = 4 ∨ (alternatingPhase 4 r) = 5) ∧
  (columnSum a A) (12+r) = (alternatingPhase 4 r) + 9 * carry (columnSum a A) (A-(12+r)) ∧
  carry (columnSum a A) ((12+r)+1) = carry (columnSum a A) (A-(12+r)) ∧
  (columnSum e E) (12+r) = 9 ∧ carry (columnSum e E) ((12+r)+1) = 0 ∧
  carry (columnSum e E) (E-(12+r)) = 1 ∧ carry (columnSum e E) (E-((12+r)+1)) = 1 ∧
  carry u ((12+r)+1) = 1 ∧ carry u (L-((12+r)+1)) = 0 ∧
  carry (nextColumns u L) ((12+r)+1) = 0 ∧
  carry (nextColumns u L) (L-((12+r)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) ((12+r)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((12+r)+1)) = 1
        ) ∧
        u x=4 ∧
        (∀ j, 13≤j → j<x → u j=9) ∧
        (∀ j, 13≤j → j≤x → (
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u j = 4 ∨ u j = 9) ∧
  carry u (L-(j+1)) = 0 ∧ T j = 9 ∧ carry T (L-(j+1)) = 1 ∧
  R j = 9 ∧ carry R (L-(j+1)) = 1 ∧ Q j = 9 ∧
  carry T (j+1) = 0 ∧ carry R (j+1) = 0 ∧
  ((u j = 4 ∧ carry u (j+1) = 0) ∨
   (u j = 9 ∧ carry u (j+1) = 1))
        )) ∧
        E=A+1 ∧ L=E+1 ∧
        x+1<A ∧ x+1<E ∧ x+1<L ∧
        (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  Q ((x+1)-1)=9 ∧ carry Q (x+1)=1 ∧
  carry Q (L-((x+1)-1))=0 ∧ carry Q (L-(x+1))=0 ∧
  carry s (x+1)=0 ∧ carry s (L+1-(x+1))=1 ∧
  carry z (x+1)=1 ∧ carry z (L+1-(x+1))=0) ∧
        (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  let w := nextColumns z (L+1)
  (Q (x+1)=0 ∨ Q (x+1)=1 ∨ Q (x+1)=2 ∨ Q (x+1)=4 ∨ Q (x+1)=9) ∧
  (Q (x+1)=2 → carry s (L+1-((x+1)+1))=0 ∧ carry z (L+1-((x+1)+1))=0) ∧
  (Q (x+1)=4 → carry s (L+1-((x+1)+1))=1 ∧ carry z (L+1-((x+1)+1))=0) ∧
  (Q (x+1)=9 → carry Q (L-((x+1)+1))=0 ∧ carry s (L+1-((x+1)+1))=1 ∧
    carry z (L+1-((x+1)+1))=0 ∧ s (x+1)=9 ∧ z (x+1)=9 ∧ w (x+1)=9 ∧
    carry Q ((x+1)+1)=1 ∧ carry s ((x+1)+1)=0 ∧ carry z ((x+1)+1)=1)) ∧
        (
        ((((alternatingPhase 4 r) = 4 ∨ (alternatingPhase 4 r) = 5) ∧
  (columnSum a A) (12+r) = (alternatingPhase 4 r) + 9 * carry (columnSum a A) (A-(12+r)) ∧
  carry (columnSum a A) ((12+r)+1) = carry (columnSum a A) (A-(12+r)) ∧
  (columnSum e E) (12+r) = 9 ∧ carry (columnSum e E) ((12+r)+1) = 0 ∧
  carry (columnSum e E) (E-(12+r)) = 1 ∧ carry (columnSum e E) (E-((12+r)+1)) = 1 ∧
  carry u ((12+r)+1) = 1 ∧ carry u (L-((12+r)+1)) = 0 ∧
  carry (nextColumns u L) ((12+r)+1) = 0 ∧
  carry (nextColumns u L) (L-((12+r)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) ((12+r)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((12+r)+1)) = 1) ∧
          (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u x = 4 ∨ u x = 9) ∧
  carry u (L-(x+1)) = 0 ∧ T x = 9 ∧ carry T (L-(x+1)) = 1 ∧
  R x = 9 ∧ carry R (L-(x+1)) = 1 ∧ Q x = 9 ∧
  carry T (x+1) = 0 ∧ carry R (x+1) = 0 ∧
  ((u x = 4 ∧ carry u (x+1) = 0) ∨
   (u x = 9 ∧ carry u (x+1) = 1))) ∧
          ((columnSum e E) ((12+r)+1) = 14 ∧ carry (columnSum e E) (((12+r)+1)+1) = 1 ∧
  carry (columnSum e E) (E-((12+r)+1)) = 1 ∧ carry (columnSum e E) (E-(((12+r)+1)+1)) ≤ 1 ∧
  carry (columnSum a A) ((12+r)+1) ≤ 1 ∧ carry (columnSum a A) (A-((12+r)+1)) ≤ 1 ∧
  carry (columnSum a A) (((12+r)+1)+1) ≤ 1 ∧ carry (columnSum a A) (A-(((12+r)+1)+1)) ≤ 1 ∧
  (((alternatingPhase 4 r) = 4 ∧ (columnSum a A) (12+r) = 4 ∧ (columnSum a A) ((12+r)+1) = 9 ∧
      carry (columnSum a A) ((12+r)+1) = 0 ∧ carry (columnSum a A) (A-(12+r)) = 0 ∧
      carry (columnSum a A) (A-((12+r)+1)) = 1 ∧ carry (columnSum a A) (((12+r)+1)+1) = 0 ∧
      carry (columnSum a A) (A-(((12+r)+1)+1)) = 1 ∧ ((12+r)+1)+1 < A) ∨
   ((alternatingPhase 4 r) = 5 ∧ (columnSum a A) (12+r) = 5 ∧ (columnSum a A) ((12+r)+1) = 9 ∧
      carry (columnSum a A) ((12+r)+1) = 0 ∧ carry (columnSum a A) (A-(12+r)) = 0 ∧
      carry (columnSum a A) (A-((12+r)+1)) = 0 ∧ carry (columnSum a A) (((12+r)+1)+1) = 0 ∧
      carry (columnSum a A) (A-(((12+r)+1)+1)) = 0 ∧ ((12+r)+1)+1 < A) ∨
   ((alternatingPhase 4 r) = 5 ∧ (columnSum a A) ((12+r)+1) = 18 ∧ carry (columnSum a A) (A-((12+r)+1)) = 1 ∧
      carry (columnSum a A) (((12+r)+1)+1) = 1 ∧ (columnSum a A) (12+r) = 5 + 9 * carry (columnSum a A) ((12+r)+1))))) ∧
        (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-((x+1)+1))
  let theta := carry T (L-((x+1)+1))
  let phi := carry R (L-((x+1)+1))
  (u (x+1)=4 ∨ u (x+1)=7 ∨ u (x+1)=8) ∧ carry u ((x+1)+1)=0 ∧
  ((u (x+1)=4 ∧ T (x+1)=9 ∧ R (x+1)=9 ∧ Q (x+1)=9 ∧ eta=1 ∧ theta=1 ∧ phi=1 ∧ carry T ((x+1)+1)=0 ∧ carry R ((x+1)+1)=0) ∨
   (u (x+1)=7 ∧ T (x+1)=14 ∧ R (x+1)=9 ∧ Q (x+1)=9 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=0) ∨
   (u (x+1)=7 ∧ T (x+1)=15 ∧ R (x+1)=10 ∧ Q (x+1)=0 ∧ eta=1 ∧ theta=0 ∧ phi=0 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=7 ∧ T (x+1)=15 ∧ R (x+1)=10 ∧ Q (x+1)=1 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=7 ∧ T (x+1)=15 ∧ R (x+1)=11 ∧ Q (x+1)=2 ∧ eta=1 ∧ theta=1 ∧ phi=0 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=8 ∧ T (x+1)=16 ∧ R (x+1)=12 ∧ Q (x+1)=4 ∧ eta=0 ∧ theta=0 ∧ phi=0 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=8 ∧ T (x+1)=17 ∧ R (x+1)=14 ∧ Q (x+1)=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1))) ∧
        ((u (x+1)=4 → (columnSum e E) (x+1)=9 ∧ carry (columnSum e E) (E-(x+1))=0 ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) ((x+1)+1)=1) ∧
  (u (x+1)=7 → ((columnSum e E) (x+1)=2 ∧ carry (columnSum e E) (E-(x+1))=0 ∧ carry (columnSum e E) ((x+1)+1)=0) ∨
    ((columnSum e E) (x+1)=11 ∧ carry (columnSum e E) (E-(x+1))=1 ∧ carry (columnSum e E) ((x+1)+1)=1)) ∧
  (u (x+1)=8 → ((columnSum e E) (x+1)=3 ∧ carry (columnSum e E) (E-(x+1))=0 ∧ carry (columnSum e E) ((x+1)+1)=0) ∨
    ((columnSum e E) (x+1)=12 ∧ carry (columnSum e E) (E-(x+1))=1 ∧ carry (columnSum e E) ((x+1)+1)=1))) ∧
        (let j := (12+r)+1
  let z := j+1
  ((alternatingPhase 4 r)=4 →
    (u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=9 ∧ carry (columnSum a A) (z+1)=0 ∧ carry (columnSum a A) (A-(z+1))=1) ∨
    (u z=7 ∧ (columnSum e E) z=2 ∧ (columnSum a A) z=12 ∧ carry (columnSum a A) (z+1)=1) ∨
    (u z=8 ∧ (columnSum e E) z=3 ∧ (columnSum a A) z=13 ∧ carry (columnSum a A) (z+1)=1)) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) j=9 →
    (u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=0 ∧ carry (columnSum a A) (z+1)=0) ∨
    (u z=7 ∧ (columnSum e E) z=11 ∧ (columnSum a A) z=2 ∧ carry (columnSum a A) (z+1)=0) ∨
    (u z=8 ∧ (columnSum e E) z=12 ∧ (columnSum a A) z=3 ∧ carry (columnSum a A) (z+1)=0)) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) j=18 →
    (carry (columnSum a A) (A-z)=0 ∧
      ((u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=0 ∧ carry (columnSum a A) (z+1)=0) ∨
       (u z=7 ∧ (columnSum e E) z=11 ∧ (columnSum a A) z=2 ∧ carry (columnSum a A) (z+1)=0) ∨
       (u z=8 ∧ (columnSum e E) z=12 ∧ (columnSum a A) z=3 ∧ carry (columnSum a A) (z+1)=0))) ∨
    (carry (columnSum a A) (A-z)=1 ∧
      ((u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=9 ∧ carry (columnSum a A) (z+1)=1 ∧ carry (columnSum a A) (A-(z+1))=1) ∨
       (u z=7 ∧ (columnSum e E) z=11 ∧ (columnSum a A) z=11 ∧ carry (columnSum a A) (z+1)=1) ∨
       (u z=8 ∧ (columnSum e E) z=12 ∧ (columnSum a A) z=12 ∧ carry (columnSum a A) (z+1)=1)))))
        ) ∧
        (∀ nextPhase, ¬ ((nextPhase = 4 ∨ nextPhase = 5) ∧
  (columnSum a A) (x+1) = nextPhase + 9 * carry (columnSum a A) (A-(x+1)) ∧
  carry (columnSum a A) ((x+1)+1) = carry (columnSum a A) (A-(x+1)) ∧
  (columnSum e E) (x+1) = 9 ∧ carry (columnSum e E) ((x+1)+1) = 0 ∧
  carry (columnSum e E) (E-(x+1)) = 1 ∧ carry (columnSum e E) (E-((x+1)+1)) = 1 ∧
  carry u ((x+1)+1) = 1 ∧ carry u (L-((x+1)+1)) = 0 ∧
  carry (nextColumns u L) ((x+1)+1) = 0 ∧
  carry (nextColumns u L) (L-((x+1)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) ((x+1)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((x+1)+1)) = 1)) ∧
        (Q (x+1)=9 → x+2<A ∧ x+2<E ∧ x+2<L ∧
          (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  Q ((x+2)-1)=9 ∧ carry Q (x+2)=1 ∧
  carry Q (L-((x+2)-1))=0 ∧ carry Q (L-(x+2))=0 ∧
  carry s (x+2)=0 ∧ carry s (L+1-(x+2))=1 ∧
  carry z (x+2)=1 ∧ carry z (L+1-(x+2))=0) ∧
          (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  let w := nextColumns z (L+1)
  (Q (x+2)=0 ∨ Q (x+2)=1 ∨ Q (x+2)=2 ∨ Q (x+2)=4 ∨ Q (x+2)=9) ∧
  (Q (x+2)=2 → carry s (L+1-((x+2)+1))=0 ∧ carry z (L+1-((x+2)+1))=0) ∧
  (Q (x+2)=4 → carry s (L+1-((x+2)+1))=1 ∧ carry z (L+1-((x+2)+1))=0) ∧
  (Q (x+2)=9 → carry Q (L-((x+2)+1))=0 ∧ carry s (L+1-((x+2)+1))=1 ∧
    carry z (L+1-((x+2)+1))=0 ∧ s (x+2)=9 ∧ z (x+2)=9 ∧ w (x+2)=9 ∧
    carry Q ((x+2)+1)=1 ∧ carry s ((x+2)+1)=0 ∧ carry z ((x+2)+1)=1)) ∧
          ((u (x+1)=4 → (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u ((x+1)+1)=9 ∨ u ((x+1)+1)=14 ∨ u ((x+1)+1)=17 ∨ u ((x+1)+1)=18) ∧
    ((u ((x+1)+1)=9 ∧ T ((x+1)+1)=9 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=0) ∨
     (u ((x+1)+1)=14 ∧ T ((x+1)+1)=9 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=0) ∨
     (u ((x+1)+1)=17 ∧ T ((x+1)+1)=14 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=0) ∨
     (u ((x+1)+1)=17 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=0 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=17 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=1 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=17 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=11 ∧ Q ((x+1)+1)=2 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=18 ∧ T ((x+1)+1)=16 ∧ R ((x+1)+1)=12 ∧ Q ((x+1)+1)=4 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=18 ∧ T ((x+1)+1)=17 ∧ R ((x+1)+1)=14 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1))) ∧
    (((u ((x+1)+1)=9 ∧ (columnSum e E) ((x+1)+1)=9 ∧ carry (columnSum e E) (((x+1)+1)+1)=1 ∧ carry (columnSum e E) (E-(((x+1)+1)+1))=0) ∨
   (u ((x+1)+1)=14 ∧ (columnSum e E) ((x+1)+1)=4 ∧ carry (columnSum e E) (((x+1)+1)+1)=0) ∨
   (u ((x+1)+1)=17 ∧ (columnSum e E) ((x+1)+1)=7 ∧ carry (columnSum e E) (((x+1)+1)+1)=0) ∨
   (u ((x+1)+1)=18 ∧ (columnSum e E) ((x+1)+1)=8 ∧ carry (columnSum e E) (((x+1)+1)+1)=0)) ∧
  carry (columnSum e E) (E-((x+1)+1))=0 ∧
  ((alternatingPhase 4 r)=4 → (columnSum a A) ((x+1)+1)=u ((x+1)+1) ∧ carry (columnSum a A) (A-((x+1)+1))=1 ∧ carry (columnSum a A) (((x+1)+1)+1)=u ((x+1)+1)/10 ∧
    (u ((x+1)+1)=9 → carry (columnSum a A) (A-(((x+1)+1)+1))=1)) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) ((x+1)+1)=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1)) ∧
    ((columnSum e E) ((x+1)+1)=9 → carry (columnSum a A) (A-((x+1)+1))=0 → carry (columnSum a A) (A-(((x+1)+1)+1))=0)))) ∧
  (u (x+1)=7 → (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u ((x+1)+1)=7 ∨ u ((x+1)+1)=8) ∧
    ((u ((x+1)+1)=7 ∧ T ((x+1)+1)=14 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=0) ∨
     (u ((x+1)+1)=7 ∧ T ((x+1)+1)=14 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=0 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=7 ∧ T ((x+1)+1)=14 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=1 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=7 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=11 ∧ Q ((x+1)+1)=2 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=7 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=12 ∧ Q ((x+1)+1)=4 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=8 ∧ T ((x+1)+1)=16 ∧ R ((x+1)+1)=14 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1))) ∧
    ((columnSum e E) ((x+1)+1)+2=u ((x+1)+1) ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) (((x+1)+1)+1)=0 ∧
  ((alternatingPhase 4 r)=4 → (columnSum a A) ((x+1)+1)+3=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1))) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) ((x+1)+1)+2=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1))))) ∧
  (u (x+1)=8 → (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u ((x+1)+1)=9 ∨ u ((x+1)+1)=12 ∨ u ((x+1)+1)=13) ∧
    ((u ((x+1)+1)=9 ∧ T ((x+1)+1)=9 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=0 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=12 ∧ T ((x+1)+1)=4 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=0 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=12 ∧ T ((x+1)+1)=4 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=1 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=12 ∧ T ((x+1)+1)=4 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=2 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=12 ∧ T ((x+1)+1)=5 ∧ R ((x+1)+1)=11 ∧ Q ((x+1)+1)=4 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=13 ∧ T ((x+1)+1)=6 ∧ R ((x+1)+1)=14 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1))) ∧
    (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  ((u ((x+1)+1)=9 ∧ (columnSum e E) ((x+1)+1)=6 ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) (((x+1)+1)+1)=0) ∨
   (u ((x+1)+1)=12 ∧ (columnSum e E) ((x+1)+1)=9 ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) (E-(((x+1)+1)+1))=0 ∧ carry (columnSum e E) (((x+1)+1)+1)=0) ∨
   (u ((x+1)+1)=13 ∧ (columnSum e E) ((x+1)+1)=9 ∧ carry (columnSum e E) (E-((x+1)+1))=1 ∧ carry (columnSum e E) (E-(((x+1)+1)+1))=1 ∧ carry (columnSum e E) (((x+1)+1)+1)=0)) ∧
  ((alternatingPhase 4 r)=4 → (columnSum a A) ((x+1)+1)+4=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1))) ∧
  ((alternatingPhase 4 r)=5 → u ((x+1)+1)=9 ∧ T ((x+1)+1)=9 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=0 ∧
    carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧
    carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1 ∧
    (columnSum e E) ((x+1)+1)=6 ∧ (columnSum a A) ((x+1)+1)+3=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1))))))) ∧
        (Q (x+1)=9 → x+2<A/2 ∧ 34≤L) ∧
        (Q (x+1)=9 → ∀ nextPhase, ¬ (let a := columnSum a A
          let e := columnSum e E
          let i := x+2
          let k := nextPhase
  (k = 4 ∨ k = 5) ∧
  a i = k + 9 * carry a (A-i) ∧
  carry a (i+1) = carry a (A-i) ∧
  e i = 9 ∧ carry e (i+1) = 0 ∧
  carry e (E-i) = 1 ∧ carry e (E-(i+1)) = 1 ∧
  carry u (i+1) = 1 ∧ carry u (L-(i+1)) = 0 ∧
  carry (nextColumns u L) (i+1) = 0 ∧
  carry (nextColumns u L) (L-(i+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1)) = 1)) ∧
        (Q (x+1)=9 → u (x+2)=13 →
          u (x+1)=8 ∧ alternatingPhase 4 r=4 ∧
          A=F+1 ∧
          carry (columnSum f F) F=1 ∧
          carry (columnSum a A) A=1 ∧
          carry (columnSum e E) E=1 ∧
          (∀ j, j<A → nextColumns (columnSum f F) F j=columnSum a A j) ∧
          (∀ j, j<E → nextColumns (columnSum a A) A j=columnSum e E j) ∧
          (∀ j, j<L → nextColumns (columnSum e E) E j=u j) ∧
          (
let a := (columnSum a A);
let e := (columnSum e E);
let u := u;
let A := A;
let E := E;
let L := L;
let i := (x+2);
let k := 5;
  let Q := nextColumns (nextColumns (nextColumns u L) L) L;
  (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := i;
let k := k;
  (
let a := a;
let e := e;
let A := A;
let E := E;
let i := i;
let k := k;
  (k=4 ∨ k=5) ∧
  a i=k+9*carry a (A-i) ∧ carry a (i+1)=carry a (A-i) ∧
  e i=9 ∧ carry e (i+1)=0 ∧
  carry e (E-i)=1 ∧ carry e (E-(i+1))=1
) ∧
  carry u (i+1)=1 ∧ carry u (L-(i+1))=0 ∧
  carry (nextColumns u L) (i+1)=0 ∧
  carry (nextColumns u L) (L-(i+1))=1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1)=1 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1))=0
) ∧ (
let q := Q;
let L := L;
let i := i;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ Q i=9

) ∧
          ∃ n, n<A/2-(x+2) ∧
            (
let a := (columnSum a A);
let e := (columnSum e E);
let u := u;
let A := A;
let E := E;
let L := L;
let i := ((x+2)+n);
let k := (P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 n);
  let Q := nextColumns (nextColumns (nextColumns u L) L) L;
  (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := i;
let k := k;
  (
let a := a;
let e := e;
let A := A;
let E := E;
let i := i;
let k := k;
  (k=4 ∨ k=5) ∧
  a i=k+9*carry a (A-i) ∧ carry a (i+1)=carry a (A-i) ∧
  e i=9 ∧ carry e (i+1)=0 ∧
  carry e (E-i)=1 ∧ carry e (E-(i+1))=1
) ∧
  carry u (i+1)=1 ∧ carry u (L-(i+1))=0 ∧
  carry (nextColumns u L) (i+1)=0 ∧
  carry (nextColumns u L) (L-(i+1))=1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1)=1 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1))=0
) ∧ (
let q := Q;
let L := L;
let i := i;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ Q i=9

) ∧
            (u (((x+2)+n)+1)=4 ∨ u (((x+2)+n)+1)=5) ∧
            (∀ j, j<n → u (((x+2)+j)+1)=9) ∧
            (∀ j, j≤n → (
let a := (columnSum a A);
let e := (columnSum e E);
let u := u;
let A := A;
let E := E;
let L := L;
let i := ((x+2)+j);
let k := (P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 j);
  let Q := nextColumns (nextColumns (nextColumns u L) L) L;
  (
let u := u;
let L := L;
let j := (i+1);
  let T := nextColumns u L;
  let R := nextColumns T L;
  let Q := nextColumns R L;
  carry u (L-(j+1))≤1 ∧ carry T (L-(j+1))≤1 ∧
  carry R (L-(j+1))≤1 ∧
  (u j=4 ∨ u j=5 ∨ u j=9) ∧
  ((u j=4 ∧ T j=9 ∧ R j=9 ∧ Q j=9 ∧ carry u (L-(j+1))=0 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=0 ∧ carry u (j+1)=0 ∧ carry T (j+1)=0 ∧ carry R (j+1)=1) ∨
   (u j=4 ∧ T j=10 ∧ R j=0 ∧ Q j=1 ∧ carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=0 ∧ carry R (L-(j+1))=0 ∧ carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
   (u j=4 ∧ T j=10 ∧ R j=0 ∧ Q j=2 ∧ carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=0 ∧ carry R (L-(j+1))=1 ∧ carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
   (u j=4 ∧ T j=10 ∧ R j=1 ∧ Q j=4 ∧ carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=1 ∧ carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
   (u j=5 ∧ T j=12 ∧ R j=4 ∧ Q j=9 ∧ carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=0 ∧ carry R (L-(j+1))=0 ∧ carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
   (u j=9 ∧ T j=9 ∧ R j=9 ∧ Q j=9 ∧ carry u (L-(j+1))=0 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=0 ∧ carry u (j+1)=1 ∧ carry T (j+1)=0 ∧ carry R (j+1)=1))
) ∧
  (
let q := Q;
let L := L;
let i := (i+1);
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ (
let q := Q;
let L := L;
let i := (i+1);
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  let w := nextColumns z (L+1);
  (q i=0 ∨ q i=1 ∨ q i=2 ∨ q i=4 ∨ q i=9) ∧
  (q i=2 → carry s (L+1-(i+1))=0 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=4 → carry s (L+1-(i+1))=1 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=9 → carry q (L-(i+1))=0 ∧ carry s (L+1-(i+1))=1 ∧
    carry z (L+1-(i+1))=0 ∧ s i=9 ∧ z i=9 ∧ w i=9 ∧
    carry q (i+1)=1 ∧ carry s (i+1)=0 ∧ carry z (i+1)=1)
) ∧
  9≤e (i+1) ∧ e (i+1)≤k+10 ∧
  (u (i+1)=4 → (
let a := a;
let e := e;
let A := A;
let E := E;
let i := i;
let k := k;
  e (i+1) = 14 ∧ carry e ((i+1)+1) = 1 ∧
  carry e (E-(i+1)) = 1 ∧ carry e (E-((i+1)+1)) ≤ 1 ∧
  carry a (i+1) ≤ 1 ∧ carry a (A-(i+1)) ≤ 1 ∧
  carry a ((i+1)+1) ≤ 1 ∧ carry a (A-((i+1)+1)) ≤ 1 ∧
  ((k = 4 ∧ a i = 4 ∧ a (i+1) = 9 ∧
      carry a (i+1) = 0 ∧ carry a (A-i) = 0 ∧
      carry a (A-(i+1)) = 1 ∧ carry a ((i+1)+1) = 0 ∧
      carry a (A-((i+1)+1)) = 1 ∧ (i+1)+1 < A) ∨
   (k = 5 ∧ a i = 5 ∧ a (i+1) = 9 ∧
      carry a (i+1) = 0 ∧ carry a (A-i) = 0 ∧
      carry a (A-(i+1)) = 0 ∧ carry a ((i+1)+1) = 0 ∧
      carry a (A-((i+1)+1)) = 0 ∧ (i+1)+1 < A) ∨
   (k = 5 ∧ a (i+1) = 18 ∧ carry a (A-(i+1)) = 1 ∧
      carry a ((i+1)+1) = 1 ∧ a i = 5 + 9 * carry a (i+1)))
)) ∧
  (u (i+1)=5 → (
let a := a;
let e := e;
let A := A;
let E := E;
let i := i;
let k := k;
  k=5 ∧ a i=5 ∧ carry a (i+1)=0 ∧ carry a (A-i)=0 ∧
  a (i+1)=9 ∧ carry a (A-(i+1))=1 ∧
  carry a ((i+1)+1)=0 ∧ carry a (A-((i+1)+1))=1 ∧
  e (i+1)=15 ∧ carry e ((i+1)+1)=1 ∧ carry e (E-(i+1))=1
)) ∧
  (u (i+1)=9 → (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := (i+1);
let k := (9-k);
  let Q := nextColumns (nextColumns (nextColumns u L) L) L;
  (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := i;
let k := k;
  (
let a := a;
let e := e;
let A := A;
let E := E;
let i := i;
let k := k;
  (k=4 ∨ k=5) ∧
  a i=k+9*carry a (A-i) ∧ carry a (i+1)=carry a (A-i) ∧
  e i=9 ∧ carry e (i+1)=0 ∧
  carry e (E-i)=1 ∧ carry e (E-(i+1))=1
) ∧
  carry u (i+1)=1 ∧ carry u (L-(i+1))=0 ∧
  carry (nextColumns u L) (i+1)=0 ∧
  carry (nextColumns u L) (L-(i+1))=1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1)=1 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1))=0
) ∧ (
let q := Q;
let L := L;
let i := i;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ Q i=9

))
)) ∧
            ((((x+2)+n)+1<A/2) ∨
              (((x+2)+n)+1=A/2 ∧
                (
let f := (columnSum f F);
let a := (columnSum a A);
let e := (columnSum e E);
let u := u;
let F := F;
let A := A;
let E := E;
let L := L;
let i := ((x+2)+n);
let k := (P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 n);
  let T := nextColumns u L;
  let R := nextColumns T L;
  let Q := nextColumns R L;
  F=2*(i+1) ∧ A=2*(i+1)+1 ∧ E=2*(i+1)+2 ∧ L=2*(i+1)+3 ∧
  k=5 ∧ a i=14 ∧ a (i+1)=18 ∧ e (i+1)=14 ∧ e ((i+1)+1)=14 ∧
  u (i+1)=4 ∧ T (i+1)=10 ∧ R (i+1)=0 ∧ Q (i+1)=1 ∧
  u ((i+1)+1)=10 ∧ T ((i+1)+1)=0 ∧ R ((i+1)+1)=2 ∧ Q ((i+1)+1)=4 ∧
  carry u ((i+1)+1)=0 ∧ carry u (L-((i+1)+1))=1 ∧
  carry T ((i+1)+1)=1 ∧ carry T (L-((i+1)+1))=0 ∧
  carry R ((i+1)+1)=0 ∧ carry R (L-((i+1)+1))=0 ∧
  ((f i=9 ∧ f (i+1)=9 ∧ f (i-1)=5 ∧ carry f i=0 ∧ carry f (i+1)=0) ∨
   (f i=18 ∧ f (i+1)=18 ∧ f (i-1)=5 ∧ carry f i=0 ∧ carry f (i+1)=1) ∨
   (f i=18 ∧ f (i+1)=18 ∧ f (i-1)=14 ∧ carry f i=1 ∧ carry f (i+1)=1))
))) ∧
            (u (((x+2)+n)+1)=5 →
              (
let a := (columnSum a A);
let e := (columnSum e E);
let u := u;
let A := A;
let E := E;
let L := L;
let i := ((x+2)+n);
  let T := nextColumns u L;
  let R := nextColumns T L;
  let Q := nextColumns R L;
  let j := (i+1)+1;
  let eta := carry u (L-(j+1));
  let theta := carry T (L-(j+1));
  let phi := carry R (L-(j+1));
  a j=14 ∧ e j=4 ∧ u j=10 ∧
  carry a j=0 ∧ carry a (A-j)=1 ∧ carry a (j+1)=1 ∧ carry e (j+1)=0 ∧ carry e (E-j)=0 ∧
  (
let q := Q;
let L := L;
let i := j;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ (
let q := Q;
let L := L;
let i := j;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  let w := nextColumns z (L+1);
  (q i=0 ∨ q i=1 ∨ q i=2 ∨ q i=4 ∨ q i=9) ∧
  (q i=2 → carry s (L+1-(i+1))=0 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=4 → carry s (L+1-(i+1))=1 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=9 → carry q (L-(i+1))=0 ∧ carry s (L+1-(i+1))=1 ∧
    carry z (L+1-(i+1))=0 ∧ s i=9 ∧ z i=9 ∧ w i=9 ∧
    carry q (i+1)=1 ∧ carry s (i+1)=0 ∧ carry z (i+1)=1)
) ∧
  (Q j=2 ∨ Q j=4 ∨ Q j=9) ∧
  carry u (j+1)=1 ∧ carry T (j+1)=0 ∧ carry R (j+1)=0 ∧
  ((eta=0 ∧ T j=0 ∧ phi=0 ∧ R j=1+theta ∧
      Q j=2+2*theta ∧ (Q j=2 ∨ Q j=4)) ∨
   (eta=1 ∧ theta=1 ∧ phi=1 ∧ T j=1 ∧ R j=4 ∧ Q j=9))
)) ∧
            (u (((x+2)+n)+1)=5 →
              Q ((((x+2)+n)+1)+1)=9 →
              (
let a := (columnSum a A);
let e := (columnSum e E);
let u := u;
let A := A;
let E := E;
let L := L;
let i := ((x+2)+n);
  let T := nextColumns u L;
  let R := nextColumns T L;
  let Q := nextColumns R L;
  let m := ((i+1)+1)+1;
  m<A/2 ∧ u m=14 ∧ T m=9 ∧ R m=9 ∧ Q m=9 ∧
  (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := m;
let k := 4;
  (k = 4 ∨ k = 5) ∧
  a i = k + 9 * carry a (A-i) ∧
  carry a (i+1) = carry a (A-i) ∧
  e i = 9 ∧ carry e (i+1) = 0 ∧
  carry e (E-i) = 1 ∧ carry e (E-(i+1)) = 1 ∧
  carry u (i+1) = 1 ∧ carry u (L-(i+1)) = 0 ∧
  carry (nextColumns u L) (i+1) = 0 ∧
  carry (nextColumns u L) (L-(i+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1)) = 1
) ∧
  (
let q := Q;
let L := L;
let i := m;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ (
let q := Q;
let L := L;
let i := m;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  let w := nextColumns z (L+1);
  (q i=0 ∨ q i=1 ∨ q i=2 ∨ q i=4 ∨ q i=9) ∧
  (q i=2 → carry s (L+1-(i+1))=0 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=4 → carry s (L+1-(i+1))=1 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=9 → carry q (L-(i+1))=0 ∧ carry s (L+1-(i+1))=1 ∧
    carry z (L+1-(i+1))=0 ∧ s i=9 ∧ z i=9 ∧ w i=9 ∧
    carry q (i+1)=1 ∧ carry s (i+1)=0 ∧ carry z (i+1)=1)
)
)) ∧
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
        (
  ((alternatingPhase 4 r) = 4 ∨ (alternatingPhase 4 r) = 5) ∧
  (columnSum a A) (12+r) = (alternatingPhase 4 r) + 9 * carry (columnSum a A) (A-(12+r)) ∧
  carry (columnSum a A) ((12+r)+1) = carry (columnSum a A) (A-(12+r)) ∧
  (columnSum e E) (12+r) = 9 ∧ carry (columnSum e E) ((12+r)+1) = 0 ∧
  carry (columnSum e E) (E-(12+r)) = 1 ∧ carry (columnSum e E) (E-((12+r)+1)) = 1 ∧
  carry u ((12+r)+1) = 1 ∧ carry u (L-((12+r)+1)) = 0 ∧
  carry (nextColumns u L) ((12+r)+1) = 0 ∧
  carry (nextColumns u L) (L-((12+r)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) ((12+r)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((12+r)+1)) = 1
        ) ∧
        u x=4 ∧
        (∀ j, 13≤j → j<x → u j=9) ∧
        (∀ j, 13≤j → j≤x → (
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u j = 4 ∨ u j = 9) ∧
  carry u (L-(j+1)) = 0 ∧ T j = 9 ∧ carry T (L-(j+1)) = 1 ∧
  R j = 9 ∧ carry R (L-(j+1)) = 1 ∧ Q j = 9 ∧
  carry T (j+1) = 0 ∧ carry R (j+1) = 0 ∧
  ((u j = 4 ∧ carry u (j+1) = 0) ∨
   (u j = 9 ∧ carry u (j+1) = 1))
        )) ∧
        E=A+1 ∧ L=E+1 ∧
        x+1<A ∧ x+1<E ∧ x+1<L ∧
        (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  Q ((x+1)-1)=9 ∧ carry Q (x+1)=1 ∧
  carry Q (L-((x+1)-1))=0 ∧ carry Q (L-(x+1))=0 ∧
  carry s (x+1)=0 ∧ carry s (L+1-(x+1))=1 ∧
  carry z (x+1)=1 ∧ carry z (L+1-(x+1))=0) ∧
        (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  let w := nextColumns z (L+1)
  (Q (x+1)=0 ∨ Q (x+1)=1 ∨ Q (x+1)=2 ∨ Q (x+1)=4 ∨ Q (x+1)=9) ∧
  (Q (x+1)=2 → carry s (L+1-((x+1)+1))=0 ∧ carry z (L+1-((x+1)+1))=0) ∧
  (Q (x+1)=4 → carry s (L+1-((x+1)+1))=1 ∧ carry z (L+1-((x+1)+1))=0) ∧
  (Q (x+1)=9 → carry Q (L-((x+1)+1))=0 ∧ carry s (L+1-((x+1)+1))=1 ∧
    carry z (L+1-((x+1)+1))=0 ∧ s (x+1)=9 ∧ z (x+1)=9 ∧ w (x+1)=9 ∧
    carry Q ((x+1)+1)=1 ∧ carry s ((x+1)+1)=0 ∧ carry z ((x+1)+1)=1)) ∧
        (
        ((((alternatingPhase 4 r) = 4 ∨ (alternatingPhase 4 r) = 5) ∧
  (columnSum a A) (12+r) = (alternatingPhase 4 r) + 9 * carry (columnSum a A) (A-(12+r)) ∧
  carry (columnSum a A) ((12+r)+1) = carry (columnSum a A) (A-(12+r)) ∧
  (columnSum e E) (12+r) = 9 ∧ carry (columnSum e E) ((12+r)+1) = 0 ∧
  carry (columnSum e E) (E-(12+r)) = 1 ∧ carry (columnSum e E) (E-((12+r)+1)) = 1 ∧
  carry u ((12+r)+1) = 1 ∧ carry u (L-((12+r)+1)) = 0 ∧
  carry (nextColumns u L) ((12+r)+1) = 0 ∧
  carry (nextColumns u L) (L-((12+r)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) ((12+r)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((12+r)+1)) = 1) ∧
          (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u x = 4 ∨ u x = 9) ∧
  carry u (L-(x+1)) = 0 ∧ T x = 9 ∧ carry T (L-(x+1)) = 1 ∧
  R x = 9 ∧ carry R (L-(x+1)) = 1 ∧ Q x = 9 ∧
  carry T (x+1) = 0 ∧ carry R (x+1) = 0 ∧
  ((u x = 4 ∧ carry u (x+1) = 0) ∨
   (u x = 9 ∧ carry u (x+1) = 1))) ∧
          ((columnSum e E) ((12+r)+1) = 14 ∧ carry (columnSum e E) (((12+r)+1)+1) = 1 ∧
  carry (columnSum e E) (E-((12+r)+1)) = 1 ∧ carry (columnSum e E) (E-(((12+r)+1)+1)) ≤ 1 ∧
  carry (columnSum a A) ((12+r)+1) ≤ 1 ∧ carry (columnSum a A) (A-((12+r)+1)) ≤ 1 ∧
  carry (columnSum a A) (((12+r)+1)+1) ≤ 1 ∧ carry (columnSum a A) (A-(((12+r)+1)+1)) ≤ 1 ∧
  (((alternatingPhase 4 r) = 4 ∧ (columnSum a A) (12+r) = 4 ∧ (columnSum a A) ((12+r)+1) = 9 ∧
      carry (columnSum a A) ((12+r)+1) = 0 ∧ carry (columnSum a A) (A-(12+r)) = 0 ∧
      carry (columnSum a A) (A-((12+r)+1)) = 1 ∧ carry (columnSum a A) (((12+r)+1)+1) = 0 ∧
      carry (columnSum a A) (A-(((12+r)+1)+1)) = 1 ∧ ((12+r)+1)+1 < A) ∨
   ((alternatingPhase 4 r) = 5 ∧ (columnSum a A) (12+r) = 5 ∧ (columnSum a A) ((12+r)+1) = 9 ∧
      carry (columnSum a A) ((12+r)+1) = 0 ∧ carry (columnSum a A) (A-(12+r)) = 0 ∧
      carry (columnSum a A) (A-((12+r)+1)) = 0 ∧ carry (columnSum a A) (((12+r)+1)+1) = 0 ∧
      carry (columnSum a A) (A-(((12+r)+1)+1)) = 0 ∧ ((12+r)+1)+1 < A) ∨
   ((alternatingPhase 4 r) = 5 ∧ (columnSum a A) ((12+r)+1) = 18 ∧ carry (columnSum a A) (A-((12+r)+1)) = 1 ∧
      carry (columnSum a A) (((12+r)+1)+1) = 1 ∧ (columnSum a A) (12+r) = 5 + 9 * carry (columnSum a A) ((12+r)+1))))) ∧
        (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-((x+1)+1))
  let theta := carry T (L-((x+1)+1))
  let phi := carry R (L-((x+1)+1))
  (u (x+1)=4 ∨ u (x+1)=7 ∨ u (x+1)=8) ∧ carry u ((x+1)+1)=0 ∧
  ((u (x+1)=4 ∧ T (x+1)=9 ∧ R (x+1)=9 ∧ Q (x+1)=9 ∧ eta=1 ∧ theta=1 ∧ phi=1 ∧ carry T ((x+1)+1)=0 ∧ carry R ((x+1)+1)=0) ∨
   (u (x+1)=7 ∧ T (x+1)=14 ∧ R (x+1)=9 ∧ Q (x+1)=9 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=0) ∨
   (u (x+1)=7 ∧ T (x+1)=15 ∧ R (x+1)=10 ∧ Q (x+1)=0 ∧ eta=1 ∧ theta=0 ∧ phi=0 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=7 ∧ T (x+1)=15 ∧ R (x+1)=10 ∧ Q (x+1)=1 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=7 ∧ T (x+1)=15 ∧ R (x+1)=11 ∧ Q (x+1)=2 ∧ eta=1 ∧ theta=1 ∧ phi=0 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=8 ∧ T (x+1)=16 ∧ R (x+1)=12 ∧ Q (x+1)=4 ∧ eta=0 ∧ theta=0 ∧ phi=0 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=8 ∧ T (x+1)=17 ∧ R (x+1)=14 ∧ Q (x+1)=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1))) ∧
        ((u (x+1)=4 → (columnSum e E) (x+1)=9 ∧ carry (columnSum e E) (E-(x+1))=0 ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) ((x+1)+1)=1) ∧
  (u (x+1)=7 → ((columnSum e E) (x+1)=2 ∧ carry (columnSum e E) (E-(x+1))=0 ∧ carry (columnSum e E) ((x+1)+1)=0) ∨
    ((columnSum e E) (x+1)=11 ∧ carry (columnSum e E) (E-(x+1))=1 ∧ carry (columnSum e E) ((x+1)+1)=1)) ∧
  (u (x+1)=8 → ((columnSum e E) (x+1)=3 ∧ carry (columnSum e E) (E-(x+1))=0 ∧ carry (columnSum e E) ((x+1)+1)=0) ∨
    ((columnSum e E) (x+1)=12 ∧ carry (columnSum e E) (E-(x+1))=1 ∧ carry (columnSum e E) ((x+1)+1)=1))) ∧
        (let j := (12+r)+1
  let z := j+1
  ((alternatingPhase 4 r)=4 →
    (u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=9 ∧ carry (columnSum a A) (z+1)=0 ∧ carry (columnSum a A) (A-(z+1))=1) ∨
    (u z=7 ∧ (columnSum e E) z=2 ∧ (columnSum a A) z=12 ∧ carry (columnSum a A) (z+1)=1) ∨
    (u z=8 ∧ (columnSum e E) z=3 ∧ (columnSum a A) z=13 ∧ carry (columnSum a A) (z+1)=1)) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) j=9 →
    (u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=0 ∧ carry (columnSum a A) (z+1)=0) ∨
    (u z=7 ∧ (columnSum e E) z=11 ∧ (columnSum a A) z=2 ∧ carry (columnSum a A) (z+1)=0) ∨
    (u z=8 ∧ (columnSum e E) z=12 ∧ (columnSum a A) z=3 ∧ carry (columnSum a A) (z+1)=0)) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) j=18 →
    (carry (columnSum a A) (A-z)=0 ∧
      ((u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=0 ∧ carry (columnSum a A) (z+1)=0) ∨
       (u z=7 ∧ (columnSum e E) z=11 ∧ (columnSum a A) z=2 ∧ carry (columnSum a A) (z+1)=0) ∨
       (u z=8 ∧ (columnSum e E) z=12 ∧ (columnSum a A) z=3 ∧ carry (columnSum a A) (z+1)=0))) ∨
    (carry (columnSum a A) (A-z)=1 ∧
      ((u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=9 ∧ carry (columnSum a A) (z+1)=1 ∧ carry (columnSum a A) (A-(z+1))=1) ∨
       (u z=7 ∧ (columnSum e E) z=11 ∧ (columnSum a A) z=11 ∧ carry (columnSum a A) (z+1)=1) ∨
       (u z=8 ∧ (columnSum e E) z=12 ∧ (columnSum a A) z=12 ∧ carry (columnSum a A) (z+1)=1)))))
        ) ∧
        (∀ nextPhase, ¬ ((nextPhase = 4 ∨ nextPhase = 5) ∧
  (columnSum a A) (x+1) = nextPhase + 9 * carry (columnSum a A) (A-(x+1)) ∧
  carry (columnSum a A) ((x+1)+1) = carry (columnSum a A) (A-(x+1)) ∧
  (columnSum e E) (x+1) = 9 ∧ carry (columnSum e E) ((x+1)+1) = 0 ∧
  carry (columnSum e E) (E-(x+1)) = 1 ∧ carry (columnSum e E) (E-((x+1)+1)) = 1 ∧
  carry u ((x+1)+1) = 1 ∧ carry u (L-((x+1)+1)) = 0 ∧
  carry (nextColumns u L) ((x+1)+1) = 0 ∧
  carry (nextColumns u L) (L-((x+1)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) ((x+1)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((x+1)+1)) = 1)) ∧
        (Q (x+1)=9 → x+2<A ∧ x+2<E ∧ x+2<L ∧
          (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  Q ((x+2)-1)=9 ∧ carry Q (x+2)=1 ∧
  carry Q (L-((x+2)-1))=0 ∧ carry Q (L-(x+2))=0 ∧
  carry s (x+2)=0 ∧ carry s (L+1-(x+2))=1 ∧
  carry z (x+2)=1 ∧ carry z (L+1-(x+2))=0) ∧
          (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  let w := nextColumns z (L+1)
  (Q (x+2)=0 ∨ Q (x+2)=1 ∨ Q (x+2)=2 ∨ Q (x+2)=4 ∨ Q (x+2)=9) ∧
  (Q (x+2)=2 → carry s (L+1-((x+2)+1))=0 ∧ carry z (L+1-((x+2)+1))=0) ∧
  (Q (x+2)=4 → carry s (L+1-((x+2)+1))=1 ∧ carry z (L+1-((x+2)+1))=0) ∧
  (Q (x+2)=9 → carry Q (L-((x+2)+1))=0 ∧ carry s (L+1-((x+2)+1))=1 ∧
    carry z (L+1-((x+2)+1))=0 ∧ s (x+2)=9 ∧ z (x+2)=9 ∧ w (x+2)=9 ∧
    carry Q ((x+2)+1)=1 ∧ carry s ((x+2)+1)=0 ∧ carry z ((x+2)+1)=1)) ∧
          ((u (x+1)=4 → (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u ((x+1)+1)=9 ∨ u ((x+1)+1)=14 ∨ u ((x+1)+1)=17 ∨ u ((x+1)+1)=18) ∧
    ((u ((x+1)+1)=9 ∧ T ((x+1)+1)=9 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=0) ∨
     (u ((x+1)+1)=14 ∧ T ((x+1)+1)=9 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=0) ∨
     (u ((x+1)+1)=17 ∧ T ((x+1)+1)=14 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=0) ∨
     (u ((x+1)+1)=17 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=0 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=17 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=1 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=17 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=11 ∧ Q ((x+1)+1)=2 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=18 ∧ T ((x+1)+1)=16 ∧ R ((x+1)+1)=12 ∧ Q ((x+1)+1)=4 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=18 ∧ T ((x+1)+1)=17 ∧ R ((x+1)+1)=14 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1))) ∧
    (((u ((x+1)+1)=9 ∧ (columnSum e E) ((x+1)+1)=9 ∧ carry (columnSum e E) (((x+1)+1)+1)=1 ∧ carry (columnSum e E) (E-(((x+1)+1)+1))=0) ∨
   (u ((x+1)+1)=14 ∧ (columnSum e E) ((x+1)+1)=4 ∧ carry (columnSum e E) (((x+1)+1)+1)=0) ∨
   (u ((x+1)+1)=17 ∧ (columnSum e E) ((x+1)+1)=7 ∧ carry (columnSum e E) (((x+1)+1)+1)=0) ∨
   (u ((x+1)+1)=18 ∧ (columnSum e E) ((x+1)+1)=8 ∧ carry (columnSum e E) (((x+1)+1)+1)=0)) ∧
  carry (columnSum e E) (E-((x+1)+1))=0 ∧
  ((alternatingPhase 4 r)=4 → (columnSum a A) ((x+1)+1)=u ((x+1)+1) ∧ carry (columnSum a A) (A-((x+1)+1))=1 ∧ carry (columnSum a A) (((x+1)+1)+1)=u ((x+1)+1)/10 ∧
    (u ((x+1)+1)=9 → carry (columnSum a A) (A-(((x+1)+1)+1))=1)) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) ((x+1)+1)=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1)) ∧
    ((columnSum e E) ((x+1)+1)=9 → carry (columnSum a A) (A-((x+1)+1))=0 → carry (columnSum a A) (A-(((x+1)+1)+1))=0)))) ∧
  (u (x+1)=7 → (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u ((x+1)+1)=7 ∨ u ((x+1)+1)=8) ∧
    ((u ((x+1)+1)=7 ∧ T ((x+1)+1)=14 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=0) ∨
     (u ((x+1)+1)=7 ∧ T ((x+1)+1)=14 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=0 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=7 ∧ T ((x+1)+1)=14 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=1 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=7 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=11 ∧ Q ((x+1)+1)=2 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=7 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=12 ∧ Q ((x+1)+1)=4 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=8 ∧ T ((x+1)+1)=16 ∧ R ((x+1)+1)=14 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1))) ∧
    ((columnSum e E) ((x+1)+1)+2=u ((x+1)+1) ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) (((x+1)+1)+1)=0 ∧
  ((alternatingPhase 4 r)=4 → (columnSum a A) ((x+1)+1)+3=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1))) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) ((x+1)+1)+2=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1))))) ∧
  (u (x+1)=8 → (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u ((x+1)+1)=9 ∨ u ((x+1)+1)=12 ∨ u ((x+1)+1)=13) ∧
    ((u ((x+1)+1)=9 ∧ T ((x+1)+1)=9 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=0 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=12 ∧ T ((x+1)+1)=4 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=0 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=12 ∧ T ((x+1)+1)=4 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=1 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=12 ∧ T ((x+1)+1)=4 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=2 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=12 ∧ T ((x+1)+1)=5 ∧ R ((x+1)+1)=11 ∧ Q ((x+1)+1)=4 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=13 ∧ T ((x+1)+1)=6 ∧ R ((x+1)+1)=14 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1))) ∧
    (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  ((u ((x+1)+1)=9 ∧ (columnSum e E) ((x+1)+1)=6 ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) (((x+1)+1)+1)=0) ∨
   (u ((x+1)+1)=12 ∧ (columnSum e E) ((x+1)+1)=9 ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) (E-(((x+1)+1)+1))=0 ∧ carry (columnSum e E) (((x+1)+1)+1)=0) ∨
   (u ((x+1)+1)=13 ∧ (columnSum e E) ((x+1)+1)=9 ∧ carry (columnSum e E) (E-((x+1)+1))=1 ∧ carry (columnSum e E) (E-(((x+1)+1)+1))=1 ∧ carry (columnSum e E) (((x+1)+1)+1)=0)) ∧
  ((alternatingPhase 4 r)=4 → (columnSum a A) ((x+1)+1)+4=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1))) ∧
  ((alternatingPhase 4 r)=5 → u ((x+1)+1)=9 ∧ T ((x+1)+1)=9 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=0 ∧
    carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧
    carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1 ∧
    (columnSum e E) ((x+1)+1)=6 ∧ (columnSum a A) ((x+1)+1)+3=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1))))))) ∧
        (Q (x+1)=9 → x+2<A/2 ∧ 34≤L) ∧
        (Q (x+1)=9 → ∀ nextPhase, ¬ (let a := columnSum a A
          let e := columnSum e E
          let i := x+2
          let k := nextPhase
  (k = 4 ∨ k = 5) ∧
  a i = k + 9 * carry a (A-i) ∧
  carry a (i+1) = carry a (A-i) ∧
  e i = 9 ∧ carry e (i+1) = 0 ∧
  carry e (E-i) = 1 ∧ carry e (E-(i+1)) = 1 ∧
  carry u (i+1) = 1 ∧ carry u (L-(i+1)) = 0 ∧
  carry (nextColumns u L) (i+1) = 0 ∧
  carry (nextColumns u L) (L-(i+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1)) = 1)) ∧
        (Q (x+1)=9 → u (x+2)=13 →
          u (x+1)=8 ∧ alternatingPhase 4 r=4 ∧
          A=F+1 ∧
          carry (columnSum f F) F=1 ∧
          carry (columnSum a A) A=1 ∧
          carry (columnSum e E) E=1 ∧
          (∀ j, j<A → nextColumns (columnSum f F) F j=columnSum a A j) ∧
          (∀ j, j<E → nextColumns (columnSum a A) A j=columnSum e E j) ∧
          (∀ j, j<L → nextColumns (columnSum e E) E j=u j) ∧
          (
let a := (columnSum a A);
let e := (columnSum e E);
let u := u;
let A := A;
let E := E;
let L := L;
let i := (x+2);
let k := 5;
  let Q := nextColumns (nextColumns (nextColumns u L) L) L;
  (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := i;
let k := k;
  (
let a := a;
let e := e;
let A := A;
let E := E;
let i := i;
let k := k;
  (k=4 ∨ k=5) ∧
  a i=k+9*carry a (A-i) ∧ carry a (i+1)=carry a (A-i) ∧
  e i=9 ∧ carry e (i+1)=0 ∧
  carry e (E-i)=1 ∧ carry e (E-(i+1))=1
) ∧
  carry u (i+1)=1 ∧ carry u (L-(i+1))=0 ∧
  carry (nextColumns u L) (i+1)=0 ∧
  carry (nextColumns u L) (L-(i+1))=1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1)=1 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1))=0
) ∧ (
let q := Q;
let L := L;
let i := i;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ Q i=9

) ∧
          ∃ n, n<A/2-(x+2) ∧
            (
let a := (columnSum a A);
let e := (columnSum e E);
let u := u;
let A := A;
let E := E;
let L := L;
let i := ((x+2)+n);
let k := (P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 n);
  let Q := nextColumns (nextColumns (nextColumns u L) L) L;
  (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := i;
let k := k;
  (
let a := a;
let e := e;
let A := A;
let E := E;
let i := i;
let k := k;
  (k=4 ∨ k=5) ∧
  a i=k+9*carry a (A-i) ∧ carry a (i+1)=carry a (A-i) ∧
  e i=9 ∧ carry e (i+1)=0 ∧
  carry e (E-i)=1 ∧ carry e (E-(i+1))=1
) ∧
  carry u (i+1)=1 ∧ carry u (L-(i+1))=0 ∧
  carry (nextColumns u L) (i+1)=0 ∧
  carry (nextColumns u L) (L-(i+1))=1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1)=1 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1))=0
) ∧ (
let q := Q;
let L := L;
let i := i;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ Q i=9

) ∧
            (u (((x+2)+n)+1)=4 ∨ u (((x+2)+n)+1)=5) ∧
            (∀ j, j<n → u (((x+2)+j)+1)=9) ∧
            (∀ j, j≤n → (
let a := (columnSum a A);
let e := (columnSum e E);
let u := u;
let A := A;
let E := E;
let L := L;
let i := ((x+2)+j);
let k := (P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 j);
  let Q := nextColumns (nextColumns (nextColumns u L) L) L;
  (
let u := u;
let L := L;
let j := (i+1);
  let T := nextColumns u L;
  let R := nextColumns T L;
  let Q := nextColumns R L;
  carry u (L-(j+1))≤1 ∧ carry T (L-(j+1))≤1 ∧
  carry R (L-(j+1))≤1 ∧
  (u j=4 ∨ u j=5 ∨ u j=9) ∧
  ((u j=4 ∧ T j=9 ∧ R j=9 ∧ Q j=9 ∧ carry u (L-(j+1))=0 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=0 ∧ carry u (j+1)=0 ∧ carry T (j+1)=0 ∧ carry R (j+1)=1) ∨
   (u j=4 ∧ T j=10 ∧ R j=0 ∧ Q j=1 ∧ carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=0 ∧ carry R (L-(j+1))=0 ∧ carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
   (u j=4 ∧ T j=10 ∧ R j=0 ∧ Q j=2 ∧ carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=0 ∧ carry R (L-(j+1))=1 ∧ carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
   (u j=4 ∧ T j=10 ∧ R j=1 ∧ Q j=4 ∧ carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=1 ∧ carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
   (u j=5 ∧ T j=12 ∧ R j=4 ∧ Q j=9 ∧ carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=0 ∧ carry R (L-(j+1))=0 ∧ carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
   (u j=9 ∧ T j=9 ∧ R j=9 ∧ Q j=9 ∧ carry u (L-(j+1))=0 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=0 ∧ carry u (j+1)=1 ∧ carry T (j+1)=0 ∧ carry R (j+1)=1))
) ∧
  (
let q := Q;
let L := L;
let i := (i+1);
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ (
let q := Q;
let L := L;
let i := (i+1);
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  let w := nextColumns z (L+1);
  (q i=0 ∨ q i=1 ∨ q i=2 ∨ q i=4 ∨ q i=9) ∧
  (q i=2 → carry s (L+1-(i+1))=0 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=4 → carry s (L+1-(i+1))=1 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=9 → carry q (L-(i+1))=0 ∧ carry s (L+1-(i+1))=1 ∧
    carry z (L+1-(i+1))=0 ∧ s i=9 ∧ z i=9 ∧ w i=9 ∧
    carry q (i+1)=1 ∧ carry s (i+1)=0 ∧ carry z (i+1)=1)
) ∧
  9≤e (i+1) ∧ e (i+1)≤k+10 ∧
  (u (i+1)=4 → (
let a := a;
let e := e;
let A := A;
let E := E;
let i := i;
let k := k;
  e (i+1) = 14 ∧ carry e ((i+1)+1) = 1 ∧
  carry e (E-(i+1)) = 1 ∧ carry e (E-((i+1)+1)) ≤ 1 ∧
  carry a (i+1) ≤ 1 ∧ carry a (A-(i+1)) ≤ 1 ∧
  carry a ((i+1)+1) ≤ 1 ∧ carry a (A-((i+1)+1)) ≤ 1 ∧
  ((k = 4 ∧ a i = 4 ∧ a (i+1) = 9 ∧
      carry a (i+1) = 0 ∧ carry a (A-i) = 0 ∧
      carry a (A-(i+1)) = 1 ∧ carry a ((i+1)+1) = 0 ∧
      carry a (A-((i+1)+1)) = 1 ∧ (i+1)+1 < A) ∨
   (k = 5 ∧ a i = 5 ∧ a (i+1) = 9 ∧
      carry a (i+1) = 0 ∧ carry a (A-i) = 0 ∧
      carry a (A-(i+1)) = 0 ∧ carry a ((i+1)+1) = 0 ∧
      carry a (A-((i+1)+1)) = 0 ∧ (i+1)+1 < A) ∨
   (k = 5 ∧ a (i+1) = 18 ∧ carry a (A-(i+1)) = 1 ∧
      carry a ((i+1)+1) = 1 ∧ a i = 5 + 9 * carry a (i+1)))
)) ∧
  (u (i+1)=5 → (
let a := a;
let e := e;
let A := A;
let E := E;
let i := i;
let k := k;
  k=5 ∧ a i=5 ∧ carry a (i+1)=0 ∧ carry a (A-i)=0 ∧
  a (i+1)=9 ∧ carry a (A-(i+1))=1 ∧
  carry a ((i+1)+1)=0 ∧ carry a (A-((i+1)+1))=1 ∧
  e (i+1)=15 ∧ carry e ((i+1)+1)=1 ∧ carry e (E-(i+1))=1
)) ∧
  (u (i+1)=9 → (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := (i+1);
let k := (9-k);
  let Q := nextColumns (nextColumns (nextColumns u L) L) L;
  (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := i;
let k := k;
  (
let a := a;
let e := e;
let A := A;
let E := E;
let i := i;
let k := k;
  (k=4 ∨ k=5) ∧
  a i=k+9*carry a (A-i) ∧ carry a (i+1)=carry a (A-i) ∧
  e i=9 ∧ carry e (i+1)=0 ∧
  carry e (E-i)=1 ∧ carry e (E-(i+1))=1
) ∧
  carry u (i+1)=1 ∧ carry u (L-(i+1))=0 ∧
  carry (nextColumns u L) (i+1)=0 ∧
  carry (nextColumns u L) (L-(i+1))=1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1)=1 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1))=0
) ∧ (
let q := Q;
let L := L;
let i := i;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ Q i=9

))
)) ∧
            ((((x+2)+n)+1<A/2) ∨
              (((x+2)+n)+1=A/2 ∧
                (
let f := (columnSum f F);
let a := (columnSum a A);
let e := (columnSum e E);
let u := u;
let F := F;
let A := A;
let E := E;
let L := L;
let i := ((x+2)+n);
let k := (P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 n);
  let T := nextColumns u L;
  let R := nextColumns T L;
  let Q := nextColumns R L;
  F=2*(i+1) ∧ A=2*(i+1)+1 ∧ E=2*(i+1)+2 ∧ L=2*(i+1)+3 ∧
  k=5 ∧ a i=14 ∧ a (i+1)=18 ∧ e (i+1)=14 ∧ e ((i+1)+1)=14 ∧
  u (i+1)=4 ∧ T (i+1)=10 ∧ R (i+1)=0 ∧ Q (i+1)=1 ∧
  u ((i+1)+1)=10 ∧ T ((i+1)+1)=0 ∧ R ((i+1)+1)=2 ∧ Q ((i+1)+1)=4 ∧
  carry u ((i+1)+1)=0 ∧ carry u (L-((i+1)+1))=1 ∧
  carry T ((i+1)+1)=1 ∧ carry T (L-((i+1)+1))=0 ∧
  carry R ((i+1)+1)=0 ∧ carry R (L-((i+1)+1))=0 ∧
  ((f i=9 ∧ f (i+1)=9 ∧ f (i-1)=5 ∧ carry f i=0 ∧ carry f (i+1)=0) ∨
   (f i=18 ∧ f (i+1)=18 ∧ f (i-1)=5 ∧ carry f i=0 ∧ carry f (i+1)=1) ∨
   (f i=18 ∧ f (i+1)=18 ∧ f (i-1)=14 ∧ carry f i=1 ∧ carry f (i+1)=1))
))) ∧
            (u (((x+2)+n)+1)=5 →
              (
let a := (columnSum a A);
let e := (columnSum e E);
let u := u;
let A := A;
let E := E;
let L := L;
let i := ((x+2)+n);
  let T := nextColumns u L;
  let R := nextColumns T L;
  let Q := nextColumns R L;
  let j := (i+1)+1;
  let eta := carry u (L-(j+1));
  let theta := carry T (L-(j+1));
  let phi := carry R (L-(j+1));
  a j=14 ∧ e j=4 ∧ u j=10 ∧
  carry a j=0 ∧ carry a (A-j)=1 ∧ carry a (j+1)=1 ∧ carry e (j+1)=0 ∧ carry e (E-j)=0 ∧
  (
let q := Q;
let L := L;
let i := j;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ (
let q := Q;
let L := L;
let i := j;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  let w := nextColumns z (L+1);
  (q i=0 ∨ q i=1 ∨ q i=2 ∨ q i=4 ∨ q i=9) ∧
  (q i=2 → carry s (L+1-(i+1))=0 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=4 → carry s (L+1-(i+1))=1 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=9 → carry q (L-(i+1))=0 ∧ carry s (L+1-(i+1))=1 ∧
    carry z (L+1-(i+1))=0 ∧ s i=9 ∧ z i=9 ∧ w i=9 ∧
    carry q (i+1)=1 ∧ carry s (i+1)=0 ∧ carry z (i+1)=1)
) ∧
  (Q j=2 ∨ Q j=4 ∨ Q j=9) ∧
  carry u (j+1)=1 ∧ carry T (j+1)=0 ∧ carry R (j+1)=0 ∧
  ((eta=0 ∧ T j=0 ∧ phi=0 ∧ R j=1+theta ∧
      Q j=2+2*theta ∧ (Q j=2 ∨ Q j=4)) ∨
   (eta=1 ∧ theta=1 ∧ phi=1 ∧ T j=1 ∧ R j=4 ∧ Q j=9))
)) ∧
            (u (((x+2)+n)+1)=5 →
              Q ((((x+2)+n)+1)+1)=9 →
              (
let a := (columnSum a A);
let e := (columnSum e E);
let u := u;
let A := A;
let E := E;
let L := L;
let i := ((x+2)+n);
  let T := nextColumns u L;
  let R := nextColumns T L;
  let Q := nextColumns R L;
  let m := ((i+1)+1)+1;
  m<A/2 ∧ u m=14 ∧ T m=9 ∧ R m=9 ∧ Q m=9 ∧
  (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := m;
let k := 4;
  (k = 4 ∨ k = 5) ∧
  a i = k + 9 * carry a (A-i) ∧
  carry a (i+1) = carry a (A-i) ∧
  e i = 9 ∧ carry e (i+1) = 0 ∧
  carry e (E-i) = 1 ∧ carry e (E-(i+1)) = 1 ∧
  carry u (i+1) = 1 ∧ carry u (L-(i+1)) = 0 ∧
  carry (nextColumns u L) (i+1) = 0 ∧
  carry (nextColumns u L) (L-(i+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1)) = 1
) ∧
  (
let q := Q;
let L := L;
let i := m;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ (
let q := Q;
let L := L;
let i := m;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  let w := nextColumns z (L+1);
  (q i=0 ∨ q i=1 ∨ q i=2 ∨ q i=4 ∨ q i=9) ∧
  (q i=2 → carry s (L+1-(i+1))=0 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=4 → carry s (L+1-(i+1))=1 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=9 → carry q (L-(i+1))=0 ∧ carry s (L+1-(i+1))=1 ∧
    carry z (L+1-(i+1))=0 ∧ s i=9 ∧ z i=9 ∧ w i=9 ∧
    carry q (i+1)=1 ∧ carry s (i+1)=0 ∧ carry z (i+1)=1)
)
)) ∧
            (u (((x+2)+n)+1)=5 →
              Q ((((x+2)+n)+1)+1)=9 →
              40+2*r+2*n≤L ∧ 2*x+2*n+14≤L ∧
              r%2=0 ∧ n%2=0 ∧ (((((x+2)+n)+1)+1)+1)%2=0) ∧
            (u (((x+2)+n)+1)=5 →
              (Q ((((x+2)+n)+1)+1)=4 ∨ Q ((((x+2)+n)+1)+1)=9) ∧
              (Q ((((x+2)+n)+1)+1)=4 →
                (
let a := columnSum a A;
let e := columnSum e E;
let u := u;
let A := A;
let E := E;
let L := L;
let i := ((x+2)+n);
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := (i+1)+1
  let m := j+1
  m<A ∧ m<L ∧ Q j=4 ∧
  carry u m=1 ∧ carry u (L-m)=0 ∧
  carry T m=0 ∧ carry T (L-m)=1 ∧
  carry R m=0 ∧ carry R (L-m)=0 ∧
  (
let q := Q;
let L := L;
let i := m;
let s := nextColumns q L
    let t := nextColumns s (L+1)
    let r := nextColumns t (L+1)
    (q i=5 ∨ q i=6 ∨ q i=7 ∨ q i=9 ∨ q i=14 ∨ q i=15 ∨ q i=16) ∧
    (s i=9 ∨ s i=10 ∨ s i=11 ∨ s i=14) ∧ carry s (i+1)=1 ∧
    (q i=5 ∨ q i=14 → s i=9 ∧ carry s (L+1-(i+1))=1 ∧
      t i=0 ∧ r i=1+carry t (L+1-(i+1)) ∧ carry t (i+1)=0) ∧
    (q i=6 ∨ q i=15 → s i=10 ∧ t i=1+carry s (L+1-(i+1)) ∧
      r i=3+2*carry s (L+1-(i+1))+carry t (L+1-(i+1)) ∧
      carry t (i+1)=0) ∧
    (q i=7 ∨ q i=16 → s i=11 ∧ t i=3+carry s (L+1-(i+1)) ∧
      r i=7+2*carry s (L+1-(i+1))+carry t (L+1-(i+1)) ∧
      carry s (L+1-(i+1))+carry t (L+1-(i+1))≤1 ∧ carry t (i+1)=0) ∧
    (q i=9 → carry q (L-(i+1))=1 ∧ carry q (L-i)=1 ∧
      carry q (i+1)=0 ∧ s i=14 ∧ carry s (L+1-(i+1))=0 ∧
      carry t (L+1-(i+1))=0 ∧ t i=9 ∧ r i=9 ∧ carry t (i+1)=1)
) ∧ (
let u := u;
let L := L;
let m := m;
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-(m+1))
  let theta := carry T (L-(m+1))
  let phi := carry R (L-(m+1))
  ((u m=5 ∧ T m=11 ∧ R m=2 ∧ Q m=5 ∧ eta=0 ∧ theta=0 ∧ phi=1) ∨
    (u m=5 ∧ T m=11 ∧ R m=3 ∧ Q m=6 ∧ eta=0 ∧ theta=1 ∧ phi=0) ∨
    (u m=5 ∧ T m=11 ∧ R m=3 ∧ Q m=7 ∧ eta=0 ∧ theta=1 ∧ phi=1) ∨
    (u m=5 ∧ T m=12 ∧ R m=4 ∧ Q m=9 ∧ eta=1 ∧ theta=0 ∧ phi=1) ∨
    (u m=6 ∧ T m=13 ∧ R m=7 ∧ Q m=14 ∧ eta=0 ∧ theta=1 ∧ phi=0) ∨
    (u m=6 ∧ T m=13 ∧ R m=7 ∧ Q m=15 ∧ eta=0 ∧ theta=1 ∧ phi=1) ∨
    (u m=6 ∧ T m=14 ∧ R m=8 ∧ Q m=16 ∧ eta=1 ∧ theta=0 ∧ phi=0)) ∧
  (u m=5 ∨ u m=6) ∧
  carry u (m+1)=0 ∧ carry T (m+1)=1 ∧ carry R (m+1)=0 ∧
  eta≤1 ∧ theta≤1 ∧ phi≤1
) ∧
  e m=u m+5 ∧ carry e m=0 ∧ carry e (E-m)=1 ∧ carry e (m+1)=1 ∧
  carry a m=1 ∧ a m=u m+9*carry a (A-m) ∧
  carry a (m+1)=carry a (A-m) ∧ carry a (A-m)≤1
))))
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
        (
  ((alternatingPhase 4 r) = 4 ∨ (alternatingPhase 4 r) = 5) ∧
  (columnSum a A) (12+r) = (alternatingPhase 4 r) + 9 * carry (columnSum a A) (A-(12+r)) ∧
  carry (columnSum a A) ((12+r)+1) = carry (columnSum a A) (A-(12+r)) ∧
  (columnSum e E) (12+r) = 9 ∧ carry (columnSum e E) ((12+r)+1) = 0 ∧
  carry (columnSum e E) (E-(12+r)) = 1 ∧ carry (columnSum e E) (E-((12+r)+1)) = 1 ∧
  carry u ((12+r)+1) = 1 ∧ carry u (L-((12+r)+1)) = 0 ∧
  carry (nextColumns u L) ((12+r)+1) = 0 ∧
  carry (nextColumns u L) (L-((12+r)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) ((12+r)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((12+r)+1)) = 1
        ) ∧
        u x=4 ∧
        (∀ j, 13≤j → j<x → u j=9) ∧
        (∀ j, 13≤j → j≤x → (
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u j = 4 ∨ u j = 9) ∧
  carry u (L-(j+1)) = 0 ∧ T j = 9 ∧ carry T (L-(j+1)) = 1 ∧
  R j = 9 ∧ carry R (L-(j+1)) = 1 ∧ Q j = 9 ∧
  carry T (j+1) = 0 ∧ carry R (j+1) = 0 ∧
  ((u j = 4 ∧ carry u (j+1) = 0) ∨
   (u j = 9 ∧ carry u (j+1) = 1))
        )) ∧
        E=A+1 ∧ L=E+1 ∧
        x+1<A ∧ x+1<E ∧ x+1<L ∧
        (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  Q ((x+1)-1)=9 ∧ carry Q (x+1)=1 ∧
  carry Q (L-((x+1)-1))=0 ∧ carry Q (L-(x+1))=0 ∧
  carry s (x+1)=0 ∧ carry s (L+1-(x+1))=1 ∧
  carry z (x+1)=1 ∧ carry z (L+1-(x+1))=0) ∧
        (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  let w := nextColumns z (L+1)
  (Q (x+1)=0 ∨ Q (x+1)=1 ∨ Q (x+1)=2 ∨ Q (x+1)=4 ∨ Q (x+1)=9) ∧
  (Q (x+1)=2 → carry s (L+1-((x+1)+1))=0 ∧ carry z (L+1-((x+1)+1))=0) ∧
  (Q (x+1)=4 → carry s (L+1-((x+1)+1))=1 ∧ carry z (L+1-((x+1)+1))=0) ∧
  (Q (x+1)=9 → carry Q (L-((x+1)+1))=0 ∧ carry s (L+1-((x+1)+1))=1 ∧
    carry z (L+1-((x+1)+1))=0 ∧ s (x+1)=9 ∧ z (x+1)=9 ∧ w (x+1)=9 ∧
    carry Q ((x+1)+1)=1 ∧ carry s ((x+1)+1)=0 ∧ carry z ((x+1)+1)=1)) ∧
        (
        ((((alternatingPhase 4 r) = 4 ∨ (alternatingPhase 4 r) = 5) ∧
  (columnSum a A) (12+r) = (alternatingPhase 4 r) + 9 * carry (columnSum a A) (A-(12+r)) ∧
  carry (columnSum a A) ((12+r)+1) = carry (columnSum a A) (A-(12+r)) ∧
  (columnSum e E) (12+r) = 9 ∧ carry (columnSum e E) ((12+r)+1) = 0 ∧
  carry (columnSum e E) (E-(12+r)) = 1 ∧ carry (columnSum e E) (E-((12+r)+1)) = 1 ∧
  carry u ((12+r)+1) = 1 ∧ carry u (L-((12+r)+1)) = 0 ∧
  carry (nextColumns u L) ((12+r)+1) = 0 ∧
  carry (nextColumns u L) (L-((12+r)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) ((12+r)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((12+r)+1)) = 1) ∧
          (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u x = 4 ∨ u x = 9) ∧
  carry u (L-(x+1)) = 0 ∧ T x = 9 ∧ carry T (L-(x+1)) = 1 ∧
  R x = 9 ∧ carry R (L-(x+1)) = 1 ∧ Q x = 9 ∧
  carry T (x+1) = 0 ∧ carry R (x+1) = 0 ∧
  ((u x = 4 ∧ carry u (x+1) = 0) ∨
   (u x = 9 ∧ carry u (x+1) = 1))) ∧
          ((columnSum e E) ((12+r)+1) = 14 ∧ carry (columnSum e E) (((12+r)+1)+1) = 1 ∧
  carry (columnSum e E) (E-((12+r)+1)) = 1 ∧ carry (columnSum e E) (E-(((12+r)+1)+1)) ≤ 1 ∧
  carry (columnSum a A) ((12+r)+1) ≤ 1 ∧ carry (columnSum a A) (A-((12+r)+1)) ≤ 1 ∧
  carry (columnSum a A) (((12+r)+1)+1) ≤ 1 ∧ carry (columnSum a A) (A-(((12+r)+1)+1)) ≤ 1 ∧
  (((alternatingPhase 4 r) = 4 ∧ (columnSum a A) (12+r) = 4 ∧ (columnSum a A) ((12+r)+1) = 9 ∧
      carry (columnSum a A) ((12+r)+1) = 0 ∧ carry (columnSum a A) (A-(12+r)) = 0 ∧
      carry (columnSum a A) (A-((12+r)+1)) = 1 ∧ carry (columnSum a A) (((12+r)+1)+1) = 0 ∧
      carry (columnSum a A) (A-(((12+r)+1)+1)) = 1 ∧ ((12+r)+1)+1 < A) ∨
   ((alternatingPhase 4 r) = 5 ∧ (columnSum a A) (12+r) = 5 ∧ (columnSum a A) ((12+r)+1) = 9 ∧
      carry (columnSum a A) ((12+r)+1) = 0 ∧ carry (columnSum a A) (A-(12+r)) = 0 ∧
      carry (columnSum a A) (A-((12+r)+1)) = 0 ∧ carry (columnSum a A) (((12+r)+1)+1) = 0 ∧
      carry (columnSum a A) (A-(((12+r)+1)+1)) = 0 ∧ ((12+r)+1)+1 < A) ∨
   ((alternatingPhase 4 r) = 5 ∧ (columnSum a A) ((12+r)+1) = 18 ∧ carry (columnSum a A) (A-((12+r)+1)) = 1 ∧
      carry (columnSum a A) (((12+r)+1)+1) = 1 ∧ (columnSum a A) (12+r) = 5 + 9 * carry (columnSum a A) ((12+r)+1))))) ∧
        (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-((x+1)+1))
  let theta := carry T (L-((x+1)+1))
  let phi := carry R (L-((x+1)+1))
  (u (x+1)=4 ∨ u (x+1)=7 ∨ u (x+1)=8) ∧ carry u ((x+1)+1)=0 ∧
  ((u (x+1)=4 ∧ T (x+1)=9 ∧ R (x+1)=9 ∧ Q (x+1)=9 ∧ eta=1 ∧ theta=1 ∧ phi=1 ∧ carry T ((x+1)+1)=0 ∧ carry R ((x+1)+1)=0) ∨
   (u (x+1)=7 ∧ T (x+1)=14 ∧ R (x+1)=9 ∧ Q (x+1)=9 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=0) ∨
   (u (x+1)=7 ∧ T (x+1)=15 ∧ R (x+1)=10 ∧ Q (x+1)=0 ∧ eta=1 ∧ theta=0 ∧ phi=0 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=7 ∧ T (x+1)=15 ∧ R (x+1)=10 ∧ Q (x+1)=1 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=7 ∧ T (x+1)=15 ∧ R (x+1)=11 ∧ Q (x+1)=2 ∧ eta=1 ∧ theta=1 ∧ phi=0 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=8 ∧ T (x+1)=16 ∧ R (x+1)=12 ∧ Q (x+1)=4 ∧ eta=0 ∧ theta=0 ∧ phi=0 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=8 ∧ T (x+1)=17 ∧ R (x+1)=14 ∧ Q (x+1)=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1))) ∧
        ((u (x+1)=4 → (columnSum e E) (x+1)=9 ∧ carry (columnSum e E) (E-(x+1))=0 ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) ((x+1)+1)=1) ∧
  (u (x+1)=7 → ((columnSum e E) (x+1)=2 ∧ carry (columnSum e E) (E-(x+1))=0 ∧ carry (columnSum e E) ((x+1)+1)=0) ∨
    ((columnSum e E) (x+1)=11 ∧ carry (columnSum e E) (E-(x+1))=1 ∧ carry (columnSum e E) ((x+1)+1)=1)) ∧
  (u (x+1)=8 → ((columnSum e E) (x+1)=3 ∧ carry (columnSum e E) (E-(x+1))=0 ∧ carry (columnSum e E) ((x+1)+1)=0) ∨
    ((columnSum e E) (x+1)=12 ∧ carry (columnSum e E) (E-(x+1))=1 ∧ carry (columnSum e E) ((x+1)+1)=1))) ∧
        (let j := (12+r)+1
  let z := j+1
  ((alternatingPhase 4 r)=4 →
    (u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=9 ∧ carry (columnSum a A) (z+1)=0 ∧ carry (columnSum a A) (A-(z+1))=1) ∨
    (u z=7 ∧ (columnSum e E) z=2 ∧ (columnSum a A) z=12 ∧ carry (columnSum a A) (z+1)=1) ∨
    (u z=8 ∧ (columnSum e E) z=3 ∧ (columnSum a A) z=13 ∧ carry (columnSum a A) (z+1)=1)) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) j=9 →
    (u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=0 ∧ carry (columnSum a A) (z+1)=0) ∨
    (u z=7 ∧ (columnSum e E) z=11 ∧ (columnSum a A) z=2 ∧ carry (columnSum a A) (z+1)=0) ∨
    (u z=8 ∧ (columnSum e E) z=12 ∧ (columnSum a A) z=3 ∧ carry (columnSum a A) (z+1)=0)) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) j=18 →
    (carry (columnSum a A) (A-z)=0 ∧
      ((u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=0 ∧ carry (columnSum a A) (z+1)=0) ∨
       (u z=7 ∧ (columnSum e E) z=11 ∧ (columnSum a A) z=2 ∧ carry (columnSum a A) (z+1)=0) ∨
       (u z=8 ∧ (columnSum e E) z=12 ∧ (columnSum a A) z=3 ∧ carry (columnSum a A) (z+1)=0))) ∨
    (carry (columnSum a A) (A-z)=1 ∧
      ((u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=9 ∧ carry (columnSum a A) (z+1)=1 ∧ carry (columnSum a A) (A-(z+1))=1) ∨
       (u z=7 ∧ (columnSum e E) z=11 ∧ (columnSum a A) z=11 ∧ carry (columnSum a A) (z+1)=1) ∨
       (u z=8 ∧ (columnSum e E) z=12 ∧ (columnSum a A) z=12 ∧ carry (columnSum a A) (z+1)=1)))))
        ) ∧
        (∀ nextPhase, ¬ ((nextPhase = 4 ∨ nextPhase = 5) ∧
  (columnSum a A) (x+1) = nextPhase + 9 * carry (columnSum a A) (A-(x+1)) ∧
  carry (columnSum a A) ((x+1)+1) = carry (columnSum a A) (A-(x+1)) ∧
  (columnSum e E) (x+1) = 9 ∧ carry (columnSum e E) ((x+1)+1) = 0 ∧
  carry (columnSum e E) (E-(x+1)) = 1 ∧ carry (columnSum e E) (E-((x+1)+1)) = 1 ∧
  carry u ((x+1)+1) = 1 ∧ carry u (L-((x+1)+1)) = 0 ∧
  carry (nextColumns u L) ((x+1)+1) = 0 ∧
  carry (nextColumns u L) (L-((x+1)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) ((x+1)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((x+1)+1)) = 1)) ∧
        (Q (x+1)=9 → x+2<A ∧ x+2<E ∧ x+2<L ∧
          (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  Q ((x+2)-1)=9 ∧ carry Q (x+2)=1 ∧
  carry Q (L-((x+2)-1))=0 ∧ carry Q (L-(x+2))=0 ∧
  carry s (x+2)=0 ∧ carry s (L+1-(x+2))=1 ∧
  carry z (x+2)=1 ∧ carry z (L+1-(x+2))=0) ∧
          (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  let w := nextColumns z (L+1)
  (Q (x+2)=0 ∨ Q (x+2)=1 ∨ Q (x+2)=2 ∨ Q (x+2)=4 ∨ Q (x+2)=9) ∧
  (Q (x+2)=2 → carry s (L+1-((x+2)+1))=0 ∧ carry z (L+1-((x+2)+1))=0) ∧
  (Q (x+2)=4 → carry s (L+1-((x+2)+1))=1 ∧ carry z (L+1-((x+2)+1))=0) ∧
  (Q (x+2)=9 → carry Q (L-((x+2)+1))=0 ∧ carry s (L+1-((x+2)+1))=1 ∧
    carry z (L+1-((x+2)+1))=0 ∧ s (x+2)=9 ∧ z (x+2)=9 ∧ w (x+2)=9 ∧
    carry Q ((x+2)+1)=1 ∧ carry s ((x+2)+1)=0 ∧ carry z ((x+2)+1)=1)) ∧
          ((u (x+1)=4 → (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u ((x+1)+1)=9 ∨ u ((x+1)+1)=14 ∨ u ((x+1)+1)=17 ∨ u ((x+1)+1)=18) ∧
    ((u ((x+1)+1)=9 ∧ T ((x+1)+1)=9 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=0) ∨
     (u ((x+1)+1)=14 ∧ T ((x+1)+1)=9 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=0) ∨
     (u ((x+1)+1)=17 ∧ T ((x+1)+1)=14 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=0) ∨
     (u ((x+1)+1)=17 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=0 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=17 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=1 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=17 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=11 ∧ Q ((x+1)+1)=2 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=18 ∧ T ((x+1)+1)=16 ∧ R ((x+1)+1)=12 ∧ Q ((x+1)+1)=4 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=18 ∧ T ((x+1)+1)=17 ∧ R ((x+1)+1)=14 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1))) ∧
    (((u ((x+1)+1)=9 ∧ (columnSum e E) ((x+1)+1)=9 ∧ carry (columnSum e E) (((x+1)+1)+1)=1 ∧ carry (columnSum e E) (E-(((x+1)+1)+1))=0) ∨
   (u ((x+1)+1)=14 ∧ (columnSum e E) ((x+1)+1)=4 ∧ carry (columnSum e E) (((x+1)+1)+1)=0) ∨
   (u ((x+1)+1)=17 ∧ (columnSum e E) ((x+1)+1)=7 ∧ carry (columnSum e E) (((x+1)+1)+1)=0) ∨
   (u ((x+1)+1)=18 ∧ (columnSum e E) ((x+1)+1)=8 ∧ carry (columnSum e E) (((x+1)+1)+1)=0)) ∧
  carry (columnSum e E) (E-((x+1)+1))=0 ∧
  ((alternatingPhase 4 r)=4 → (columnSum a A) ((x+1)+1)=u ((x+1)+1) ∧ carry (columnSum a A) (A-((x+1)+1))=1 ∧ carry (columnSum a A) (((x+1)+1)+1)=u ((x+1)+1)/10 ∧
    (u ((x+1)+1)=9 → carry (columnSum a A) (A-(((x+1)+1)+1))=1)) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) ((x+1)+1)=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1)) ∧
    ((columnSum e E) ((x+1)+1)=9 → carry (columnSum a A) (A-((x+1)+1))=0 → carry (columnSum a A) (A-(((x+1)+1)+1))=0)))) ∧
  (u (x+1)=7 → (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u ((x+1)+1)=7 ∨ u ((x+1)+1)=8) ∧
    ((u ((x+1)+1)=7 ∧ T ((x+1)+1)=14 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=0) ∨
     (u ((x+1)+1)=7 ∧ T ((x+1)+1)=14 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=0 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=7 ∧ T ((x+1)+1)=14 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=1 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=7 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=11 ∧ Q ((x+1)+1)=2 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=7 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=12 ∧ Q ((x+1)+1)=4 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=8 ∧ T ((x+1)+1)=16 ∧ R ((x+1)+1)=14 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1))) ∧
    ((columnSum e E) ((x+1)+1)+2=u ((x+1)+1) ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) (((x+1)+1)+1)=0 ∧
  ((alternatingPhase 4 r)=4 → (columnSum a A) ((x+1)+1)+3=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1))) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) ((x+1)+1)+2=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1))))) ∧
  (u (x+1)=8 → (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u ((x+1)+1)=9 ∨ u ((x+1)+1)=12 ∨ u ((x+1)+1)=13) ∧
    ((u ((x+1)+1)=9 ∧ T ((x+1)+1)=9 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=0 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=12 ∧ T ((x+1)+1)=4 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=0 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=12 ∧ T ((x+1)+1)=4 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=1 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=12 ∧ T ((x+1)+1)=4 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=2 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=12 ∧ T ((x+1)+1)=5 ∧ R ((x+1)+1)=11 ∧ Q ((x+1)+1)=4 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=13 ∧ T ((x+1)+1)=6 ∧ R ((x+1)+1)=14 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1))) ∧
    (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  ((u ((x+1)+1)=9 ∧ (columnSum e E) ((x+1)+1)=6 ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) (((x+1)+1)+1)=0) ∨
   (u ((x+1)+1)=12 ∧ (columnSum e E) ((x+1)+1)=9 ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) (E-(((x+1)+1)+1))=0 ∧ carry (columnSum e E) (((x+1)+1)+1)=0) ∨
   (u ((x+1)+1)=13 ∧ (columnSum e E) ((x+1)+1)=9 ∧ carry (columnSum e E) (E-((x+1)+1))=1 ∧ carry (columnSum e E) (E-(((x+1)+1)+1))=1 ∧ carry (columnSum e E) (((x+1)+1)+1)=0)) ∧
  ((alternatingPhase 4 r)=4 → (columnSum a A) ((x+1)+1)+4=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1))) ∧
  ((alternatingPhase 4 r)=5 → u ((x+1)+1)=9 ∧ T ((x+1)+1)=9 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=0 ∧
    carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧
    carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1 ∧
    (columnSum e E) ((x+1)+1)=6 ∧ (columnSum a A) ((x+1)+1)+3=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1))))))) ∧
        (Q (x+1)=9 → x+2<A/2 ∧ 34≤L) ∧
        (Q (x+1)=9 → ∀ nextPhase, ¬ (let a := columnSum a A
          let e := columnSum e E
          let i := x+2
          let k := nextPhase
  (k = 4 ∨ k = 5) ∧
  a i = k + 9 * carry a (A-i) ∧
  carry a (i+1) = carry a (A-i) ∧
  e i = 9 ∧ carry e (i+1) = 0 ∧
  carry e (E-i) = 1 ∧ carry e (E-(i+1)) = 1 ∧
  carry u (i+1) = 1 ∧ carry u (L-(i+1)) = 0 ∧
  carry (nextColumns u L) (i+1) = 0 ∧
  carry (nextColumns u L) (L-(i+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1)) = 1)) ∧
        (Q (x+1)=9 → u (x+2)=13 →
          u (x+1)=8 ∧ alternatingPhase 4 r=4 ∧
          A=F+1 ∧
          carry (columnSum f F) F=1 ∧
          carry (columnSum a A) A=1 ∧
          carry (columnSum e E) E=1 ∧
          (∀ j, j<A → nextColumns (columnSum f F) F j=columnSum a A j) ∧
          (∀ j, j<E → nextColumns (columnSum a A) A j=columnSum e E j) ∧
          (∀ j, j<L → nextColumns (columnSum e E) E j=u j) ∧
          (
let a := (columnSum a A);
let e := (columnSum e E);
let u := u;
let A := A;
let E := E;
let L := L;
let i := (x+2);
let k := 5;
  let Q := nextColumns (nextColumns (nextColumns u L) L) L;
  (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := i;
let k := k;
  (
let a := a;
let e := e;
let A := A;
let E := E;
let i := i;
let k := k;
  (k=4 ∨ k=5) ∧
  a i=k+9*carry a (A-i) ∧ carry a (i+1)=carry a (A-i) ∧
  e i=9 ∧ carry e (i+1)=0 ∧
  carry e (E-i)=1 ∧ carry e (E-(i+1))=1
) ∧
  carry u (i+1)=1 ∧ carry u (L-(i+1))=0 ∧
  carry (nextColumns u L) (i+1)=0 ∧
  carry (nextColumns u L) (L-(i+1))=1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1)=1 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1))=0
) ∧ (
let q := Q;
let L := L;
let i := i;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ Q i=9

) ∧
          ∃ n, n<A/2-(x+2) ∧
            (
let a := (columnSum a A);
let e := (columnSum e E);
let u := u;
let A := A;
let E := E;
let L := L;
let i := ((x+2)+n);
let k := (P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 n);
  let Q := nextColumns (nextColumns (nextColumns u L) L) L;
  (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := i;
let k := k;
  (
let a := a;
let e := e;
let A := A;
let E := E;
let i := i;
let k := k;
  (k=4 ∨ k=5) ∧
  a i=k+9*carry a (A-i) ∧ carry a (i+1)=carry a (A-i) ∧
  e i=9 ∧ carry e (i+1)=0 ∧
  carry e (E-i)=1 ∧ carry e (E-(i+1))=1
) ∧
  carry u (i+1)=1 ∧ carry u (L-(i+1))=0 ∧
  carry (nextColumns u L) (i+1)=0 ∧
  carry (nextColumns u L) (L-(i+1))=1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1)=1 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1))=0
) ∧ (
let q := Q;
let L := L;
let i := i;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ Q i=9

) ∧
            (u (((x+2)+n)+1)=4 ∨ u (((x+2)+n)+1)=5) ∧
            (∀ j, j<n → u (((x+2)+j)+1)=9) ∧
            (∀ j, j≤n → (
let a := (columnSum a A);
let e := (columnSum e E);
let u := u;
let A := A;
let E := E;
let L := L;
let i := ((x+2)+j);
let k := (P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 j);
  let Q := nextColumns (nextColumns (nextColumns u L) L) L;
  (
let u := u;
let L := L;
let j := (i+1);
  let T := nextColumns u L;
  let R := nextColumns T L;
  let Q := nextColumns R L;
  carry u (L-(j+1))≤1 ∧ carry T (L-(j+1))≤1 ∧
  carry R (L-(j+1))≤1 ∧
  (u j=4 ∨ u j=5 ∨ u j=9) ∧
  ((u j=4 ∧ T j=9 ∧ R j=9 ∧ Q j=9 ∧ carry u (L-(j+1))=0 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=0 ∧ carry u (j+1)=0 ∧ carry T (j+1)=0 ∧ carry R (j+1)=1) ∨
   (u j=4 ∧ T j=10 ∧ R j=0 ∧ Q j=1 ∧ carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=0 ∧ carry R (L-(j+1))=0 ∧ carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
   (u j=4 ∧ T j=10 ∧ R j=0 ∧ Q j=2 ∧ carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=0 ∧ carry R (L-(j+1))=1 ∧ carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
   (u j=4 ∧ T j=10 ∧ R j=1 ∧ Q j=4 ∧ carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=1 ∧ carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
   (u j=5 ∧ T j=12 ∧ R j=4 ∧ Q j=9 ∧ carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=0 ∧ carry R (L-(j+1))=0 ∧ carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
   (u j=9 ∧ T j=9 ∧ R j=9 ∧ Q j=9 ∧ carry u (L-(j+1))=0 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=0 ∧ carry u (j+1)=1 ∧ carry T (j+1)=0 ∧ carry R (j+1)=1))
) ∧
  (
let q := Q;
let L := L;
let i := (i+1);
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ (
let q := Q;
let L := L;
let i := (i+1);
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  let w := nextColumns z (L+1);
  (q i=0 ∨ q i=1 ∨ q i=2 ∨ q i=4 ∨ q i=9) ∧
  (q i=2 → carry s (L+1-(i+1))=0 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=4 → carry s (L+1-(i+1))=1 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=9 → carry q (L-(i+1))=0 ∧ carry s (L+1-(i+1))=1 ∧
    carry z (L+1-(i+1))=0 ∧ s i=9 ∧ z i=9 ∧ w i=9 ∧
    carry q (i+1)=1 ∧ carry s (i+1)=0 ∧ carry z (i+1)=1)
) ∧
  9≤e (i+1) ∧ e (i+1)≤k+10 ∧
  (u (i+1)=4 → (
let a := a;
let e := e;
let A := A;
let E := E;
let i := i;
let k := k;
  e (i+1) = 14 ∧ carry e ((i+1)+1) = 1 ∧
  carry e (E-(i+1)) = 1 ∧ carry e (E-((i+1)+1)) ≤ 1 ∧
  carry a (i+1) ≤ 1 ∧ carry a (A-(i+1)) ≤ 1 ∧
  carry a ((i+1)+1) ≤ 1 ∧ carry a (A-((i+1)+1)) ≤ 1 ∧
  ((k = 4 ∧ a i = 4 ∧ a (i+1) = 9 ∧
      carry a (i+1) = 0 ∧ carry a (A-i) = 0 ∧
      carry a (A-(i+1)) = 1 ∧ carry a ((i+1)+1) = 0 ∧
      carry a (A-((i+1)+1)) = 1 ∧ (i+1)+1 < A) ∨
   (k = 5 ∧ a i = 5 ∧ a (i+1) = 9 ∧
      carry a (i+1) = 0 ∧ carry a (A-i) = 0 ∧
      carry a (A-(i+1)) = 0 ∧ carry a ((i+1)+1) = 0 ∧
      carry a (A-((i+1)+1)) = 0 ∧ (i+1)+1 < A) ∨
   (k = 5 ∧ a (i+1) = 18 ∧ carry a (A-(i+1)) = 1 ∧
      carry a ((i+1)+1) = 1 ∧ a i = 5 + 9 * carry a (i+1)))
)) ∧
  (u (i+1)=5 → (
let a := a;
let e := e;
let A := A;
let E := E;
let i := i;
let k := k;
  k=5 ∧ a i=5 ∧ carry a (i+1)=0 ∧ carry a (A-i)=0 ∧
  a (i+1)=9 ∧ carry a (A-(i+1))=1 ∧
  carry a ((i+1)+1)=0 ∧ carry a (A-((i+1)+1))=1 ∧
  e (i+1)=15 ∧ carry e ((i+1)+1)=1 ∧ carry e (E-(i+1))=1
)) ∧
  (u (i+1)=9 → (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := (i+1);
let k := (9-k);
  let Q := nextColumns (nextColumns (nextColumns u L) L) L;
  (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := i;
let k := k;
  (
let a := a;
let e := e;
let A := A;
let E := E;
let i := i;
let k := k;
  (k=4 ∨ k=5) ∧
  a i=k+9*carry a (A-i) ∧ carry a (i+1)=carry a (A-i) ∧
  e i=9 ∧ carry e (i+1)=0 ∧
  carry e (E-i)=1 ∧ carry e (E-(i+1))=1
) ∧
  carry u (i+1)=1 ∧ carry u (L-(i+1))=0 ∧
  carry (nextColumns u L) (i+1)=0 ∧
  carry (nextColumns u L) (L-(i+1))=1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1)=1 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1))=0
) ∧ (
let q := Q;
let L := L;
let i := i;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ Q i=9

))
)) ∧
            ((((x+2)+n)+1<A/2) ∨
              (((x+2)+n)+1=A/2 ∧
                (
let f := (columnSum f F);
let a := (columnSum a A);
let e := (columnSum e E);
let u := u;
let F := F;
let A := A;
let E := E;
let L := L;
let i := ((x+2)+n);
let k := (P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 n);
  let T := nextColumns u L;
  let R := nextColumns T L;
  let Q := nextColumns R L;
  F=2*(i+1) ∧ A=2*(i+1)+1 ∧ E=2*(i+1)+2 ∧ L=2*(i+1)+3 ∧
  k=5 ∧ a i=14 ∧ a (i+1)=18 ∧ e (i+1)=14 ∧ e ((i+1)+1)=14 ∧
  u (i+1)=4 ∧ T (i+1)=10 ∧ R (i+1)=0 ∧ Q (i+1)=1 ∧
  u ((i+1)+1)=10 ∧ T ((i+1)+1)=0 ∧ R ((i+1)+1)=2 ∧ Q ((i+1)+1)=4 ∧
  carry u ((i+1)+1)=0 ∧ carry u (L-((i+1)+1))=1 ∧
  carry T ((i+1)+1)=1 ∧ carry T (L-((i+1)+1))=0 ∧
  carry R ((i+1)+1)=0 ∧ carry R (L-((i+1)+1))=0 ∧
  ((f i=9 ∧ f (i+1)=9 ∧ f (i-1)=5 ∧ carry f i=0 ∧ carry f (i+1)=0) ∨
   (f i=18 ∧ f (i+1)=18 ∧ f (i-1)=5 ∧ carry f i=0 ∧ carry f (i+1)=1) ∨
   (f i=18 ∧ f (i+1)=18 ∧ f (i-1)=14 ∧ carry f i=1 ∧ carry f (i+1)=1))
))) ∧
            (u (((x+2)+n)+1)=5 →
              (
let a := (columnSum a A);
let e := (columnSum e E);
let u := u;
let A := A;
let E := E;
let L := L;
let i := ((x+2)+n);
  let T := nextColumns u L;
  let R := nextColumns T L;
  let Q := nextColumns R L;
  let j := (i+1)+1;
  let eta := carry u (L-(j+1));
  let theta := carry T (L-(j+1));
  let phi := carry R (L-(j+1));
  a j=14 ∧ e j=4 ∧ u j=10 ∧
  carry a j=0 ∧ carry a (A-j)=1 ∧ carry a (j+1)=1 ∧ carry e (j+1)=0 ∧ carry e (E-j)=0 ∧
  (
let q := Q;
let L := L;
let i := j;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ (
let q := Q;
let L := L;
let i := j;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  let w := nextColumns z (L+1);
  (q i=0 ∨ q i=1 ∨ q i=2 ∨ q i=4 ∨ q i=9) ∧
  (q i=2 → carry s (L+1-(i+1))=0 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=4 → carry s (L+1-(i+1))=1 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=9 → carry q (L-(i+1))=0 ∧ carry s (L+1-(i+1))=1 ∧
    carry z (L+1-(i+1))=0 ∧ s i=9 ∧ z i=9 ∧ w i=9 ∧
    carry q (i+1)=1 ∧ carry s (i+1)=0 ∧ carry z (i+1)=1)
) ∧
  (Q j=2 ∨ Q j=4 ∨ Q j=9) ∧
  carry u (j+1)=1 ∧ carry T (j+1)=0 ∧ carry R (j+1)=0 ∧
  ((eta=0 ∧ T j=0 ∧ phi=0 ∧ R j=1+theta ∧
      Q j=2+2*theta ∧ (Q j=2 ∨ Q j=4)) ∨
   (eta=1 ∧ theta=1 ∧ phi=1 ∧ T j=1 ∧ R j=4 ∧ Q j=9))
)) ∧
            (u (((x+2)+n)+1)=5 →
              Q ((((x+2)+n)+1)+1)=9 →
              (
let a := (columnSum a A);
let e := (columnSum e E);
let u := u;
let A := A;
let E := E;
let L := L;
let i := ((x+2)+n);
  let T := nextColumns u L;
  let R := nextColumns T L;
  let Q := nextColumns R L;
  let m := ((i+1)+1)+1;
  m<A/2 ∧ u m=14 ∧ T m=9 ∧ R m=9 ∧ Q m=9 ∧
  (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := m;
let k := 4;
  (k = 4 ∨ k = 5) ∧
  a i = k + 9 * carry a (A-i) ∧
  carry a (i+1) = carry a (A-i) ∧
  e i = 9 ∧ carry e (i+1) = 0 ∧
  carry e (E-i) = 1 ∧ carry e (E-(i+1)) = 1 ∧
  carry u (i+1) = 1 ∧ carry u (L-(i+1)) = 0 ∧
  carry (nextColumns u L) (i+1) = 0 ∧
  carry (nextColumns u L) (L-(i+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1)) = 1
) ∧
  (
let q := Q;
let L := L;
let i := m;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ (
let q := Q;
let L := L;
let i := m;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  let w := nextColumns z (L+1);
  (q i=0 ∨ q i=1 ∨ q i=2 ∨ q i=4 ∨ q i=9) ∧
  (q i=2 → carry s (L+1-(i+1))=0 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=4 → carry s (L+1-(i+1))=1 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=9 → carry q (L-(i+1))=0 ∧ carry s (L+1-(i+1))=1 ∧
    carry z (L+1-(i+1))=0 ∧ s i=9 ∧ z i=9 ∧ w i=9 ∧
    carry q (i+1)=1 ∧ carry s (i+1)=0 ∧ carry z (i+1)=1)
)
)) ∧
            (u (((x+2)+n)+1)=5 →
              Q ((((x+2)+n)+1)+1)=9 →
              40+2*r+2*n≤L ∧ 2*x+2*n+14≤L ∧
              r%2=0 ∧ n%2=0 ∧ (((((x+2)+n)+1)+1)+1)%2=0) ∧
            (u (((x+2)+n)+1)=5 →
              (Q ((((x+2)+n)+1)+1)=4 ∨ Q ((((x+2)+n)+1)+1)=9) ∧
              (Q ((((x+2)+n)+1)+1)=4 →
                (
let a := columnSum a A;
let e := columnSum e E;
let u := u;
let A := A;
let E := E;
let L := L;
let i := ((x+2)+n);
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := (i+1)+1
  let m := j+1
  m<A ∧ m<L ∧ Q j=4 ∧
  carry u m=1 ∧ carry u (L-m)=0 ∧
  carry T m=0 ∧ carry T (L-m)=1 ∧
  carry R m=0 ∧ carry R (L-m)=0 ∧
  (
let q := Q;
let L := L;
let i := m;
let s := nextColumns q L
    let t := nextColumns s (L+1)
    let r := nextColumns t (L+1)
    (q i=5 ∨ q i=6 ∨ q i=7 ∨ q i=9 ∨ q i=14 ∨ q i=15 ∨ q i=16) ∧
    (s i=9 ∨ s i=10 ∨ s i=11 ∨ s i=14) ∧ carry s (i+1)=1 ∧
    (q i=5 ∨ q i=14 → s i=9 ∧ carry s (L+1-(i+1))=1 ∧
      t i=0 ∧ r i=1+carry t (L+1-(i+1)) ∧ carry t (i+1)=0) ∧
    (q i=6 ∨ q i=15 → s i=10 ∧ t i=1+carry s (L+1-(i+1)) ∧
      r i=3+2*carry s (L+1-(i+1))+carry t (L+1-(i+1)) ∧
      carry t (i+1)=0) ∧
    (q i=7 ∨ q i=16 → s i=11 ∧ t i=3+carry s (L+1-(i+1)) ∧
      r i=7+2*carry s (L+1-(i+1))+carry t (L+1-(i+1)) ∧
      carry s (L+1-(i+1))+carry t (L+1-(i+1))≤1 ∧ carry t (i+1)=0) ∧
    (q i=9 → carry q (L-(i+1))=1 ∧ carry q (L-i)=1 ∧
      carry q (i+1)=0 ∧ s i=14 ∧ carry s (L+1-(i+1))=0 ∧
      carry t (L+1-(i+1))=0 ∧ t i=9 ∧ r i=9 ∧ carry t (i+1)=1)
) ∧ (
let u := u;
let L := L;
let m := m;
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-(m+1))
  let theta := carry T (L-(m+1))
  let phi := carry R (L-(m+1))
  ((u m=5 ∧ T m=11 ∧ R m=2 ∧ Q m=5 ∧ eta=0 ∧ theta=0 ∧ phi=1) ∨
    (u m=5 ∧ T m=11 ∧ R m=3 ∧ Q m=6 ∧ eta=0 ∧ theta=1 ∧ phi=0) ∨
    (u m=5 ∧ T m=11 ∧ R m=3 ∧ Q m=7 ∧ eta=0 ∧ theta=1 ∧ phi=1) ∨
    (u m=5 ∧ T m=12 ∧ R m=4 ∧ Q m=9 ∧ eta=1 ∧ theta=0 ∧ phi=1) ∨
    (u m=6 ∧ T m=13 ∧ R m=7 ∧ Q m=14 ∧ eta=0 ∧ theta=1 ∧ phi=0) ∨
    (u m=6 ∧ T m=13 ∧ R m=7 ∧ Q m=15 ∧ eta=0 ∧ theta=1 ∧ phi=1) ∨
    (u m=6 ∧ T m=14 ∧ R m=8 ∧ Q m=16 ∧ eta=1 ∧ theta=0 ∧ phi=0)) ∧
  (u m=5 ∨ u m=6) ∧
  carry u (m+1)=0 ∧ carry T (m+1)=1 ∧ carry R (m+1)=0 ∧
  eta≤1 ∧ theta≤1 ∧ phi≤1
) ∧
  e m=u m+5 ∧ carry e m=0 ∧ carry e (E-m)=1 ∧ carry e (m+1)=1 ∧
  carry a m=1 ∧ a m=u m+9*carry a (A-m) ∧
  carry a (m+1)=carry a (A-m) ∧ carry a (A-m)≤1
))) ∧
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
        (
  ((alternatingPhase 4 r) = 4 ∨ (alternatingPhase 4 r) = 5) ∧
  (columnSum a A) (12+r) = (alternatingPhase 4 r) + 9 * carry (columnSum a A) (A-(12+r)) ∧
  carry (columnSum a A) ((12+r)+1) = carry (columnSum a A) (A-(12+r)) ∧
  (columnSum e E) (12+r) = 9 ∧ carry (columnSum e E) ((12+r)+1) = 0 ∧
  carry (columnSum e E) (E-(12+r)) = 1 ∧ carry (columnSum e E) (E-((12+r)+1)) = 1 ∧
  carry u ((12+r)+1) = 1 ∧ carry u (L-((12+r)+1)) = 0 ∧
  carry (nextColumns u L) ((12+r)+1) = 0 ∧
  carry (nextColumns u L) (L-((12+r)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) ((12+r)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((12+r)+1)) = 1
        ) ∧
        u x=4 ∧
        (∀ j, 13≤j → j<x → u j=9) ∧
        (∀ j, 13≤j → j≤x → (
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u j = 4 ∨ u j = 9) ∧
  carry u (L-(j+1)) = 0 ∧ T j = 9 ∧ carry T (L-(j+1)) = 1 ∧
  R j = 9 ∧ carry R (L-(j+1)) = 1 ∧ Q j = 9 ∧
  carry T (j+1) = 0 ∧ carry R (j+1) = 0 ∧
  ((u j = 4 ∧ carry u (j+1) = 0) ∨
   (u j = 9 ∧ carry u (j+1) = 1))
        )) ∧
        E=A+1 ∧ L=E+1 ∧
        x+1<A ∧ x+1<E ∧ x+1<L ∧
        (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  Q ((x+1)-1)=9 ∧ carry Q (x+1)=1 ∧
  carry Q (L-((x+1)-1))=0 ∧ carry Q (L-(x+1))=0 ∧
  carry s (x+1)=0 ∧ carry s (L+1-(x+1))=1 ∧
  carry z (x+1)=1 ∧ carry z (L+1-(x+1))=0) ∧
        (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  let w := nextColumns z (L+1)
  (Q (x+1)=0 ∨ Q (x+1)=1 ∨ Q (x+1)=2 ∨ Q (x+1)=4 ∨ Q (x+1)=9) ∧
  (Q (x+1)=2 → carry s (L+1-((x+1)+1))=0 ∧ carry z (L+1-((x+1)+1))=0) ∧
  (Q (x+1)=4 → carry s (L+1-((x+1)+1))=1 ∧ carry z (L+1-((x+1)+1))=0) ∧
  (Q (x+1)=9 → carry Q (L-((x+1)+1))=0 ∧ carry s (L+1-((x+1)+1))=1 ∧
    carry z (L+1-((x+1)+1))=0 ∧ s (x+1)=9 ∧ z (x+1)=9 ∧ w (x+1)=9 ∧
    carry Q ((x+1)+1)=1 ∧ carry s ((x+1)+1)=0 ∧ carry z ((x+1)+1)=1)) ∧
        (
        ((((alternatingPhase 4 r) = 4 ∨ (alternatingPhase 4 r) = 5) ∧
  (columnSum a A) (12+r) = (alternatingPhase 4 r) + 9 * carry (columnSum a A) (A-(12+r)) ∧
  carry (columnSum a A) ((12+r)+1) = carry (columnSum a A) (A-(12+r)) ∧
  (columnSum e E) (12+r) = 9 ∧ carry (columnSum e E) ((12+r)+1) = 0 ∧
  carry (columnSum e E) (E-(12+r)) = 1 ∧ carry (columnSum e E) (E-((12+r)+1)) = 1 ∧
  carry u ((12+r)+1) = 1 ∧ carry u (L-((12+r)+1)) = 0 ∧
  carry (nextColumns u L) ((12+r)+1) = 0 ∧
  carry (nextColumns u L) (L-((12+r)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) ((12+r)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((12+r)+1)) = 1) ∧
          (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u x = 4 ∨ u x = 9) ∧
  carry u (L-(x+1)) = 0 ∧ T x = 9 ∧ carry T (L-(x+1)) = 1 ∧
  R x = 9 ∧ carry R (L-(x+1)) = 1 ∧ Q x = 9 ∧
  carry T (x+1) = 0 ∧ carry R (x+1) = 0 ∧
  ((u x = 4 ∧ carry u (x+1) = 0) ∨
   (u x = 9 ∧ carry u (x+1) = 1))) ∧
          ((columnSum e E) ((12+r)+1) = 14 ∧ carry (columnSum e E) (((12+r)+1)+1) = 1 ∧
  carry (columnSum e E) (E-((12+r)+1)) = 1 ∧ carry (columnSum e E) (E-(((12+r)+1)+1)) ≤ 1 ∧
  carry (columnSum a A) ((12+r)+1) ≤ 1 ∧ carry (columnSum a A) (A-((12+r)+1)) ≤ 1 ∧
  carry (columnSum a A) (((12+r)+1)+1) ≤ 1 ∧ carry (columnSum a A) (A-(((12+r)+1)+1)) ≤ 1 ∧
  (((alternatingPhase 4 r) = 4 ∧ (columnSum a A) (12+r) = 4 ∧ (columnSum a A) ((12+r)+1) = 9 ∧
      carry (columnSum a A) ((12+r)+1) = 0 ∧ carry (columnSum a A) (A-(12+r)) = 0 ∧
      carry (columnSum a A) (A-((12+r)+1)) = 1 ∧ carry (columnSum a A) (((12+r)+1)+1) = 0 ∧
      carry (columnSum a A) (A-(((12+r)+1)+1)) = 1 ∧ ((12+r)+1)+1 < A) ∨
   ((alternatingPhase 4 r) = 5 ∧ (columnSum a A) (12+r) = 5 ∧ (columnSum a A) ((12+r)+1) = 9 ∧
      carry (columnSum a A) ((12+r)+1) = 0 ∧ carry (columnSum a A) (A-(12+r)) = 0 ∧
      carry (columnSum a A) (A-((12+r)+1)) = 0 ∧ carry (columnSum a A) (((12+r)+1)+1) = 0 ∧
      carry (columnSum a A) (A-(((12+r)+1)+1)) = 0 ∧ ((12+r)+1)+1 < A) ∨
   ((alternatingPhase 4 r) = 5 ∧ (columnSum a A) ((12+r)+1) = 18 ∧ carry (columnSum a A) (A-((12+r)+1)) = 1 ∧
      carry (columnSum a A) (((12+r)+1)+1) = 1 ∧ (columnSum a A) (12+r) = 5 + 9 * carry (columnSum a A) ((12+r)+1))))) ∧
        (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-((x+1)+1))
  let theta := carry T (L-((x+1)+1))
  let phi := carry R (L-((x+1)+1))
  (u (x+1)=4 ∨ u (x+1)=7 ∨ u (x+1)=8) ∧ carry u ((x+1)+1)=0 ∧
  ((u (x+1)=4 ∧ T (x+1)=9 ∧ R (x+1)=9 ∧ Q (x+1)=9 ∧ eta=1 ∧ theta=1 ∧ phi=1 ∧ carry T ((x+1)+1)=0 ∧ carry R ((x+1)+1)=0) ∨
   (u (x+1)=7 ∧ T (x+1)=14 ∧ R (x+1)=9 ∧ Q (x+1)=9 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=0) ∨
   (u (x+1)=7 ∧ T (x+1)=15 ∧ R (x+1)=10 ∧ Q (x+1)=0 ∧ eta=1 ∧ theta=0 ∧ phi=0 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=7 ∧ T (x+1)=15 ∧ R (x+1)=10 ∧ Q (x+1)=1 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=7 ∧ T (x+1)=15 ∧ R (x+1)=11 ∧ Q (x+1)=2 ∧ eta=1 ∧ theta=1 ∧ phi=0 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=8 ∧ T (x+1)=16 ∧ R (x+1)=12 ∧ Q (x+1)=4 ∧ eta=0 ∧ theta=0 ∧ phi=0 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1) ∨
   (u (x+1)=8 ∧ T (x+1)=17 ∧ R (x+1)=14 ∧ Q (x+1)=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ carry T ((x+1)+1)=1 ∧ carry R ((x+1)+1)=1))) ∧
        ((u (x+1)=4 → (columnSum e E) (x+1)=9 ∧ carry (columnSum e E) (E-(x+1))=0 ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) ((x+1)+1)=1) ∧
  (u (x+1)=7 → ((columnSum e E) (x+1)=2 ∧ carry (columnSum e E) (E-(x+1))=0 ∧ carry (columnSum e E) ((x+1)+1)=0) ∨
    ((columnSum e E) (x+1)=11 ∧ carry (columnSum e E) (E-(x+1))=1 ∧ carry (columnSum e E) ((x+1)+1)=1)) ∧
  (u (x+1)=8 → ((columnSum e E) (x+1)=3 ∧ carry (columnSum e E) (E-(x+1))=0 ∧ carry (columnSum e E) ((x+1)+1)=0) ∨
    ((columnSum e E) (x+1)=12 ∧ carry (columnSum e E) (E-(x+1))=1 ∧ carry (columnSum e E) ((x+1)+1)=1))) ∧
        (let j := (12+r)+1
  let z := j+1
  ((alternatingPhase 4 r)=4 →
    (u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=9 ∧ carry (columnSum a A) (z+1)=0 ∧ carry (columnSum a A) (A-(z+1))=1) ∨
    (u z=7 ∧ (columnSum e E) z=2 ∧ (columnSum a A) z=12 ∧ carry (columnSum a A) (z+1)=1) ∨
    (u z=8 ∧ (columnSum e E) z=3 ∧ (columnSum a A) z=13 ∧ carry (columnSum a A) (z+1)=1)) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) j=9 →
    (u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=0 ∧ carry (columnSum a A) (z+1)=0) ∨
    (u z=7 ∧ (columnSum e E) z=11 ∧ (columnSum a A) z=2 ∧ carry (columnSum a A) (z+1)=0) ∨
    (u z=8 ∧ (columnSum e E) z=12 ∧ (columnSum a A) z=3 ∧ carry (columnSum a A) (z+1)=0)) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) j=18 →
    (carry (columnSum a A) (A-z)=0 ∧
      ((u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=0 ∧ carry (columnSum a A) (z+1)=0) ∨
       (u z=7 ∧ (columnSum e E) z=11 ∧ (columnSum a A) z=2 ∧ carry (columnSum a A) (z+1)=0) ∨
       (u z=8 ∧ (columnSum e E) z=12 ∧ (columnSum a A) z=3 ∧ carry (columnSum a A) (z+1)=0))) ∨
    (carry (columnSum a A) (A-z)=1 ∧
      ((u z=4 ∧ (columnSum e E) z=9 ∧ (columnSum a A) z=9 ∧ carry (columnSum a A) (z+1)=1 ∧ carry (columnSum a A) (A-(z+1))=1) ∨
       (u z=7 ∧ (columnSum e E) z=11 ∧ (columnSum a A) z=11 ∧ carry (columnSum a A) (z+1)=1) ∨
       (u z=8 ∧ (columnSum e E) z=12 ∧ (columnSum a A) z=12 ∧ carry (columnSum a A) (z+1)=1)))))
        ) ∧
        (∀ nextPhase, ¬ ((nextPhase = 4 ∨ nextPhase = 5) ∧
  (columnSum a A) (x+1) = nextPhase + 9 * carry (columnSum a A) (A-(x+1)) ∧
  carry (columnSum a A) ((x+1)+1) = carry (columnSum a A) (A-(x+1)) ∧
  (columnSum e E) (x+1) = 9 ∧ carry (columnSum e E) ((x+1)+1) = 0 ∧
  carry (columnSum e E) (E-(x+1)) = 1 ∧ carry (columnSum e E) (E-((x+1)+1)) = 1 ∧
  carry u ((x+1)+1) = 1 ∧ carry u (L-((x+1)+1)) = 0 ∧
  carry (nextColumns u L) ((x+1)+1) = 0 ∧
  carry (nextColumns u L) (L-((x+1)+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) ((x+1)+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((x+1)+1)) = 1)) ∧
        (Q (x+1)=9 → x+2<A ∧ x+2<E ∧ x+2<L ∧
          (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  Q ((x+2)-1)=9 ∧ carry Q (x+2)=1 ∧
  carry Q (L-((x+2)-1))=0 ∧ carry Q (L-(x+2))=0 ∧
  carry s (x+2)=0 ∧ carry s (L+1-(x+2))=1 ∧
  carry z (x+2)=1 ∧ carry z (L+1-(x+2))=0) ∧
          (let s := nextColumns Q L
  let z := nextColumns s (L+1)
  let w := nextColumns z (L+1)
  (Q (x+2)=0 ∨ Q (x+2)=1 ∨ Q (x+2)=2 ∨ Q (x+2)=4 ∨ Q (x+2)=9) ∧
  (Q (x+2)=2 → carry s (L+1-((x+2)+1))=0 ∧ carry z (L+1-((x+2)+1))=0) ∧
  (Q (x+2)=4 → carry s (L+1-((x+2)+1))=1 ∧ carry z (L+1-((x+2)+1))=0) ∧
  (Q (x+2)=9 → carry Q (L-((x+2)+1))=0 ∧ carry s (L+1-((x+2)+1))=1 ∧
    carry z (L+1-((x+2)+1))=0 ∧ s (x+2)=9 ∧ z (x+2)=9 ∧ w (x+2)=9 ∧
    carry Q ((x+2)+1)=1 ∧ carry s ((x+2)+1)=0 ∧ carry z ((x+2)+1)=1)) ∧
          ((u (x+1)=4 → (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u ((x+1)+1)=9 ∨ u ((x+1)+1)=14 ∨ u ((x+1)+1)=17 ∨ u ((x+1)+1)=18) ∧
    ((u ((x+1)+1)=9 ∧ T ((x+1)+1)=9 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=0) ∨
     (u ((x+1)+1)=14 ∧ T ((x+1)+1)=9 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=0) ∨
     (u ((x+1)+1)=17 ∧ T ((x+1)+1)=14 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=0) ∨
     (u ((x+1)+1)=17 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=0 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=17 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=1 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=17 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=11 ∧ Q ((x+1)+1)=2 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=18 ∧ T ((x+1)+1)=16 ∧ R ((x+1)+1)=12 ∧ Q ((x+1)+1)=4 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=18 ∧ T ((x+1)+1)=17 ∧ R ((x+1)+1)=14 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1))) ∧
    (((u ((x+1)+1)=9 ∧ (columnSum e E) ((x+1)+1)=9 ∧ carry (columnSum e E) (((x+1)+1)+1)=1 ∧ carry (columnSum e E) (E-(((x+1)+1)+1))=0) ∨
   (u ((x+1)+1)=14 ∧ (columnSum e E) ((x+1)+1)=4 ∧ carry (columnSum e E) (((x+1)+1)+1)=0) ∨
   (u ((x+1)+1)=17 ∧ (columnSum e E) ((x+1)+1)=7 ∧ carry (columnSum e E) (((x+1)+1)+1)=0) ∨
   (u ((x+1)+1)=18 ∧ (columnSum e E) ((x+1)+1)=8 ∧ carry (columnSum e E) (((x+1)+1)+1)=0)) ∧
  carry (columnSum e E) (E-((x+1)+1))=0 ∧
  ((alternatingPhase 4 r)=4 → (columnSum a A) ((x+1)+1)=u ((x+1)+1) ∧ carry (columnSum a A) (A-((x+1)+1))=1 ∧ carry (columnSum a A) (((x+1)+1)+1)=u ((x+1)+1)/10 ∧
    (u ((x+1)+1)=9 → carry (columnSum a A) (A-(((x+1)+1)+1))=1)) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) ((x+1)+1)=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1)) ∧
    ((columnSum e E) ((x+1)+1)=9 → carry (columnSum a A) (A-((x+1)+1))=0 → carry (columnSum a A) (A-(((x+1)+1)+1))=0)))) ∧
  (u (x+1)=7 → (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u ((x+1)+1)=7 ∨ u ((x+1)+1)=8) ∧
    ((u ((x+1)+1)=7 ∧ T ((x+1)+1)=14 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=0) ∨
     (u ((x+1)+1)=7 ∧ T ((x+1)+1)=14 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=0 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=7 ∧ T ((x+1)+1)=14 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=1 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=7 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=11 ∧ Q ((x+1)+1)=2 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=7 ∧ T ((x+1)+1)=15 ∧ R ((x+1)+1)=12 ∧ Q ((x+1)+1)=4 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=8 ∧ T ((x+1)+1)=16 ∧ R ((x+1)+1)=14 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1))) ∧
    ((columnSum e E) ((x+1)+1)+2=u ((x+1)+1) ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) (((x+1)+1)+1)=0 ∧
  ((alternatingPhase 4 r)=4 → (columnSum a A) ((x+1)+1)+3=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1))) ∧
  ((alternatingPhase 4 r)=5 → (columnSum a A) ((x+1)+1)+2=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1))))) ∧
  (u (x+1)=8 → (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u ((x+1)+1)=9 ∨ u ((x+1)+1)=12 ∨ u ((x+1)+1)=13) ∧
    ((u ((x+1)+1)=9 ∧ T ((x+1)+1)=9 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=0 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=12 ∧ T ((x+1)+1)=4 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=0 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=12 ∧ T ((x+1)+1)=4 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=1 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=12 ∧ T ((x+1)+1)=4 ∧ R ((x+1)+1)=10 ∧ Q ((x+1)+1)=2 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=12 ∧ T ((x+1)+1)=5 ∧ R ((x+1)+1)=11 ∧ Q ((x+1)+1)=4 ∧ carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1) ∨
     (u ((x+1)+1)=13 ∧ T ((x+1)+1)=6 ∧ R ((x+1)+1)=14 ∧ Q ((x+1)+1)=9 ∧ carry u (L-(((x+1)+1)+1))=0 ∧ carry T (L-(((x+1)+1)+1))=1 ∧ carry R (L-(((x+1)+1)+1))=0 ∧ carry u (((x+1)+1)+1)=1 ∧ carry T (((x+1)+1)+1)=0 ∧ carry R (((x+1)+1)+1)=1))) ∧
    (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  ((u ((x+1)+1)=9 ∧ (columnSum e E) ((x+1)+1)=6 ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) (((x+1)+1)+1)=0) ∨
   (u ((x+1)+1)=12 ∧ (columnSum e E) ((x+1)+1)=9 ∧ carry (columnSum e E) (E-((x+1)+1))=0 ∧ carry (columnSum e E) (E-(((x+1)+1)+1))=0 ∧ carry (columnSum e E) (((x+1)+1)+1)=0) ∨
   (u ((x+1)+1)=13 ∧ (columnSum e E) ((x+1)+1)=9 ∧ carry (columnSum e E) (E-((x+1)+1))=1 ∧ carry (columnSum e E) (E-(((x+1)+1)+1))=1 ∧ carry (columnSum e E) (((x+1)+1)+1)=0)) ∧
  ((alternatingPhase 4 r)=4 → (columnSum a A) ((x+1)+1)+4=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1))) ∧
  ((alternatingPhase 4 r)=5 → u ((x+1)+1)=9 ∧ T ((x+1)+1)=9 ∧ R ((x+1)+1)=9 ∧ Q ((x+1)+1)=0 ∧
    carry u (L-(((x+1)+1)+1))=1 ∧ carry T (L-(((x+1)+1)+1))=0 ∧ carry R (L-(((x+1)+1)+1))=1 ∧
    carry u (((x+1)+1)+1)=0 ∧ carry T (((x+1)+1)+1)=1 ∧ carry R (((x+1)+1)+1)=1 ∧
    (columnSum e E) ((x+1)+1)=6 ∧ (columnSum a A) ((x+1)+1)+3=(columnSum e E) ((x+1)+1)+9*carry (columnSum a A) (A-((x+1)+1)) ∧ carry (columnSum a A) (((x+1)+1)+1)=carry (columnSum a A) (A-((x+1)+1))))))) ∧
        (Q (x+1)=9 → x+2<A/2 ∧ 34≤L) ∧
        (Q (x+1)=9 → ∀ nextPhase, ¬ (let a := columnSum a A
          let e := columnSum e E
          let i := x+2
          let k := nextPhase
  (k = 4 ∨ k = 5) ∧
  a i = k + 9 * carry a (A-i) ∧
  carry a (i+1) = carry a (A-i) ∧
  e i = 9 ∧ carry e (i+1) = 0 ∧
  carry e (E-i) = 1 ∧ carry e (E-(i+1)) = 1 ∧
  carry u (i+1) = 1 ∧ carry u (L-(i+1)) = 0 ∧
  carry (nextColumns u L) (i+1) = 0 ∧
  carry (nextColumns u L) (L-(i+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1)) = 1)) ∧
        (Q (x+1)=9 → u (x+2)=13 →
          u (x+1)=8 ∧ alternatingPhase 4 r=4 ∧
          A=F+1 ∧
          carry (columnSum f F) F=1 ∧
          carry (columnSum a A) A=1 ∧
          carry (columnSum e E) E=1 ∧
          (∀ j, j<A → nextColumns (columnSum f F) F j=columnSum a A j) ∧
          (∀ j, j<E → nextColumns (columnSum a A) A j=columnSum e E j) ∧
          (∀ j, j<L → nextColumns (columnSum e E) E j=u j) ∧
          (
let a := (columnSum a A);
let e := (columnSum e E);
let u := u;
let A := A;
let E := E;
let L := L;
let i := (x+2);
let k := 5;
  let Q := nextColumns (nextColumns (nextColumns u L) L) L;
  (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := i;
let k := k;
  (
let a := a;
let e := e;
let A := A;
let E := E;
let i := i;
let k := k;
  (k=4 ∨ k=5) ∧
  a i=k+9*carry a (A-i) ∧ carry a (i+1)=carry a (A-i) ∧
  e i=9 ∧ carry e (i+1)=0 ∧
  carry e (E-i)=1 ∧ carry e (E-(i+1))=1
) ∧
  carry u (i+1)=1 ∧ carry u (L-(i+1))=0 ∧
  carry (nextColumns u L) (i+1)=0 ∧
  carry (nextColumns u L) (L-(i+1))=1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1)=1 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1))=0
) ∧ (
let q := Q;
let L := L;
let i := i;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ Q i=9

) ∧
          ∃ n, n<A/2-(x+2) ∧
            (
let a := (columnSum a A);
let e := (columnSum e E);
let u := u;
let A := A;
let E := E;
let L := L;
let i := ((x+2)+n);
let k := (P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 n);
  let Q := nextColumns (nextColumns (nextColumns u L) L) L;
  (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := i;
let k := k;
  (
let a := a;
let e := e;
let A := A;
let E := E;
let i := i;
let k := k;
  (k=4 ∨ k=5) ∧
  a i=k+9*carry a (A-i) ∧ carry a (i+1)=carry a (A-i) ∧
  e i=9 ∧ carry e (i+1)=0 ∧
  carry e (E-i)=1 ∧ carry e (E-(i+1))=1
) ∧
  carry u (i+1)=1 ∧ carry u (L-(i+1))=0 ∧
  carry (nextColumns u L) (i+1)=0 ∧
  carry (nextColumns u L) (L-(i+1))=1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1)=1 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1))=0
) ∧ (
let q := Q;
let L := L;
let i := i;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ Q i=9

) ∧
            (u (((x+2)+n)+1)=4 ∨ u (((x+2)+n)+1)=5) ∧
            (∀ j, j<n → u (((x+2)+j)+1)=9) ∧
            (∀ j, j≤n → (
let a := (columnSum a A);
let e := (columnSum e E);
let u := u;
let A := A;
let E := E;
let L := L;
let i := ((x+2)+j);
let k := (P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 j);
  let Q := nextColumns (nextColumns (nextColumns u L) L) L;
  (
let u := u;
let L := L;
let j := (i+1);
  let T := nextColumns u L;
  let R := nextColumns T L;
  let Q := nextColumns R L;
  carry u (L-(j+1))≤1 ∧ carry T (L-(j+1))≤1 ∧
  carry R (L-(j+1))≤1 ∧
  (u j=4 ∨ u j=5 ∨ u j=9) ∧
  ((u j=4 ∧ T j=9 ∧ R j=9 ∧ Q j=9 ∧ carry u (L-(j+1))=0 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=0 ∧ carry u (j+1)=0 ∧ carry T (j+1)=0 ∧ carry R (j+1)=1) ∨
   (u j=4 ∧ T j=10 ∧ R j=0 ∧ Q j=1 ∧ carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=0 ∧ carry R (L-(j+1))=0 ∧ carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
   (u j=4 ∧ T j=10 ∧ R j=0 ∧ Q j=2 ∧ carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=0 ∧ carry R (L-(j+1))=1 ∧ carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
   (u j=4 ∧ T j=10 ∧ R j=1 ∧ Q j=4 ∧ carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=1 ∧ carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
   (u j=5 ∧ T j=12 ∧ R j=4 ∧ Q j=9 ∧ carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=0 ∧ carry R (L-(j+1))=0 ∧ carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
   (u j=9 ∧ T j=9 ∧ R j=9 ∧ Q j=9 ∧ carry u (L-(j+1))=0 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=0 ∧ carry u (j+1)=1 ∧ carry T (j+1)=0 ∧ carry R (j+1)=1))
) ∧
  (
let q := Q;
let L := L;
let i := (i+1);
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ (
let q := Q;
let L := L;
let i := (i+1);
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  let w := nextColumns z (L+1);
  (q i=0 ∨ q i=1 ∨ q i=2 ∨ q i=4 ∨ q i=9) ∧
  (q i=2 → carry s (L+1-(i+1))=0 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=4 → carry s (L+1-(i+1))=1 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=9 → carry q (L-(i+1))=0 ∧ carry s (L+1-(i+1))=1 ∧
    carry z (L+1-(i+1))=0 ∧ s i=9 ∧ z i=9 ∧ w i=9 ∧
    carry q (i+1)=1 ∧ carry s (i+1)=0 ∧ carry z (i+1)=1)
) ∧
  9≤e (i+1) ∧ e (i+1)≤k+10 ∧
  (u (i+1)=4 → (
let a := a;
let e := e;
let A := A;
let E := E;
let i := i;
let k := k;
  e (i+1) = 14 ∧ carry e ((i+1)+1) = 1 ∧
  carry e (E-(i+1)) = 1 ∧ carry e (E-((i+1)+1)) ≤ 1 ∧
  carry a (i+1) ≤ 1 ∧ carry a (A-(i+1)) ≤ 1 ∧
  carry a ((i+1)+1) ≤ 1 ∧ carry a (A-((i+1)+1)) ≤ 1 ∧
  ((k = 4 ∧ a i = 4 ∧ a (i+1) = 9 ∧
      carry a (i+1) = 0 ∧ carry a (A-i) = 0 ∧
      carry a (A-(i+1)) = 1 ∧ carry a ((i+1)+1) = 0 ∧
      carry a (A-((i+1)+1)) = 1 ∧ (i+1)+1 < A) ∨
   (k = 5 ∧ a i = 5 ∧ a (i+1) = 9 ∧
      carry a (i+1) = 0 ∧ carry a (A-i) = 0 ∧
      carry a (A-(i+1)) = 0 ∧ carry a ((i+1)+1) = 0 ∧
      carry a (A-((i+1)+1)) = 0 ∧ (i+1)+1 < A) ∨
   (k = 5 ∧ a (i+1) = 18 ∧ carry a (A-(i+1)) = 1 ∧
      carry a ((i+1)+1) = 1 ∧ a i = 5 + 9 * carry a (i+1)))
)) ∧
  (u (i+1)=5 → (
let a := a;
let e := e;
let A := A;
let E := E;
let i := i;
let k := k;
  k=5 ∧ a i=5 ∧ carry a (i+1)=0 ∧ carry a (A-i)=0 ∧
  a (i+1)=9 ∧ carry a (A-(i+1))=1 ∧
  carry a ((i+1)+1)=0 ∧ carry a (A-((i+1)+1))=1 ∧
  e (i+1)=15 ∧ carry e ((i+1)+1)=1 ∧ carry e (E-(i+1))=1
)) ∧
  (u (i+1)=9 → (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := (i+1);
let k := (9-k);
  let Q := nextColumns (nextColumns (nextColumns u L) L) L;
  (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := i;
let k := k;
  (
let a := a;
let e := e;
let A := A;
let E := E;
let i := i;
let k := k;
  (k=4 ∨ k=5) ∧
  a i=k+9*carry a (A-i) ∧ carry a (i+1)=carry a (A-i) ∧
  e i=9 ∧ carry e (i+1)=0 ∧
  carry e (E-i)=1 ∧ carry e (E-(i+1))=1
) ∧
  carry u (i+1)=1 ∧ carry u (L-(i+1))=0 ∧
  carry (nextColumns u L) (i+1)=0 ∧
  carry (nextColumns u L) (L-(i+1))=1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1)=1 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1))=0
) ∧ (
let q := Q;
let L := L;
let i := i;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ Q i=9

))
)) ∧
            ((((x+2)+n)+1<A/2) ∨
              (((x+2)+n)+1=A/2 ∧
                (
let f := (columnSum f F);
let a := (columnSum a A);
let e := (columnSum e E);
let u := u;
let F := F;
let A := A;
let E := E;
let L := L;
let i := ((x+2)+n);
let k := (P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 n);
  let T := nextColumns u L;
  let R := nextColumns T L;
  let Q := nextColumns R L;
  F=2*(i+1) ∧ A=2*(i+1)+1 ∧ E=2*(i+1)+2 ∧ L=2*(i+1)+3 ∧
  k=5 ∧ a i=14 ∧ a (i+1)=18 ∧ e (i+1)=14 ∧ e ((i+1)+1)=14 ∧
  u (i+1)=4 ∧ T (i+1)=10 ∧ R (i+1)=0 ∧ Q (i+1)=1 ∧
  u ((i+1)+1)=10 ∧ T ((i+1)+1)=0 ∧ R ((i+1)+1)=2 ∧ Q ((i+1)+1)=4 ∧
  carry u ((i+1)+1)=0 ∧ carry u (L-((i+1)+1))=1 ∧
  carry T ((i+1)+1)=1 ∧ carry T (L-((i+1)+1))=0 ∧
  carry R ((i+1)+1)=0 ∧ carry R (L-((i+1)+1))=0 ∧
  ((f i=9 ∧ f (i+1)=9 ∧ f (i-1)=5 ∧ carry f i=0 ∧ carry f (i+1)=0) ∨
   (f i=18 ∧ f (i+1)=18 ∧ f (i-1)=5 ∧ carry f i=0 ∧ carry f (i+1)=1) ∨
   (f i=18 ∧ f (i+1)=18 ∧ f (i-1)=14 ∧ carry f i=1 ∧ carry f (i+1)=1))
))) ∧
            (u (((x+2)+n)+1)=5 →
              (
let a := (columnSum a A);
let e := (columnSum e E);
let u := u;
let A := A;
let E := E;
let L := L;
let i := ((x+2)+n);
  let T := nextColumns u L;
  let R := nextColumns T L;
  let Q := nextColumns R L;
  let j := (i+1)+1;
  let eta := carry u (L-(j+1));
  let theta := carry T (L-(j+1));
  let phi := carry R (L-(j+1));
  a j=14 ∧ e j=4 ∧ u j=10 ∧
  carry a j=0 ∧ carry a (A-j)=1 ∧ carry a (j+1)=1 ∧ carry e (j+1)=0 ∧ carry e (E-j)=0 ∧
  (
let q := Q;
let L := L;
let i := j;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ (
let q := Q;
let L := L;
let i := j;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  let w := nextColumns z (L+1);
  (q i=0 ∨ q i=1 ∨ q i=2 ∨ q i=4 ∨ q i=9) ∧
  (q i=2 → carry s (L+1-(i+1))=0 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=4 → carry s (L+1-(i+1))=1 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=9 → carry q (L-(i+1))=0 ∧ carry s (L+1-(i+1))=1 ∧
    carry z (L+1-(i+1))=0 ∧ s i=9 ∧ z i=9 ∧ w i=9 ∧
    carry q (i+1)=1 ∧ carry s (i+1)=0 ∧ carry z (i+1)=1)
) ∧
  (Q j=2 ∨ Q j=4 ∨ Q j=9) ∧
  carry u (j+1)=1 ∧ carry T (j+1)=0 ∧ carry R (j+1)=0 ∧
  ((eta=0 ∧ T j=0 ∧ phi=0 ∧ R j=1+theta ∧
      Q j=2+2*theta ∧ (Q j=2 ∨ Q j=4)) ∨
   (eta=1 ∧ theta=1 ∧ phi=1 ∧ T j=1 ∧ R j=4 ∧ Q j=9))
)) ∧
            (u (((x+2)+n)+1)=5 →
              Q ((((x+2)+n)+1)+1)=9 →
              (
let a := (columnSum a A);
let e := (columnSum e E);
let u := u;
let A := A;
let E := E;
let L := L;
let i := ((x+2)+n);
  let T := nextColumns u L;
  let R := nextColumns T L;
  let Q := nextColumns R L;
  let m := ((i+1)+1)+1;
  m<A/2 ∧ u m=14 ∧ T m=9 ∧ R m=9 ∧ Q m=9 ∧
  (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := m;
let k := 4;
  (k = 4 ∨ k = 5) ∧
  a i = k + 9 * carry a (A-i) ∧
  carry a (i+1) = carry a (A-i) ∧
  e i = 9 ∧ carry e (i+1) = 0 ∧
  carry e (E-i) = 1 ∧ carry e (E-(i+1)) = 1 ∧
  carry u (i+1) = 1 ∧ carry u (L-(i+1)) = 0 ∧
  carry (nextColumns u L) (i+1) = 0 ∧
  carry (nextColumns u L) (L-(i+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1)) = 1
) ∧
  (
let q := Q;
let L := L;
let i := m;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ (
let q := Q;
let L := L;
let i := m;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  let w := nextColumns z (L+1);
  (q i=0 ∨ q i=1 ∨ q i=2 ∨ q i=4 ∨ q i=9) ∧
  (q i=2 → carry s (L+1-(i+1))=0 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=4 → carry s (L+1-(i+1))=1 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=9 → carry q (L-(i+1))=0 ∧ carry s (L+1-(i+1))=1 ∧
    carry z (L+1-(i+1))=0 ∧ s i=9 ∧ z i=9 ∧ w i=9 ∧
    carry q (i+1)=1 ∧ carry s (i+1)=0 ∧ carry z (i+1)=1)
)
)) ∧
            (u (((x+2)+n)+1)=5 →
              Q ((((x+2)+n)+1)+1)=9 →
              40+2*r+2*n≤L ∧ 2*x+2*n+14≤L ∧
              r%2=0 ∧ n%2=0 ∧ (((((x+2)+n)+1)+1)+1)%2=0) ∧
            (u (((x+2)+n)+1)=5 →
              (Q ((((x+2)+n)+1)+1)=4 ∨ Q ((((x+2)+n)+1)+1)=9) ∧
              (Q ((((x+2)+n)+1)+1)=4 →
                (
let a := columnSum a A;
let e := columnSum e E;
let u := u;
let A := A;
let E := E;
let L := L;
let i := ((x+2)+n);
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := (i+1)+1
  let m := j+1
  m<A ∧ m<L ∧ Q j=4 ∧
  carry u m=1 ∧ carry u (L-m)=0 ∧
  carry T m=0 ∧ carry T (L-m)=1 ∧
  carry R m=0 ∧ carry R (L-m)=0 ∧
  (
let q := Q;
let L := L;
let i := m;
let s := nextColumns q L
    let t := nextColumns s (L+1)
    let r := nextColumns t (L+1)
    (q i=5 ∨ q i=6 ∨ q i=7 ∨ q i=9 ∨ q i=14 ∨ q i=15 ∨ q i=16) ∧
    (s i=9 ∨ s i=10 ∨ s i=11 ∨ s i=14) ∧ carry s (i+1)=1 ∧
    (q i=5 ∨ q i=14 → s i=9 ∧ carry s (L+1-(i+1))=1 ∧
      t i=0 ∧ r i=1+carry t (L+1-(i+1)) ∧ carry t (i+1)=0) ∧
    (q i=6 ∨ q i=15 → s i=10 ∧ t i=1+carry s (L+1-(i+1)) ∧
      r i=3+2*carry s (L+1-(i+1))+carry t (L+1-(i+1)) ∧
      carry t (i+1)=0) ∧
    (q i=7 ∨ q i=16 → s i=11 ∧ t i=3+carry s (L+1-(i+1)) ∧
      r i=7+2*carry s (L+1-(i+1))+carry t (L+1-(i+1)) ∧
      carry s (L+1-(i+1))+carry t (L+1-(i+1))≤1 ∧ carry t (i+1)=0) ∧
    (q i=9 → carry q (L-(i+1))=1 ∧ carry q (L-i)=1 ∧
      carry q (i+1)=0 ∧ s i=14 ∧ carry s (L+1-(i+1))=0 ∧
      carry t (L+1-(i+1))=0 ∧ t i=9 ∧ r i=9 ∧ carry t (i+1)=1)
) ∧ (
let u := u;
let L := L;
let m := m;
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-(m+1))
  let theta := carry T (L-(m+1))
  let phi := carry R (L-(m+1))
  ((u m=5 ∧ T m=11 ∧ R m=2 ∧ Q m=5 ∧ eta=0 ∧ theta=0 ∧ phi=1) ∨
    (u m=5 ∧ T m=11 ∧ R m=3 ∧ Q m=6 ∧ eta=0 ∧ theta=1 ∧ phi=0) ∨
    (u m=5 ∧ T m=11 ∧ R m=3 ∧ Q m=7 ∧ eta=0 ∧ theta=1 ∧ phi=1) ∨
    (u m=5 ∧ T m=12 ∧ R m=4 ∧ Q m=9 ∧ eta=1 ∧ theta=0 ∧ phi=1) ∨
    (u m=6 ∧ T m=13 ∧ R m=7 ∧ Q m=14 ∧ eta=0 ∧ theta=1 ∧ phi=0) ∨
    (u m=6 ∧ T m=13 ∧ R m=7 ∧ Q m=15 ∧ eta=0 ∧ theta=1 ∧ phi=1) ∨
    (u m=6 ∧ T m=14 ∧ R m=8 ∧ Q m=16 ∧ eta=1 ∧ theta=0 ∧ phi=0)) ∧
  (u m=5 ∨ u m=6) ∧
  carry u (m+1)=0 ∧ carry T (m+1)=1 ∧ carry R (m+1)=0 ∧
  eta≤1 ∧ theta≤1 ∧ phi≤1
) ∧
  e m=u m+5 ∧ carry e m=0 ∧ carry e (E-m)=1 ∧ carry e (m+1)=1 ∧
  carry a m=1 ∧ a m=u m+9*carry a (A-m) ∧
  carry a (m+1)=carry a (A-m) ∧ carry a (A-m)≤1
))) ∧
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
                    (∀ p, k≤p → p<selected → Q p=9)) → k<selected ∧ (∃ pairCount, (let pairedPrevious := k+2*pairCount;
                    let pairedStop := pairedPrevious+1;
                    ((columnSum e E) (pairedPrevious)=8+9*carry (columnSum e E) (E-(pairedPrevious)) ∧ carry (columnSum e E) ((pairedPrevious)+1)=carry (columnSum e E) (E-(pairedPrevious)) ∧
  carry u ((pairedPrevious)+1)=0 ∧ carry u (L-((pairedPrevious)+1))=1 ∧
  carry (nextColumns u L) ((pairedPrevious)+1)=1 ∧
  carry (nextColumns u L) (L-((pairedPrevious)+1))=0 ∧
  carry (nextColumns (nextColumns u L) L) ((pairedPrevious)+1)=0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((pairedPrevious)+1))=1) ∧
                    pairedStop≤selected ∧ pairedStop+1<E ∧ u pairedStop≠9 ∧
                    (∀ pairedIndex, pairedIndex<pairCount → (((columnSum e E) (k+2*pairedIndex)=8+9*carry (columnSum e E) (E-(k+2*pairedIndex)) ∧ carry (columnSum e E) ((k+2*pairedIndex)+1)=carry (columnSum e E) (E-(k+2*pairedIndex)) ∧
  carry u ((k+2*pairedIndex)+1)=0 ∧ carry u (L-((k+2*pairedIndex)+1))=1 ∧
  carry (nextColumns u L) ((k+2*pairedIndex)+1)=1 ∧
  carry (nextColumns u L) (L-((k+2*pairedIndex)+1))=0 ∧
  carry (nextColumns (nextColumns u L) L) ((k+2*pairedIndex)+1)=0 ∧
  carry (nextColumns (nextColumns u L) L) (L-((k+2*pairedIndex)+1))=1) ∧ (k+2*pairedIndex)+2<E ∧ (k+2*pairedIndex)+2<selected ∧ (let pairedLeft := (k+2*pairedIndex)+1;
    let pairedRight := pairedLeft+1;
    (    let pairedProfileT := nextColumns u L;
    let pairedProfileR := nextColumns pairedProfileT L;
    let pairedProfileQ := nextColumns pairedProfileR L;
    u pairedLeft=9 ∧ pairedProfileT pairedLeft=9 ∧ pairedProfileR pairedLeft=9 ∧ pairedProfileQ pairedLeft=9 ∧
    carry u (L-(pairedLeft+1))=1 ∧ carry pairedProfileT (L-(pairedLeft+1))=0 ∧ carry pairedProfileR (L-(pairedLeft+1))=1 ∧
    carry u (pairedLeft+1)=0 ∧ carry pairedProfileT (pairedLeft+1)=1 ∧ carry pairedProfileR (pairedLeft+1)=0) ∧
    (    carry (columnSum e E) (E-(k+2*pairedIndex))≤1 ∧ carry (columnSum e E) (E-pairedLeft)≤1 ∧
    carry (columnSum e E) (E-(pairedLeft+1))≤1 ∧ carry (columnSum e E) (pairedLeft+1)≤1 ∧
    (columnSum e E) pairedLeft+carry (columnSum e E) (E-pairedLeft)=1+10*carry (columnSum e E) (pairedLeft+1) ∧
    (columnSum e E) pairedLeft=1+9*carry (columnSum e E) (E-pairedLeft) ∧ carry (columnSum e E) (pairedLeft+1)=carry (columnSum e E) (E-pairedLeft) ∧
    (((columnSum e E) pairedLeft=1 ∧ carry (columnSum e E) (E-pairedLeft)=0 ∧ carry (columnSum e E) (pairedLeft+1)=0) ∨
      ((columnSum e E) pairedLeft=10 ∧ carry (columnSum e E) (E-pairedLeft)=1 ∧ carry (columnSum e E) (pairedLeft+1)=1))) ∧
    (    (    let pairedProfileT := nextColumns u L;
    let pairedProfileR := nextColumns pairedProfileT L;
    let pairedProfileQ := nextColumns pairedProfileR L;
    u pairedRight=9 ∧ pairedProfileT pairedRight=9 ∧ pairedProfileR pairedRight=9 ∧ pairedProfileQ pairedRight=9 ∧
    carry u (L-(pairedRight+1))=1 ∧ carry pairedProfileT (L-(pairedRight+1))=0 ∧ carry pairedProfileR (L-(pairedRight+1))=1 ∧
    carry u (pairedRight+1)=0 ∧ carry pairedProfileT (pairedRight+1)=1 ∧ carry pairedProfileR (pairedRight+1)=0) ∧
    carry (columnSum e E) (E-(pairedRight-1))≤1 ∧ carry (columnSum e E) (E-pairedRight)≤1 ∧
    carry (columnSum e E) (E-(pairedRight+1))≤1 ∧ carry (columnSum e E) (pairedRight+1)≤1 ∧
    u pairedRight+carry (columnSum e E) (E-(pairedRight-1))=output (columnSum e E) pairedRight+1+carry (columnSum e E) (E-pairedRight) ∧
    (columnSum e E) pairedRight+carry (columnSum e E) (E-pairedRight)=8+10*carry (columnSum e E) (pairedRight+1) ∧
    (columnSum e E) pairedRight=8+9*carry (columnSum e E) (E-pairedRight) ∧ carry (columnSum e E) (pairedRight+1)=carry (columnSum e E) (E-pairedRight) ∧
    (((columnSum e E) pairedRight=8 ∧ carry (columnSum e E) (E-pairedRight)=0 ∧ carry (columnSum e E) (pairedRight+1)=0) ∨
      ((columnSum e E) pairedRight=17 ∧ carry (columnSum e E) (E-pairedRight)=1 ∧ carry (columnSum e E) (pairedRight+1)=1)))))) ∧
                    (∀ pairedColumn, k<pairedColumn → pairedColumn<pairedStop → (let pairedPointT := nextColumns u L;
  let pairedPointR := nextColumns pairedPointT L;
  let pairedPointQ := nextColumns pairedPointR L;
  u (pairedColumn)=9 ∧ pairedPointT (pairedColumn)=9 ∧ pairedPointR (pairedColumn)=9 ∧ pairedPointQ (pairedColumn)=9 ∧
  carry u (L-((pairedColumn)+1))=1 ∧ carry pairedPointT (L-((pairedColumn)+1))=0 ∧
  carry pairedPointR (L-((pairedColumn)+1))=1 ∧
  carry u ((pairedColumn)+1)=0 ∧ carry pairedPointT ((pairedColumn)+1)=1 ∧ carry pairedPointR ((pairedColumn)+1)=0)) ∧
                    ((pairedStop<selected ∧ nextColumns (nextColumns (nextColumns u L) L) L pairedStop=9) ∨
                      (pairedStop=selected ∧ (nextColumns (nextColumns (nextColumns u L) L) L pairedStop=10 ∨ nextColumns (nextColumns (nextColumns u L) L) L pairedStop=11 ∨ nextColumns (nextColumns (nextColumns u L) L) L pairedStop=14)))) ∧ (let terminalStop := k+2*pairCount+1;
let terminalT := nextColumns u L;
let terminalR := nextColumns terminalT L;
let terminalQ := nextColumns terminalR L;
12≤u terminalStop ∧ u terminalStop≤14 ∧
(((u terminalStop)=9 ∧ (terminalT terminalStop)=9 ∧ (terminalR terminalStop)=9 ∧ (terminalQ terminalStop)=9 ∧ (carry u (L-(terminalStop+1)))=1 ∧ (carry terminalT (L-(terminalStop+1)))=0 ∧ (carry terminalR (L-(terminalStop+1)))=1 ∧ (carry u (terminalStop+1))=0 ∧ (carry terminalT (terminalStop+1))=1 ∧ (carry terminalR (terminalStop+1))=0) ∨
  ((u terminalStop)=12 ∧ (terminalT terminalStop)=4 ∧ (terminalR terminalStop)=9 ∧ (terminalQ terminalStop)=9 ∧ (carry u (L-(terminalStop+1)))=0 ∧ (carry terminalT (L-(terminalStop+1)))=0 ∧ (carry terminalR (L-(terminalStop+1)))=1 ∧ (carry u (terminalStop+1))=1 ∧ (carry terminalT (terminalStop+1))=0 ∧ (carry terminalR (terminalStop+1))=0) ∨
  ((u terminalStop)=13 ∧ (terminalT terminalStop)=6 ∧ (terminalR terminalStop)=14 ∧ (terminalQ terminalStop)=9 ∧ (carry u (L-(terminalStop+1)))=0 ∧ (carry terminalT (L-(terminalStop+1)))=1 ∧ (carry terminalR (L-(terminalStop+1)))=1 ∧ (carry u (terminalStop+1))=1 ∧ (carry terminalT (terminalStop+1))=0 ∧ (carry terminalR (terminalStop+1))=1) ∨
  ((u terminalStop)=13 ∧ (terminalT terminalStop)=7 ∧ (terminalR terminalStop)=15 ∧ (terminalQ terminalStop)=10 ∧ (carry u (L-(terminalStop+1)))=1 ∧ (carry terminalT (L-(terminalStop+1)))=0 ∧ (carry terminalR (L-(terminalStop+1)))=0 ∧ (carry u (terminalStop+1))=1 ∧ (carry terminalT (terminalStop+1))=0 ∧ (carry terminalR (terminalStop+1))=1) ∨
  ((u terminalStop)=13 ∧ (terminalT terminalStop)=7 ∧ (terminalR terminalStop)=15 ∧ (terminalQ terminalStop)=11 ∧ (carry u (L-(terminalStop+1)))=1 ∧ (carry terminalT (L-(terminalStop+1)))=0 ∧ (carry terminalR (L-(terminalStop+1)))=1 ∧ (carry u (terminalStop+1))=1 ∧ (carry terminalT (terminalStop+1))=0 ∧ (carry terminalR (terminalStop+1))=1) ∨
  ((u terminalStop)=14 ∧ (terminalT terminalStop)=8 ∧ (terminalR terminalStop)=17 ∧ (terminalQ terminalStop)=14 ∧ (carry u (L-(terminalStop+1)))=0 ∧ (carry terminalT (L-(terminalStop+1)))=0 ∧ (carry terminalR (L-(terminalStop+1)))=0 ∧ (carry u (terminalStop+1))=1 ∧ (carry terminalT (terminalStop+1))=0 ∧ (carry terminalR (terminalStop+1))=1) ∨
  ((u terminalStop)=14 ∧ (terminalT terminalStop)=9 ∧ (terminalR terminalStop)=9 ∧ (terminalQ terminalStop)=9 ∧ (carry u (L-(terminalStop+1)))=1 ∧ (carry terminalT (L-(terminalStop+1)))=0 ∧ (carry terminalR (L-(terminalStop+1)))=1 ∧ (carry u (terminalStop+1))=1 ∧ (carry terminalT (terminalStop+1))=1 ∧ (carry terminalR (terminalStop+1))=0)) ∧
((terminalStop<selected ∧ (((u terminalStop)=12 ∧ (terminalT terminalStop)=4 ∧ (terminalR terminalStop)=9 ∧ (terminalQ terminalStop)=9 ∧ (carry u (L-(terminalStop+1)))=0 ∧ (carry terminalT (L-(terminalStop+1)))=0 ∧ (carry terminalR (L-(terminalStop+1)))=1 ∧ (carry u (terminalStop+1))=1 ∧ (carry terminalT (terminalStop+1))=0 ∧ (carry terminalR (terminalStop+1))=0) ∨
  ((u terminalStop)=13 ∧ (terminalT terminalStop)=6 ∧ (terminalR terminalStop)=14 ∧ (terminalQ terminalStop)=9 ∧ (carry u (L-(terminalStop+1)))=0 ∧ (carry terminalT (L-(terminalStop+1)))=1 ∧ (carry terminalR (L-(terminalStop+1)))=1 ∧ (carry u (terminalStop+1))=1 ∧ (carry terminalT (terminalStop+1))=0 ∧ (carry terminalR (terminalStop+1))=1) ∨
  ((u terminalStop)=14 ∧ (terminalT terminalStop)=9 ∧ (terminalR terminalStop)=9 ∧ (terminalQ terminalStop)=9 ∧ (carry u (L-(terminalStop+1)))=1 ∧ (carry terminalT (L-(terminalStop+1)))=0 ∧ (carry terminalR (L-(terminalStop+1)))=1 ∧ (carry u (terminalStop+1))=1 ∧ (carry terminalT (terminalStop+1))=1 ∧ (carry terminalR (terminalStop+1))=0))) ∨
 (terminalStop=selected ∧ (((u terminalStop)=13 ∧ (terminalT terminalStop)=7 ∧ (terminalR terminalStop)=15 ∧ (terminalQ terminalStop)=10 ∧ (carry u (L-(terminalStop+1)))=1 ∧ (carry terminalT (L-(terminalStop+1)))=0 ∧ (carry terminalR (L-(terminalStop+1)))=0 ∧ (carry u (terminalStop+1))=1 ∧ (carry terminalT (terminalStop+1))=0 ∧ (carry terminalR (terminalStop+1))=1) ∨
  ((u terminalStop)=13 ∧ (terminalT terminalStop)=7 ∧ (terminalR terminalStop)=15 ∧ (terminalQ terminalStop)=11 ∧ (carry u (L-(terminalStop+1)))=1 ∧ (carry terminalT (L-(terminalStop+1)))=0 ∧ (carry terminalR (L-(terminalStop+1)))=1 ∧ (carry u (terminalStop+1))=1 ∧ (carry terminalT (terminalStop+1))=0 ∧ (carry terminalR (terminalStop+1))=1) ∨
  ((u terminalStop)=14 ∧ (terminalT terminalStop)=8 ∧ (terminalR terminalStop)=17 ∧ (terminalQ terminalStop)=14 ∧ (carry u (L-(terminalStop+1)))=0 ∧ (carry terminalT (L-(terminalStop+1)))=0 ∧ (carry terminalR (L-(terminalStop+1)))=0 ∧ (carry u (terminalStop+1))=1 ∧ (carry terminalT (terminalStop+1))=0 ∧ (carry terminalR (terminalStop+1))=1))))) ∧ ((k+2*pairCount+1)+2<E) ∧ (let p := k+1
p<selected →
(let p := k+1
    let Q := nextColumns (nextColumns (nextColumns u L) L) L
    let gamma := carry (columnSum a A) (A-k)
    let back := carry (columnSum a A) (A-p)
    Q p=9 ∧ (let T := nextColumns u L; let R := nextColumns T L; let eta := carry u (L-(p+1)); let theta := carry T (L-(p+1)); let phi := carry R (L-(p+1)); (u p=9 ∧ T p=9 ∧ R p=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ carry u (p+1)=0 ∧ carry T (p+1)=1 ∧ carry R (p+1)=0) ∨ (u p=12 ∧ T p=4 ∧ R p=9 ∧ eta=0 ∧ theta=0 ∧ phi=1 ∧ carry u (p+1)=1 ∧ carry T (p+1)=0 ∧ carry R (p+1)=0) ∨ (u p=13 ∧ T p=6 ∧ R p=14 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧ carry u (p+1)=1 ∧ carry T (p+1)=0 ∧ carry R (p+1)=1) ∨ (u p=14 ∧ T p=9 ∧ R p=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ carry u (p+1)=1 ∧ carry T (p+1)=1 ∧ carry R (p+1)=0)) ∧
    2≤(columnSum e E) p ∧ (columnSum e E) p≤13 ∧ back≤1 ∧ gamma≤1 ∧ ((columnSum a A) k=3 ∨ (columnSum a A) k=12) ∧
    ((u p=9 ∧ (columnSum e E) p=10 ∧ (columnSum a A) p=7+9*back ∧ carry (columnSum a A) (p+1)=back ∧
        carry (columnSum e E) (E-p)=1 ∧ carry (columnSum e E) (p+1)=1) ∨
     (u p=12 ∧ (columnSum e E) p=4 ∧ (columnSum a A) p=1+9*back ∧ carry (columnSum a A) (p+1)=back ∧
        carry (columnSum e E) (E-p)=0 ∧ carry (columnSum e E) (p+1)=0) ∨
     (u p=12 ∧ (columnSum e E) p=13 ∧ (columnSum a A) p=9 ∧ back=1 ∧ carry (columnSum a A) (p+1)=0 ∧
        carry (columnSum a A) (A-(p+1))=1 ∧ gamma=0 ∧ (columnSum a A) k=3 ∧
        carry (columnSum e E) (E-p)=1 ∧ carry (columnSum e E) (p+1)=1) ∨
     (u p=13 ∧ (columnSum e E) p=5 ∧ (columnSum a A) p=2+9*back ∧ carry (columnSum a A) (p+1)=back ∧
        carry (columnSum e E) (E-p)=0 ∧ carry (columnSum e E) (p+1)=0) ∨
     (u p=14 ∧ (columnSum e E) p=6 ∧ (columnSum a A) p=3+9*back ∧ carry (columnSum a A) (p+1)=back ∧
        carry (columnSum e E) (E-p)=0 ∧ carry (columnSum e E) (p+1)=0))) ∧
(u p=9 → (let q := p+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    let alpha := carry (columnSum a A) (A-p)
    let beta := carry (columnSum a A) (A-q)
    u q=9 ∧ T q=9 ∧ R q=9 ∧ Q q=9 ∧
    carry u (L-(q+1))=1 ∧ carry T (L-(q+1))=0 ∧ carry R (L-(q+1))=1 ∧
    carry u (q+1)=0 ∧ carry T (q+1)=1 ∧ carry R (q+1)=0 ∧
    carry (columnSum e E) q=1 ∧ carry (columnSum a A) q=alpha ∧ alpha≤1 ∧ beta≤1 ∧
    ((columnSum a A) p=7 ∨ (columnSum a A) p=16) ∧
    (((columnSum e E) q=8 ∧ carry (columnSum e E) (E-q)=0 ∧ carry (columnSum e E) (q+1)=0 ∧
        (columnSum a A) q=1+9*beta ∧ carry (columnSum a A) (q+1)=beta) ∨
     ((columnSum e E) q=17 ∧ carry (columnSum e E) (E-q)=1 ∧ carry (columnSum e E) (q+1)=1 ∧
        (columnSum a A) q=9 ∧ beta=1 ∧ carry (columnSum a A) (A-(q+1))=1 ∧
        carry (columnSum a A) (q+1)=0 ∧ alpha=0 ∧ (columnSum a A) p=7)))) ∧
(u p=12 → selected≤p+2 ∧ ((columnSum e E) p=4 → selected=p+1))) ∧ (let twelveStop := k+2*pairCount+1;
u twelveStop=12 →
(let q := twelveStop+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    selected=q ∧ (columnSum e E) twelveStop=13 ∧ carry (columnSum e E) (E-twelveStop)=1 ∧ carry (columnSum e E) q=1 ∧
    u q=3 ∧ (columnSum e E) q=9 ∧ carry (columnSum e E) (E-q)=0 ∧ carry (columnSum e E) (q+1)=1 ∧
    output (columnSum e E) q=0 ∧ carry (columnSum e E) (E-(q+1))=0 ∧ (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (((u q)=1 ∧ (T q)=4 ∧ (R q)=9 ∧ (Q q)=9 ∧ (carry u (L-(q+1)))=1 ∧ (carry T (L-(q+1)))=1 ∧ (carry R (L-(q+1)))=1) ∨
  ((u q)=3 ∧ (T q)=7 ∧ (R q)=14 ∧ (Q q)=9 ∧ (carry u (L-(q+1)))=0 ∧ (carry T (L-(q+1)))=0 ∧ (carry R (L-(q+1)))=1) ∨
  ((u q)=3 ∧ (T q)=7 ∧ (R q)=15 ∧ (Q q)=10 ∧ (carry u (L-(q+1)))=0 ∧ (carry T (L-(q+1)))=1 ∧ (carry R (L-(q+1)))=0) ∨
  ((u q)=3 ∧ (T q)=7 ∧ (R q)=15 ∧ (Q q)=11 ∧ (carry u (L-(q+1)))=0 ∧ (carry T (L-(q+1)))=1 ∧ (carry R (L-(q+1)))=1) ∨
  ((u q)=3 ∧ (T q)=8 ∧ (R q)=17 ∧ (Q q)=14 ∧ (carry u (L-(q+1)))=1 ∧ (carry T (L-(q+1)))=1 ∧ (carry R (L-(q+1)))=0)) ∧
  carry u (q+1)=0 ∧ carry T (q+1)=0 ∧ carry R (q+1)=R q/10) ∧
    (((T q)=7 ∧ (R q)=15 ∧ (Q q)=10 ∧ (carry u (L-(q+1)))=0 ∧ (carry T (L-(q+1)))=1 ∧ (carry R (L-(q+1)))=0) ∨
  ((T q)=7 ∧ (R q)=15 ∧ (Q q)=11 ∧ (carry u (L-(q+1)))=0 ∧ (carry T (L-(q+1)))=1 ∧ (carry R (L-(q+1)))=1) ∨
  ((T q)=8 ∧ (R q)=17 ∧ (Q q)=14 ∧ (carry u (L-(q+1)))=1 ∧ (carry T (L-(q+1)))=1 ∧ (carry R (L-(q+1)))=0)))) ∧ (let thirteenStop := k+2*pairCount+1;
thirteenStop<selected → u thirteenStop=13 →
(let q := thirteenStop+1
  let r := q+1
  let Q := nextColumns (nextColumns (nextColumns u L) L) L
  (columnSum e E) thirteenStop=5+9*carry (columnSum e E) (E-thirteenStop) ∧ carry (columnSum e E) q=carry (columnSum e E) (E-thirteenStop) ∧
  (((columnSum e E) thirteenStop=5 ∧ carry (columnSum e E) (E-thirteenStop)=0 ∧ carry (columnSum e E) q=0) ∨
   ((columnSum e E) thirteenStop=14 ∧ carry (columnSum e E) (E-thirteenStop)=1 ∧ carry (columnSum e E) q=1)) ∧
  q≤selected ∧
  ((q=selected ∧ (Q q=10 ∨ Q q=11 ∨ Q q=14)) ∨
   (q<selected ∧ r<selected ∧ r+1<E ∧ selected-r<selected-thirteenStop ∧
    (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  u q=8 ∧ T q=17 ∧ R q=14 ∧ Q q=9 ∧
  carry u (L-(q+1))=0 ∧ carry T (L-(q+1))=0 ∧ carry R (L-(q+1))=0 ∧
  carry u (q+1)=0 ∧ carry T (q+1)=1 ∧ carry R (q+1)=1) ∧
    (columnSum e E) q=3+9*carry (columnSum e E) (E-q) ∧ carry (columnSum e E) r=carry (columnSum e E) (E-q) ∧
    (((columnSum e E) q=3 ∧ carry (columnSum e E) (E-q)=0 ∧ carry (columnSum e E) r=0) ∨
     ((columnSum e E) q=12 ∧ carry (columnSum e E) (E-q)=1 ∧ carry (columnSum e E) r=1)) ∧
    (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  u r=4 ∧ T r=9 ∧ R r=9 ∧ Q r=9 ∧
  carry u (L-(r+1))=1 ∧ carry T (L-(r+1))=0 ∧ carry R (L-(r+1))=0 ∧
  carry u (r+1)=0 ∧ carry T (r+1)=1 ∧ carry R (r+1)=1 ∧
  (columnSum e E) r=1+9*carry (columnSum e E) (E-r) ∧ carry (columnSum e E) (r+1)=carry (columnSum e E) (E-r) ∧
  (((columnSum e E) r=1 ∧ carry (columnSum e E) (E-r)=0 ∧ carry (columnSum e E) (r+1)=0) ∨
   ((columnSum e E) r=10 ∧ carry (columnSum e E) (E-r)=1 ∧ carry (columnSum e E) (r+1)=1))))))))
              ))))
    ) := by
  exact P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourPairedThirteenReturn.actual196_q_sixteen_five_nine_swapped_r_five_four_paired_thirteen_return t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal

#print axioms P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourPairedThirteenReturn.actual196_q_sixteen_five_nine_swapped_r_five_four_paired_thirteen_return
