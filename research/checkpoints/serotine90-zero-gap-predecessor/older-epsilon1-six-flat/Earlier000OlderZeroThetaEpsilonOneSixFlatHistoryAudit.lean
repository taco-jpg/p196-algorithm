import P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneSixFlatHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open SevenColumn (NoOverflow)
open Agent107.FoldedTransducer
open _root_.Direct196Overflow.BSixteenThirteenTripleReturn
  (TwoOneThirteenEarlierAt OneZeroSixteenEarlierAt)
open P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneSixFlatHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

example (t L : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hPorts : ((columnSum d L) 0 = 15 ∧ carry (columnSum d L) 1 = 1 ∧
  (columnSum d L) 1 = 3+9*carry (columnSum d L) (L-1) ∧ carry (columnSum d L) 2 = carry (columnSum d L) (L-1) ∧
  (((1 : Nat) = 0 ∧
    (columnSum d L) 2 = 9*carry (columnSum d L) (L-2) ∧ carry (columnSum d L) 3 = carry (columnSum d L) (L-2) ∧
    carry (columnSum d L) (L-2) ≤ carry (columnSum d L) (L-1) ∧
    (columnSum d L) 3 = 1+9*carry (columnSum d L) (L-3) ∧ carry (columnSum d L) 4 = carry (columnSum d L) (L-3) ∧
    (columnSum d L) 4 = 9+9*carry (columnSum d L) (L-4) ∧ carry (columnSum d L) 5 = carry (columnSum d L) (L-4) ∧
    carry (columnSum d L) (L-3) ≤ carry (columnSum d L) (L-4) ∧
    (carry (columnSum d L) (L-4) = 0 → carry (columnSum d L) (L-5) = 0)) ∨
   ((1 : Nat) = 1 ∧
    (columnSum d L) 2 = 4+9*carry (columnSum d L) (L-2) ∧ carry (columnSum d L) 3 = carry (columnSum d L) (L-2) ∧
    (columnSum d L) 3 = 7+9*carry (columnSum d L) (L-3) ∧ carry (columnSum d L) 4 = carry (columnSum d L) (L-3) ∧
    (columnSum d L) 4 = 2+9*carry (columnSum d L) (L-4) ∧ carry (columnSum d L) 5 = carry (columnSum d L) (L-4))))) :
    ((((((((((columnSum d L) 0 = 15 ∧ carry (columnSum d L) 1 = 1 ∧
  (columnSum d L) 1 = 3+9*carry (columnSum d L) (L-1) ∧ carry (columnSum d L) 2 = carry (columnSum d L) (L-1) ∧
  (((1 : Nat) = 0 ∧
    (columnSum d L) 2 = 9*carry (columnSum d L) (L-2) ∧ carry (columnSum d L) 3 = carry (columnSum d L) (L-2) ∧
    carry (columnSum d L) (L-2) ≤ carry (columnSum d L) (L-1) ∧
    (columnSum d L) 3 = 1+9*carry (columnSum d L) (L-3) ∧ carry (columnSum d L) 4 = carry (columnSum d L) (L-3) ∧
    (columnSum d L) 4 = 9+9*carry (columnSum d L) (L-4) ∧ carry (columnSum d L) 5 = carry (columnSum d L) (L-4) ∧
    carry (columnSum d L) (L-3) ≤ carry (columnSum d L) (L-4) ∧
    (carry (columnSum d L) (L-4) = 0 → carry (columnSum d L) (L-5) = 0)) ∨
   ((1 : Nat) = 1 ∧
    (columnSum d L) 2 = 4+9*carry (columnSum d L) (L-2) ∧ carry (columnSum d L) 3 = carry (columnSum d L) (L-2) ∧
    (columnSum d L) 3 = 7+9*carry (columnSum d L) (L-3) ∧ carry (columnSum d L) 4 = carry (columnSum d L) (L-3) ∧
    (columnSum d L) 4 = 2+9*carry (columnSum d L) (L-4) ∧ carry (columnSum d L) 5 = carry (columnSum d L) (L-4)))) ∧
    DecimalDigits.carry (columnSum d L) (L-1) = 0 ∧
    DecimalDigits.carry (columnSum d L) (L-2) = 0 ∧
    DecimalDigits.carry (columnSum d L) 2 = 0 ∧
    DecimalDigits.carry (columnSum d L) 3 = 0 ∧
    wordPrefix (columnSum d L) 3 = [15,3,4] ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      NoOverflow [15,3,4,columnSum d L 3] (wordPrefix (columnSum e K) 4) 0 0 ∧
      wordPrefix (columnSum e K) 3 = [7,11,11]) ∧
    ∃ e K,
      (Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
        nextWidth (columnSum e K) K = L ∧
        (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
        DecimalDigits.carry (columnSum e K) K = 0 ∧
        NoOverflow [15,3,4,columnSum d L 3] (wordPrefix (columnSum e K) 4) 0 0 ∧
        wordPrefix (columnSum e K) 3 = [7,11,11]) ∧
      DecimalDigits.carry (columnSum d L) (L-3) = 0 ∧
      DecimalDigits.carry (columnSum d L) 4 = 0 ∧
      wordPrefix (columnSum d L) 5 =
        [15,3,4,7,2+9*DecimalDigits.carry (columnSum d L) (L-4)] ∧
      NoOverflow [15,3,4,7,2+9*DecimalDigits.carry (columnSum d L) (L-4)]
        (wordPrefix (columnSum e K) 5) 0 0 ∧
      wordPrefix (columnSum e K) 5 =
        [7,11,11,13,5*DecimalDigits.carry (columnSum d L) (L-4)]) ∧
    ∃ e K,
      ((Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
        nextWidth (columnSum e K) K = L ∧
        (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
        DecimalDigits.carry (columnSum e K) K = 0 ∧
        NoOverflow [15,3,4,columnSum d L 3] (wordPrefix (columnSum e K) 4) 0 0 ∧
        wordPrefix (columnSum e K) 3 = [7,11,11]) ∧
      DecimalDigits.carry (columnSum d L) (L-3) = 0 ∧
      DecimalDigits.carry (columnSum d L) 4 = 0 ∧
      wordPrefix (columnSum d L) 5 =
        [15,3,4,7,2+9*DecimalDigits.carry (columnSum d L) (L-4)] ∧
      NoOverflow [15,3,4,7,2+9*DecimalDigits.carry (columnSum d L) (L-4)]
        (wordPrefix (columnSum e K) 5) 0 0 ∧
      wordPrefix (columnSum e K) 5 =
        [7,11,11,13,5*DecimalDigits.carry (columnSum d L) (L-4)]) ∧
      DecimalDigits.carry (columnSum d L) (L-4) = 1 ∧
      DecimalDigits.carry (columnSum d L) 5 = 1 ∧
      wordPrefix (columnSum d L) 5 = [15,3,4,7,11] ∧
      NoOverflow [15,3,4,7,11] (wordPrefix (columnSum e K) 5) 0 0 ∧
      wordPrefix (columnSum e K) 5 = [7,11,11,13,5]) ∧
    ∃ e K,
      (((Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
        nextWidth (columnSum e K) K = L ∧
        (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
        DecimalDigits.carry (columnSum e K) K = 0 ∧
        NoOverflow [15,3,4,columnSum d L 3] (wordPrefix (columnSum e K) 4) 0 0 ∧
        wordPrefix (columnSum e K) 3 = [7,11,11]) ∧
      DecimalDigits.carry (columnSum d L) (L-3) = 0 ∧
      DecimalDigits.carry (columnSum d L) 4 = 0 ∧
      wordPrefix (columnSum d L) 5 =
        [15,3,4,7,2+9*DecimalDigits.carry (columnSum d L) (L-4)] ∧
      NoOverflow [15,3,4,7,2+9*DecimalDigits.carry (columnSum d L) (L-4)]
        (wordPrefix (columnSum e K) 5) 0 0 ∧
      wordPrefix (columnSum e K) 5 =
        [7,11,11,13,5*DecimalDigits.carry (columnSum d L) (L-4)]) ∧
      DecimalDigits.carry (columnSum d L) (L-4) = 1 ∧
      DecimalDigits.carry (columnSum d L) 5 = 1 ∧
      wordPrefix (columnSum d L) 5 = [15,3,4,7,11] ∧
      NoOverflow [15,3,4,7,11] (wordPrefix (columnSum e K) 5) 0 0 ∧
      wordPrefix (columnSum e K) 5 = [7,11,11,13,5]) ∧
      ∃ p J, Canonical (orbit 196 (t-2)) p J ∧
        Admissible J (columnSum p J) ∧ J+1 = K ∧ 5 ≤ J ∧
        nextWidth (columnSum p J) J = K ∧
        (∀ i, i < K → nextColumns (columnSum p J) J i = columnSum e K i) ∧
        carry (columnSum p J) J = 1 ∧
        (wordPrefix (columnSum p J) 5 = [16,4+9*carry (columnSum p J) (J-1),7+9*carry (columnSum p J) (J-2),15,9] ∧
  carry (columnSum p J) 1 = 1 ∧ carry (columnSum p J) (J-1) ≤ 1 ∧ carry (columnSum p J) (J-2) ≤ 1 ∧
  carry (columnSum p J) 2 = carry (columnSum p J) (J-1) ∧ carry (columnSum p J) 3 = carry (columnSum p J) (J-2) ∧
  carry (columnSum p J) (J-3) = 1 ∧ carry (columnSum p J) 4 = 1 ∧
  carry (columnSum p J) (J-4) = 0 ∧ carry (columnSum p J) 5 = 1 ∧ carry (columnSum p J) (J-5) = 0)) ∧
    ∃ e K,
      (((Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
        nextWidth (columnSum e K) K = L ∧
        (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
        DecimalDigits.carry (columnSum e K) K = 0 ∧
        NoOverflow [15,3,4,columnSum d L 3] (wordPrefix (columnSum e K) 4) 0 0 ∧
        wordPrefix (columnSum e K) 3 = [7,11,11]) ∧
      DecimalDigits.carry (columnSum d L) (L-3) = 0 ∧
      DecimalDigits.carry (columnSum d L) 4 = 0 ∧
      wordPrefix (columnSum d L) 5 =
        [15,3,4,7,2+9*DecimalDigits.carry (columnSum d L) (L-4)] ∧
      NoOverflow [15,3,4,7,2+9*DecimalDigits.carry (columnSum d L) (L-4)]
        (wordPrefix (columnSum e K) 5) 0 0 ∧
      wordPrefix (columnSum e K) 5 =
        [7,11,11,13,5*DecimalDigits.carry (columnSum d L) (L-4)]) ∧
      DecimalDigits.carry (columnSum d L) (L-4) = 1 ∧
      DecimalDigits.carry (columnSum d L) 5 = 1 ∧
      wordPrefix (columnSum d L) 5 = [15,3,4,7,11] ∧
      NoOverflow [15,3,4,7,11] (wordPrefix (columnSum e K) 5) 0 0 ∧
      wordPrefix (columnSum e K) 5 = [7,11,11,13,5]) ∧
      ∃ p J,
        (Canonical (orbit 196 (t-2)) p J ∧
        Admissible J (columnSum p J) ∧ J+1 = K ∧ 5 ≤ J ∧
        nextWidth (columnSum p J) J = K ∧
        (∀ i, i < K → nextColumns (columnSum p J) J i = columnSum e K i) ∧
        carry (columnSum p J) J = 1 ∧
        (wordPrefix (columnSum p J) 5 = [16,4+9*carry (columnSum p J) (J-1),7+9*carry (columnSum p J) (J-2),15,9] ∧
  carry (columnSum p J) 1 = 1 ∧ carry (columnSum p J) (J-1) ≤ 1 ∧ carry (columnSum p J) (J-2) ≤ 1 ∧
  carry (columnSum p J) 2 = carry (columnSum p J) (J-1) ∧ carry (columnSum p J) 3 = carry (columnSum p J) (J-2) ∧
  carry (columnSum p J) (J-3) = 1 ∧ carry (columnSum p J) 4 = 1 ∧
  carry (columnSum p J) (J-4) = 0 ∧ carry (columnSum p J) 5 = 1 ∧ carry (columnSum p J) (J-5) = 0)) ∧
        carry (columnSum p J) (J-1) = 1 ∧ carry (columnSum p J) 2 = 1 ∧
        wordPrefix (columnSum p J) 5 =
          [16,13,7+9*carry (columnSum p J) (J-2),15,9]) ∧
    ∃ e K,
      ((((Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
        nextWidth (columnSum e K) K = L ∧
        (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
        DecimalDigits.carry (columnSum e K) K = 0 ∧
        NoOverflow [15,3,4,columnSum d L 3] (wordPrefix (columnSum e K) 4) 0 0 ∧
        wordPrefix (columnSum e K) 3 = [7,11,11]) ∧
      DecimalDigits.carry (columnSum d L) (L-3) = 0 ∧
      DecimalDigits.carry (columnSum d L) 4 = 0 ∧
      wordPrefix (columnSum d L) 5 =
        [15,3,4,7,2+9*DecimalDigits.carry (columnSum d L) (L-4)] ∧
      NoOverflow [15,3,4,7,2+9*DecimalDigits.carry (columnSum d L) (L-4)]
        (wordPrefix (columnSum e K) 5) 0 0 ∧
      wordPrefix (columnSum e K) 5 =
        [7,11,11,13,5*DecimalDigits.carry (columnSum d L) (L-4)]) ∧
      DecimalDigits.carry (columnSum d L) (L-4) = 1 ∧
      DecimalDigits.carry (columnSum d L) 5 = 1 ∧
      wordPrefix (columnSum d L) 5 = [15,3,4,7,11] ∧
      NoOverflow [15,3,4,7,11] (wordPrefix (columnSum e K) 5) 0 0 ∧
      wordPrefix (columnSum e K) 5 = [7,11,11,13,5])) ∧
      ∃ p J,
        ((Canonical (orbit 196 (t-2)) p J ∧
        Admissible J (columnSum p J) ∧ J+1 = K ∧ 5 ≤ J ∧
        nextWidth (columnSum p J) J = K ∧
        (∀ i, i < K → nextColumns (columnSum p J) J i = columnSum e K i) ∧
        carry (columnSum p J) J = 1 ∧
        (wordPrefix (columnSum p J) 5 = [16,4+9*carry (columnSum p J) (J-1),7+9*carry (columnSum p J) (J-2),15,9] ∧
  carry (columnSum p J) 1 = 1 ∧ carry (columnSum p J) (J-1) ≤ 1 ∧ carry (columnSum p J) (J-2) ≤ 1 ∧
  carry (columnSum p J) 2 = carry (columnSum p J) (J-1) ∧ carry (columnSum p J) 3 = carry (columnSum p J) (J-2) ∧
  carry (columnSum p J) (J-3) = 1 ∧ carry (columnSum p J) 4 = 1 ∧
  carry (columnSum p J) (J-4) = 0 ∧ carry (columnSum p J) 5 = 1 ∧ carry (columnSum p J) (J-5) = 0)) ∧
        carry (columnSum p J) (J-1) = 1 ∧ carry (columnSum p J) 2 = 1 ∧
        wordPrefix (columnSum p J) 5 =
          [16,13,7+9*carry (columnSum p J) (J-2),15,9]) ∧
        ∃ q N, Canonical (orbit 196 (t-3)) q N ∧
      Admissible N (columnSum q N) ∧ N = J ∧ 5 ≤ N ∧
      nextWidth (columnSum q N) N = J ∧
      (∀ i, i < J → nextColumns (columnSum q N) N i = columnSum p J i) ∧
      carry (columnSum q N) N = 0 ∧
      NoOverflow [16,13,7+9*carry (columnSum p J) (J-2),15,9] (wordPrefix (columnSum q N) 5) 0 0 ∧
      ((carry (columnSum p J) (J-2) = 0 ∧
        (wordPrefix (columnSum q N) 5 = [8,6,13,17,4] ∨
         wordPrefix (columnSum q N) 5 = [8,6,13,17,9])) ∨
       (carry (columnSum p J) (J-2) = 1 ∧ wordPrefix (columnSum q N) 5 = [8,6,18,7,4]))) ∧
    ∃ e K,
      (((((Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
        nextWidth (columnSum e K) K = L ∧
        (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
        DecimalDigits.carry (columnSum e K) K = 0 ∧
        NoOverflow [15,3,4,columnSum d L 3] (wordPrefix (columnSum e K) 4) 0 0 ∧
        wordPrefix (columnSum e K) 3 = [7,11,11]) ∧
      DecimalDigits.carry (columnSum d L) (L-3) = 0 ∧
      DecimalDigits.carry (columnSum d L) 4 = 0 ∧
      wordPrefix (columnSum d L) 5 =
        [15,3,4,7,2+9*DecimalDigits.carry (columnSum d L) (L-4)] ∧
      NoOverflow [15,3,4,7,2+9*DecimalDigits.carry (columnSum d L) (L-4)]
        (wordPrefix (columnSum e K) 5) 0 0 ∧
      wordPrefix (columnSum e K) 5 =
        [7,11,11,13,5*DecimalDigits.carry (columnSum d L) (L-4)]) ∧
      DecimalDigits.carry (columnSum d L) (L-4) = 1 ∧
      DecimalDigits.carry (columnSum d L) 5 = 1 ∧
      wordPrefix (columnSum d L) 5 = [15,3,4,7,11] ∧
      NoOverflow [15,3,4,7,11] (wordPrefix (columnSum e K) 5) 0 0 ∧
      wordPrefix (columnSum e K) 5 = [7,11,11,13,5]))) ∧
      ∃ p J,
        (((Canonical (orbit 196 (t-2)) p J ∧
        Admissible J (columnSum p J) ∧ J+1 = K ∧ 5 ≤ J ∧
        nextWidth (columnSum p J) J = K ∧
        (∀ i, i < K → nextColumns (columnSum p J) J i = columnSum e K i) ∧
        carry (columnSum p J) J = 1 ∧
        (wordPrefix (columnSum p J) 5 = [16,4+9*carry (columnSum p J) (J-1),7+9*carry (columnSum p J) (J-2),15,9] ∧
  carry (columnSum p J) 1 = 1 ∧ carry (columnSum p J) (J-1) ≤ 1 ∧ carry (columnSum p J) (J-2) ≤ 1 ∧
  carry (columnSum p J) 2 = carry (columnSum p J) (J-1) ∧ carry (columnSum p J) 3 = carry (columnSum p J) (J-2) ∧
  carry (columnSum p J) (J-3) = 1 ∧ carry (columnSum p J) 4 = 1 ∧
  carry (columnSum p J) (J-4) = 0 ∧ carry (columnSum p J) 5 = 1 ∧ carry (columnSum p J) (J-5) = 0)) ∧
        carry (columnSum p J) (J-1) = 1 ∧ carry (columnSum p J) 2 = 1 ∧
        wordPrefix (columnSum p J) 5 =
          [16,13,7+9*carry (columnSum p J) (J-2),15,9])) ∧
        ∃ q N,
          (Canonical (orbit 196 (t-3)) q N ∧
      Admissible N (columnSum q N) ∧ N = J ∧ 5 ≤ N ∧
      nextWidth (columnSum q N) N = J ∧
      (∀ i, i < J → nextColumns (columnSum q N) N i = columnSum p J i) ∧
      carry (columnSum q N) N = 0 ∧
      NoOverflow [16,13,7+9*carry (columnSum p J) (J-2),15,9] (wordPrefix (columnSum q N) 5) 0 0 ∧
      ((carry (columnSum p J) (J-2) = 0 ∧
        (wordPrefix (columnSum q N) 5 = [8,6,13,17,4] ∨
         wordPrefix (columnSum q N) 5 = [8,6,13,17,9])) ∨
       (carry (columnSum p J) (J-2) = 1 ∧ wordPrefix (columnSum q N) 5 = [8,6,18,7,4]))) ∧
          ∃ r I, Canonical (orbit 196 (t-4)) r I ∧
      Admissible I (columnSum r I) ∧ I = N ∧ 5 ≤ I ∧
      nextWidth (columnSum r I) I = N ∧
      (∀ i, i < N → nextColumns (columnSum r I) I i = columnSum q N i) ∧
      carry (columnSum r I) I = 0 ∧
      NoOverflow (wordPrefix (columnSum q N) 5) (wordPrefix (columnSum r I) 5) 0 0 ∧
      (carry (columnSum r I) 1 = 0 ∧ carry (columnSum r I) (I-1) = 0 ∧
  carry (columnSum r I) 2 = 0 ∧ carry (columnSum r I) (I-2) = 0 ∧ carry (columnSum r I) 3 = 0 ∧
  (((wordPrefix (columnSum q N) 5) = [8,6,13,17,4] ∧ wordPrefix (columnSum r I) 5 = [4,3,6,18,11] ∧
      carry (columnSum r I) (I-3) = 1 ∧ carry (columnSum r I) 4 = 1 ∧ carry (columnSum r I) (I-4) = 1 ∧
      carry (columnSum r I) 5 = 1 ∧ carry (columnSum r I) (I-5) = 1) ∨
   ((wordPrefix (columnSum q N) 5) = [8,6,13,17,9] ∧ wordPrefix (columnSum r I) 5 = [4,3,6,18,14] ∧
      carry (columnSum r I) (I-3) = 1 ∧ carry (columnSum r I) 4 = 1 ∧ carry (columnSum r I) (I-4) = 1 ∧
      carry (columnSum r I) 5 = 1 ∧ carry (columnSum r I) (I-5) = 0) ∨
   ((wordPrefix (columnSum q N) 5) = [8,6,18,7,4] ∧ wordPrefix (columnSum r I) 5 = [4,3,9,3,12] ∧
      carry (columnSum r I) (I-3) = 0 ∧ carry (columnSum r I) 4 = 0 ∧ carry (columnSum r I) (I-4) = 1 ∧
      carry (columnSum r I) 5 = 1 ∧ carry (columnSum r I) (I-5) = 0)))) ∧
    ∃ e K, ((((((Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
        nextWidth (columnSum e K) K = L ∧
        (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
        DecimalDigits.carry (columnSum e K) K = 0 ∧
        NoOverflow [15,3,4,columnSum d L 3] (wordPrefix (columnSum e K) 4) 0 0 ∧
        wordPrefix (columnSum e K) 3 = [7,11,11]) ∧
      DecimalDigits.carry (columnSum d L) (L-3) = 0 ∧
      DecimalDigits.carry (columnSum d L) 4 = 0 ∧
      wordPrefix (columnSum d L) 5 =
        [15,3,4,7,2+9*DecimalDigits.carry (columnSum d L) (L-4)] ∧
      NoOverflow [15,3,4,7,2+9*DecimalDigits.carry (columnSum d L) (L-4)]
        (wordPrefix (columnSum e K) 5) 0 0 ∧
      wordPrefix (columnSum e K) 5 =
        [7,11,11,13,5*DecimalDigits.carry (columnSum d L) (L-4)]) ∧
      DecimalDigits.carry (columnSum d L) (L-4) = 1 ∧
      DecimalDigits.carry (columnSum d L) 5 = 1 ∧
      wordPrefix (columnSum d L) 5 = [15,3,4,7,11] ∧
      NoOverflow [15,3,4,7,11] (wordPrefix (columnSum e K) 5) 0 0 ∧
      wordPrefix (columnSum e K) 5 = [7,11,11,13,5])))) ∧
      ∃ p J, ((((Canonical (orbit 196 (t-2)) p J ∧
        Admissible J (columnSum p J) ∧ J+1 = K ∧ 5 ≤ J ∧
        nextWidth (columnSum p J) J = K ∧
        (∀ i, i < K → nextColumns (columnSum p J) J i = columnSum e K i) ∧
        carry (columnSum p J) J = 1 ∧
        (wordPrefix (columnSum p J) 5 = [16,4+9*carry (columnSum p J) (J-1),7+9*carry (columnSum p J) (J-2),15,9] ∧
  carry (columnSum p J) 1 = 1 ∧ carry (columnSum p J) (J-1) ≤ 1 ∧ carry (columnSum p J) (J-2) ≤ 1 ∧
  carry (columnSum p J) 2 = carry (columnSum p J) (J-1) ∧ carry (columnSum p J) 3 = carry (columnSum p J) (J-2) ∧
  carry (columnSum p J) (J-3) = 1 ∧ carry (columnSum p J) 4 = 1 ∧
  carry (columnSum p J) (J-4) = 0 ∧ carry (columnSum p J) 5 = 1 ∧ carry (columnSum p J) (J-5) = 0)) ∧
        carry (columnSum p J) (J-1) = 1 ∧ carry (columnSum p J) 2 = 1 ∧
        wordPrefix (columnSum p J) 5 =
          [16,13,7+9*carry (columnSum p J) (J-2),15,9]))) ∧
        ∃ q N, ((Canonical (orbit 196 (t-3)) q N ∧
      Admissible N (columnSum q N) ∧ N = J ∧ 5 ≤ N ∧
      nextWidth (columnSum q N) N = J ∧
      (∀ i, i < J → nextColumns (columnSum q N) N i = columnSum p J i) ∧
      carry (columnSum q N) N = 0 ∧
      NoOverflow [16,13,7+9*carry (columnSum p J) (J-2),15,9] (wordPrefix (columnSum q N) 5) 0 0 ∧
      ((carry (columnSum p J) (J-2) = 0 ∧
        (wordPrefix (columnSum q N) 5 = [8,6,13,17,4] ∨
         wordPrefix (columnSum q N) 5 = [8,6,13,17,9])) ∨
       (carry (columnSum p J) (J-2) = 1 ∧ wordPrefix (columnSum q N) 5 = [8,6,18,7,4])))) ∧
          ∃ r I, (Canonical (orbit 196 (t-4)) r I ∧
      Admissible I (columnSum r I) ∧ I = N ∧ 5 ≤ I ∧
      nextWidth (columnSum r I) I = N ∧
      (∀ i, i < N → nextColumns (columnSum r I) I i = columnSum q N i) ∧
      carry (columnSum r I) I = 0 ∧
      NoOverflow (wordPrefix (columnSum q N) 5) (wordPrefix (columnSum r I) 5) 0 0 ∧
      (carry (columnSum r I) 1 = 0 ∧ carry (columnSum r I) (I-1) = 0 ∧
  carry (columnSum r I) 2 = 0 ∧ carry (columnSum r I) (I-2) = 0 ∧ carry (columnSum r I) 3 = 0 ∧
  (((wordPrefix (columnSum q N) 5) = [8,6,13,17,4] ∧ wordPrefix (columnSum r I) 5 = [4,3,6,18,11] ∧
      carry (columnSum r I) (I-3) = 1 ∧ carry (columnSum r I) 4 = 1 ∧ carry (columnSum r I) (I-4) = 1 ∧
      carry (columnSum r I) 5 = 1 ∧ carry (columnSum r I) (I-5) = 1) ∨
   ((wordPrefix (columnSum q N) 5) = [8,6,13,17,9] ∧ wordPrefix (columnSum r I) 5 = [4,3,6,18,14] ∧
      carry (columnSum r I) (I-3) = 1 ∧ carry (columnSum r I) 4 = 1 ∧ carry (columnSum r I) (I-4) = 1 ∧
      carry (columnSum r I) 5 = 1 ∧ carry (columnSum r I) (I-5) = 0) ∨
   ((wordPrefix (columnSum q N) 5) = [8,6,18,7,4] ∧ wordPrefix (columnSum r I) 5 = [4,3,9,3,12] ∧
      carry (columnSum r I) (I-3) = 0 ∧ carry (columnSum r I) 4 = 0 ∧ carry (columnSum r I) (I-4) = 1 ∧
      carry (columnSum r I) 5 = 1 ∧ carry (columnSum r I) (I-5) = 0)))) ∧
            (carry (columnSum p J) (J-2) = 1 →
              (Canonical (orbit 196 (t-4)) r I ∧ wordPrefix (columnSum r I) 3=[4,3,7+2*1] ∧
  1<2 ∧ 6≤I ∧ 4≤(t-4) ∧ ∃ (v : Nat → Nat) (V : Nat),
    Canonical (orbit 196 (t-5)) v V ∧ Admissible V (columnSum v V) ∧
    6≤V ∧ nextWidth (columnSum v V) V=I ∧
    (∀ i,i<I → nextColumns (columnSum v V) V i=columnSum r I i) ∧
    ((V=I ∧ carry (columnSum v V) V=0 ∧
      carry (columnSum v V) 1=0 ∧ carry (columnSum v V) (V-1)=0 ∧
      carry (columnSum v V) 2=0 ∧ carry (columnSum v V) (V-2)=1 ∧
      carry (columnSum v V) (V-3)=1 ∧
      actualState V (columnSum v V) 1=⟨0,0,0,-1,true⟩ ∧
      actualState V (columnSum v V) 2=⟨0,0,1,-1,true⟩ ∧
      ((1=0 ∧ wordPrefix (columnSum v V) 3=[2,1,13] ∧
        carry (columnSum v V) 3=1 ∧
        actualState V (columnSum v V) 3=⟨0,1,1,-1,true⟩ ∧
        TwoOneThirteenEarlierAt (t-5) V 0 v) ∨
       (1=1 ∧ wordPrefix (columnSum v V) 3=[2,1,9] ∧
        carry (columnSum v V) 3=0 ∧
        actualState V (columnSum v V) 3=⟨0,0,1,-1,true⟩) ∨
       (1=1 ∧ wordPrefix (columnSum v V) 3=[2,1,14] ∧
        carry (columnSum v V) 3=1 ∧
        actualState V (columnSum v V) 3=⟨0,1,1,-1,true⟩ ∧
        TwoOneThirteenEarlierAt (t-5) V 1 v))) ∨
     (V+1=I ∧ carry (columnSum v V) V=1 ∧ 1=1 ∧
      wordPrefix (columnSum v V) 3=[13,9,9] ∧
      carry (columnSum v V) 1=1 ∧ carry (columnSum v V) (V-1)=0 ∧
      carry (columnSum v V) 2=1 ∧ carry (columnSum v V) (V-2)=0 ∧
      carry (columnSum v V) 3=1 ∧ carry (columnSum v V) (V-3)=0 ∧
      actualState V (columnSum v V) 1=⟨1,1,0,3,true⟩ ∧
      actualState V (columnSum v V) 2=⟨1,1,0,9,true⟩ ∧
      actualState V (columnSum v V) 3=⟨1,1,0,9,true⟩))) ∧
    ∃ v V, (Canonical (orbit 196 (t-5)) v V ∧ Admissible V (columnSum v V) ∧
    6≤V ∧ nextWidth (columnSum v V) V=I ∧
    (∀ i,i<I → nextColumns (columnSum v V) V i=columnSum r I i) ∧
    ((V=I ∧ carry (columnSum v V) V=0 ∧
      carry (columnSum v V) 1=0 ∧ carry (columnSum v V) (V-1)=0 ∧
      carry (columnSum v V) 2=0 ∧ carry (columnSum v V) (V-2)=1 ∧
      carry (columnSum v V) (V-3)=1 ∧
      actualState V (columnSum v V) 1=⟨0,0,0,-1,true⟩ ∧
      actualState V (columnSum v V) 2=⟨0,0,1,-1,true⟩ ∧
      ((1=0 ∧ wordPrefix (columnSum v V) 3=[2,1,13] ∧
        carry (columnSum v V) 3=1 ∧
        actualState V (columnSum v V) 3=⟨0,1,1,-1,true⟩ ∧
        TwoOneThirteenEarlierAt (t-5) V 0 v) ∨
       (1=1 ∧ wordPrefix (columnSum v V) 3=[2,1,9] ∧
        carry (columnSum v V) 3=0 ∧
        actualState V (columnSum v V) 3=⟨0,0,1,-1,true⟩) ∨
       (1=1 ∧ wordPrefix (columnSum v V) 3=[2,1,14] ∧
        carry (columnSum v V) 3=1 ∧
        actualState V (columnSum v V) 3=⟨0,1,1,-1,true⟩ ∧
        TwoOneThirteenEarlierAt (t-5) V 1 v))) ∨
     (V+1=I ∧ carry (columnSum v V) V=1 ∧ 1=1 ∧
      wordPrefix (columnSum v V) 3=[13,9,9] ∧
      carry (columnSum v V) 1=1 ∧ carry (columnSum v V) (V-1)=0 ∧
      carry (columnSum v V) 2=1 ∧ carry (columnSum v V) (V-2)=0 ∧
      carry (columnSum v V) 3=1 ∧ carry (columnSum v V) (V-3)=0 ∧
      actualState V (columnSum v V) 1=⟨1,1,0,3,true⟩ ∧
      actualState V (columnSum v V) 2=⟨1,1,0,9,true⟩ ∧
      actualState V (columnSum v V) 3=⟨1,1,0,9,true⟩))) ∧
      V = I ∧ carry (columnSum v V) V = 0)) ∧
    ∃ e K,
      (((((((Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
        nextWidth (columnSum e K) K = L ∧
        (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
        DecimalDigits.carry (columnSum e K) K = 0 ∧
        NoOverflow [15,3,4,columnSum d L 3] (wordPrefix (columnSum e K) 4) 0 0 ∧
        wordPrefix (columnSum e K) 3 = [7,11,11]) ∧
      DecimalDigits.carry (columnSum d L) (L-3) = 0 ∧
      DecimalDigits.carry (columnSum d L) 4 = 0 ∧
      wordPrefix (columnSum d L) 5 =
        [15,3,4,7,2+9*DecimalDigits.carry (columnSum d L) (L-4)] ∧
      NoOverflow [15,3,4,7,2+9*DecimalDigits.carry (columnSum d L) (L-4)]
        (wordPrefix (columnSum e K) 5) 0 0 ∧
      wordPrefix (columnSum e K) 5 =
        [7,11,11,13,5*DecimalDigits.carry (columnSum d L) (L-4)]) ∧
      DecimalDigits.carry (columnSum d L) (L-4) = 1 ∧
      DecimalDigits.carry (columnSum d L) 5 = 1 ∧
      wordPrefix (columnSum d L) 5 = [15,3,4,7,11] ∧
      NoOverflow [15,3,4,7,11] (wordPrefix (columnSum e K) 5) 0 0 ∧
      wordPrefix (columnSum e K) 5 = [7,11,11,13,5]))))) ∧
      ∃ p J,
        (((((Canonical (orbit 196 (t-2)) p J ∧
        Admissible J (columnSum p J) ∧ J+1 = K ∧ 5 ≤ J ∧
        nextWidth (columnSum p J) J = K ∧
        (∀ i, i < K → nextColumns (columnSum p J) J i = columnSum e K i) ∧
        carry (columnSum p J) J = 1 ∧
        (wordPrefix (columnSum p J) 5 = [16,4+9*carry (columnSum p J) (J-1),7+9*carry (columnSum p J) (J-2),15,9] ∧
  carry (columnSum p J) 1 = 1 ∧ carry (columnSum p J) (J-1) ≤ 1 ∧ carry (columnSum p J) (J-2) ≤ 1 ∧
  carry (columnSum p J) 2 = carry (columnSum p J) (J-1) ∧ carry (columnSum p J) 3 = carry (columnSum p J) (J-2) ∧
  carry (columnSum p J) (J-3) = 1 ∧ carry (columnSum p J) 4 = 1 ∧
  carry (columnSum p J) (J-4) = 0 ∧ carry (columnSum p J) 5 = 1 ∧ carry (columnSum p J) (J-5) = 0)) ∧
        carry (columnSum p J) (J-1) = 1 ∧ carry (columnSum p J) 2 = 1 ∧
        wordPrefix (columnSum p J) 5 =
          [16,13,7+9*carry (columnSum p J) (J-2),15,9])))) ∧
        ∃ q N,
          (((Canonical (orbit 196 (t-3)) q N ∧
      Admissible N (columnSum q N) ∧ N = J ∧ 5 ≤ N ∧
      nextWidth (columnSum q N) N = J ∧
      (∀ i, i < J → nextColumns (columnSum q N) N i = columnSum p J i) ∧
      carry (columnSum q N) N = 0 ∧
      NoOverflow [16,13,7+9*carry (columnSum p J) (J-2),15,9] (wordPrefix (columnSum q N) 5) 0 0 ∧
      ((carry (columnSum p J) (J-2) = 0 ∧
        (wordPrefix (columnSum q N) 5 = [8,6,13,17,4] ∨
         wordPrefix (columnSum q N) 5 = [8,6,13,17,9])) ∨
       (carry (columnSum p J) (J-2) = 1 ∧ wordPrefix (columnSum q N) 5 = [8,6,18,7,4]))))) ∧
          ∃ r I,
            ((Canonical (orbit 196 (t-4)) r I ∧
      Admissible I (columnSum r I) ∧ I = N ∧ 5 ≤ I ∧
      nextWidth (columnSum r I) I = N ∧
      (∀ i, i < N → nextColumns (columnSum r I) I i = columnSum q N i) ∧
      carry (columnSum r I) I = 0 ∧
      NoOverflow (wordPrefix (columnSum q N) 5) (wordPrefix (columnSum r I) 5) 0 0 ∧
      (carry (columnSum r I) 1 = 0 ∧ carry (columnSum r I) (I-1) = 0 ∧
  carry (columnSum r I) 2 = 0 ∧ carry (columnSum r I) (I-2) = 0 ∧ carry (columnSum r I) 3 = 0 ∧
  (((wordPrefix (columnSum q N) 5) = [8,6,13,17,4] ∧ wordPrefix (columnSum r I) 5 = [4,3,6,18,11] ∧
      carry (columnSum r I) (I-3) = 1 ∧ carry (columnSum r I) 4 = 1 ∧ carry (columnSum r I) (I-4) = 1 ∧
      carry (columnSum r I) 5 = 1 ∧ carry (columnSum r I) (I-5) = 1) ∨
   ((wordPrefix (columnSum q N) 5) = [8,6,13,17,9] ∧ wordPrefix (columnSum r I) 5 = [4,3,6,18,14] ∧
      carry (columnSum r I) (I-3) = 1 ∧ carry (columnSum r I) 4 = 1 ∧ carry (columnSum r I) (I-4) = 1 ∧
      carry (columnSum r I) 5 = 1 ∧ carry (columnSum r I) (I-5) = 0) ∨
   ((wordPrefix (columnSum q N) 5) = [8,6,18,7,4] ∧ wordPrefix (columnSum r I) 5 = [4,3,9,3,12] ∧
      carry (columnSum r I) (I-3) = 0 ∧ carry (columnSum r I) 4 = 0 ∧ carry (columnSum r I) (I-4) = 1 ∧
      carry (columnSum r I) 5 = 1 ∧ carry (columnSum r I) (I-5) = 0)))) ∧
            (carry (columnSum p J) (J-2) = 1 →
              (Canonical (orbit 196 (t-4)) r I ∧ wordPrefix (columnSum r I) 3=[4,3,7+2*1] ∧
  1<2 ∧ 6≤I ∧ 4≤(t-4) ∧ ∃ (v : Nat → Nat) (V : Nat),
    Canonical (orbit 196 (t-5)) v V ∧ Admissible V (columnSum v V) ∧
    6≤V ∧ nextWidth (columnSum v V) V=I ∧
    (∀ i,i<I → nextColumns (columnSum v V) V i=columnSum r I i) ∧
    ((V=I ∧ carry (columnSum v V) V=0 ∧
      carry (columnSum v V) 1=0 ∧ carry (columnSum v V) (V-1)=0 ∧
      carry (columnSum v V) 2=0 ∧ carry (columnSum v V) (V-2)=1 ∧
      carry (columnSum v V) (V-3)=1 ∧
      actualState V (columnSum v V) 1=⟨0,0,0,-1,true⟩ ∧
      actualState V (columnSum v V) 2=⟨0,0,1,-1,true⟩ ∧
      ((1=0 ∧ wordPrefix (columnSum v V) 3=[2,1,13] ∧
        carry (columnSum v V) 3=1 ∧
        actualState V (columnSum v V) 3=⟨0,1,1,-1,true⟩ ∧
        TwoOneThirteenEarlierAt (t-5) V 0 v) ∨
       (1=1 ∧ wordPrefix (columnSum v V) 3=[2,1,9] ∧
        carry (columnSum v V) 3=0 ∧
        actualState V (columnSum v V) 3=⟨0,0,1,-1,true⟩) ∨
       (1=1 ∧ wordPrefix (columnSum v V) 3=[2,1,14] ∧
        carry (columnSum v V) 3=1 ∧
        actualState V (columnSum v V) 3=⟨0,1,1,-1,true⟩ ∧
        TwoOneThirteenEarlierAt (t-5) V 1 v))) ∨
     (V+1=I ∧ carry (columnSum v V) V=1 ∧ 1=1 ∧
      wordPrefix (columnSum v V) 3=[13,9,9] ∧
      carry (columnSum v V) 1=1 ∧ carry (columnSum v V) (V-1)=0 ∧
      carry (columnSum v V) 2=1 ∧ carry (columnSum v V) (V-2)=0 ∧
      carry (columnSum v V) 3=1 ∧ carry (columnSum v V) (V-3)=0 ∧
      actualState V (columnSum v V) 1=⟨1,1,0,3,true⟩ ∧
      actualState V (columnSum v V) 2=⟨1,1,0,9,true⟩ ∧
      actualState V (columnSum v V) 3=⟨1,1,0,9,true⟩))) ∧
    ∃ v V, (Canonical (orbit 196 (t-5)) v V ∧ Admissible V (columnSum v V) ∧
    6≤V ∧ nextWidth (columnSum v V) V=I ∧
    (∀ i,i<I → nextColumns (columnSum v V) V i=columnSum r I i) ∧
    ((V=I ∧ carry (columnSum v V) V=0 ∧
      carry (columnSum v V) 1=0 ∧ carry (columnSum v V) (V-1)=0 ∧
      carry (columnSum v V) 2=0 ∧ carry (columnSum v V) (V-2)=1 ∧
      carry (columnSum v V) (V-3)=1 ∧
      actualState V (columnSum v V) 1=⟨0,0,0,-1,true⟩ ∧
      actualState V (columnSum v V) 2=⟨0,0,1,-1,true⟩ ∧
      ((1=0 ∧ wordPrefix (columnSum v V) 3=[2,1,13] ∧
        carry (columnSum v V) 3=1 ∧
        actualState V (columnSum v V) 3=⟨0,1,1,-1,true⟩ ∧
        TwoOneThirteenEarlierAt (t-5) V 0 v) ∨
       (1=1 ∧ wordPrefix (columnSum v V) 3=[2,1,9] ∧
        carry (columnSum v V) 3=0 ∧
        actualState V (columnSum v V) 3=⟨0,0,1,-1,true⟩) ∨
       (1=1 ∧ wordPrefix (columnSum v V) 3=[2,1,14] ∧
        carry (columnSum v V) 3=1 ∧
        actualState V (columnSum v V) 3=⟨0,1,1,-1,true⟩ ∧
        TwoOneThirteenEarlierAt (t-5) V 1 v))) ∨
     (V+1=I ∧ carry (columnSum v V) V=1 ∧ 1=1 ∧
      wordPrefix (columnSum v V) 3=[13,9,9] ∧
      carry (columnSum v V) 1=1 ∧ carry (columnSum v V) (V-1)=0 ∧
      carry (columnSum v V) 2=1 ∧ carry (columnSum v V) (V-2)=0 ∧
      carry (columnSum v V) 3=1 ∧ carry (columnSum v V) (V-3)=0 ∧
      actualState V (columnSum v V) 1=⟨1,1,0,3,true⟩ ∧
      actualState V (columnSum v V) 2=⟨1,1,0,9,true⟩ ∧
      actualState V (columnSum v V) 3=⟨1,1,0,9,true⟩))) ∧
      V = I ∧ carry (columnSum v V) V = 0)) ∧
            (carry (columnSum p J) (J-2) = 0 →
    ∃ s V,
      (Canonical (orbit 196 (t-5)) s V ∧ Admissible V (columnSum s V) ∧
      V=I ∧ 5≤V ∧ nextWidth (columnSum s V) V=I ∧
      (∀ i,i<I → nextColumns (columnSum s V) V i=columnSum r I i) ∧
      carry (columnSum s V) V=0 ∧ wordPrefix (columnSum s V) 3=[2,1,13] ∧
      carry (columnSum s V) 1=0 ∧ carry (columnSum s V) (V-1)=0 ∧
      carry (columnSum s V) 2=0 ∧ carry (columnSum s V) (V-2)=1 ∧
      carry (columnSum s V) 3=1 ∧ carry (columnSum s V) (V-3)=0 ∧
      actualState V (columnSum s V) 1=⟨0,0,0,-1,true⟩ ∧
      actualState V (columnSum s V) 2=⟨0,0,1,-1,true⟩ ∧
      actualState V (columnSum s V) 3=⟨0,1,0,-1,true⟩) ∧
      NoOverflow (wordPrefix (columnSum r I) 5) (wordPrefix (columnSum s V) 5) 0 0 ∧
      (wordPrefix (columnSum s V) 3 = [2,1,13] ∧
  carry (columnSum s V) 1 = 0 ∧ carry (columnSum s V) (V-1) = 0 ∧
  carry (columnSum s V) 2 = 0 ∧ carry (columnSum s V) (V-2) = 1 ∧
  carry (columnSum s V) 3 = 1 ∧ carry (columnSum s V) (V-3) = 0 ∧
  carry (columnSum s V) 4 = 0 ∧ carry (columnSum s V) (V-4) = 1 ∧ carry (columnSum s V) 5 = 1 ∧
  (((wordPrefix (columnSum r I) 5) = [4,3,6,18,11] ∧ wordPrefix (columnSum s V) 5 = [2,1,13,8,15] ∧
      carry (columnSum s V) (V-5) = 1) ∨
   ((wordPrefix (columnSum r I) 5) = [4,3,6,18,14] ∧ wordPrefix (columnSum s V) 5 = [2,1,13,8,17] ∧
      carry (columnSum s V) (V-5) = 0))) ∧
      (Canonical (orbit 196 (t-5)) s V ∧ wordPrefix (columnSum s V) 3=[2,1,13+0] ∧
  0<2 ∧ 6≤V ∧ 4≤(t-5) ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 ((t-5)-1)) r R ∧ Admissible R (columnSum r R) ∧
    5≤R ∧ nextWidth (columnSum r R) R=V ∧
    (∀ i,i<V → nextColumns (columnSum r R) R i=columnSum s V i) ∧
    ((R+1=V ∧ carry (columnSum r R) R=1 ∧ ∃ c : Nat,c<2 ∧
      wordPrefix (columnSum r R) 3=[11,9,3+0] ∧
      carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=0 ∧
      carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=0 ∧
      carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=c ∧
      SevenColumn.carry (3+0) c=0 ∧
      actualState R (columnSum r R) 1=⟨1,1,0,1,true⟩ ∧
      actualState R (columnSum r R) 2=⟨1,1,0,9,true⟩ ∧
      actualState R (columnSum r R) 3=⟨1,0,c,Int.ofNat ((3+0+c)%10),true⟩) ∨
     (R=V ∧ carry (columnSum r R) R=0 ∧
      wordPrefix (columnSum r R) 3=[1,0,16+0] ∧
      carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
      carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=1 ∧
      carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=1-0 ∧
      actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
      actualState R (columnSum r R) 2=⟨0,0,1,-1,true⟩ ∧
      actualState R (columnSum r R) 3=⟨0,1,1-0,-1,true⟩ ∧
      OneZeroSixteenEarlierAt ((t-5)-1) R 0 r)))) := by
  exact actual_zero_theta_epsilon_one_six_flat_history t L d hL hd hPorts

#print axioms actual_zero_theta_epsilon_one_six_flat_history
