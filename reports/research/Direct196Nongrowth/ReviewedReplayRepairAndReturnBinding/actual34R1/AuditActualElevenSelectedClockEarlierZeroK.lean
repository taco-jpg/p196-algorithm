import P196.Direct196Nongrowth.ActualElevenSelectedClockEarlierZeroK
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
open P196.Direct196Nongrowth
open P196.Direct196Nongrowth.ActualElevenOlderThirdSixPrefixHistory
open P196.Direct196Nongrowth.ActualElevenOlderThirdNineTail
open P196.Direct196Nongrowth.ActualElevenOlderThirdNongrowingPredecessor
open P196.Direct196Nongrowth.ActualElevenOlderThirdFourNongrowingHistory
open P196.Direct196Nongrowth.ActualElevenOlderThirdSeventhExclusion
open P196.Direct196Nongrowth.ActualElevenOlderThirdColumnSeven
open P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeEightFiniteFrontier
open Direct196Nongrowth.FullProfiledFrontier
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem audit_selected_seed_same_return
    (T U globalWidth ell : Nat) (f g e d : Nat → Nat)
    (hT : 110≤T)
    (hf : Canonical (orbit 196 ((T-6)-3)) f U)
    (hg : Canonical (orbit 196 (T-3)) g globalWidth)
    (he : Canonical (orbit 196 (T-3+1)) e ell)
    (hd : Canonical (orbit 196 T) d ell)
    (hRoom : 9≤U)
    (hPrefix : [columnSum f U 0,columnSum f U 1,columnSum f U 2,
      columnSum f U 3,columnSum f U 4,columnSum f U 5,columnSum f U 6]=
      [18,16,13,5,17,6,9])
    (hF7 : columnSum f U 7=17) (hF8 : columnSum f U 8=0) :
    104≤T-6 ∧ T=(T-6)+6 ∧ (T-6)+7=T+1 ∧
    globalWidth=U+3 ∧ ell=U+4 ∧
    (iterPairs (columnSum f U) U 6).1=globalWidth ∧
    (iterPairs (columnSum f U) U 7).1=ell ∧
    (iterPairs (columnSum f U) U 9).1=ell ∧
    (∀ i, i<globalWidth →
      (iterPairs (columnSum f U) U 6).2 i=columnSum g globalWidth i) ∧
    (∀ i, i<ell →
      (iterPairs (columnSum f U) U 7).2 i=columnSum e ell i) ∧
    (∀ i, i<ell →
      (iterPairs (columnSum f U) U 9).2 i=columnSum d ell i) := by
  exact P196.Direct196Nongrowth.ActualElevenSelectedClockReturn.selected_seed_same_return T U globalWidth ell f g e d hT hf hg he hd hRoom hPrefix hF7 hF8

example : ∀ (t : Nat)
    (c b f a e d : Nat → Nat)
    (C B U V W L r : Nat)
    (hc : Canonical (orbit 196 (t-5)) c C)
    (hb : Canonical (orbit 196 (t-4)) b B)
    (hf : Canonical (orbit 196 (t-3)) f U)
    (ha : Canonical (orbit 196 (t-2)) a V)
    (he : Canonical (orbit 196 (t-1)) e W)
    (hd : Canonical (orbit 196 t) d L)
    (hL : 6 ≤ L)
    (hr0 : 5 ≤ r)
    (hr1 : r ≤ 8)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,11,r]),
    ((((((((((((((((((((((5 ≤ V ∧ 6 ≤ W ∧ W = V+1 ∧ L = W+1 ∧
  P196.Direct196Nongrowth.Prefix1715SamePredecessor.Incoming
    (columnSum e W) W L 11 ∧
  [columnSum e W 0,columnSum e W 1,columnSum e W 2,
    columnSum e W 3,columnSum e W 4] = [10,6,9,2,r-2] ∧
  carry (columnSum a V) V = 1 ∧
  carry (columnSum e W) 5 = 0 ∧ carry (columnSum e W) (W-4) = 0 ∧
  [columnSum a V 0,columnSum a V 1,columnSum a V 2,
    columnSum a V 3,columnSum a V 4] ∈
      [[9,16,2,0,r-2],[9,16,2,0,r+7],
       [9,16,11,0,r-2],[9,16,11,0,r+7],[9,16,11,9,r+7]]) ∧
      wordPrefix (columnSum a V) 5 = [9,16,11,9,r+7] ∧
      6 ≤ U ∧ columnSum f U 0 = 18 ∧ carry (columnSum f U) U = 1 ∧
      V = U+1 ∧ L = U+3 ∧
      (wordPrefix (columnSum a V) 5,wordPrefix (columnSum f U) 5) ∈
        ([([9,16,11,9,12],[18,7,4,5,7]),([9,16,11,9,12],[18,7,4,5,16]),([9,16,11,9,12],[18,7,4,14,7]),([9,16,11,9,12],[18,7,4,14,16]),([9,16,11,9,12],[18,7,13,5,7]),([9,16,11,9,12],[18,7,13,5,16]),([9,16,11,9,12],[18,7,13,14,7]),([9,16,11,9,12],[18,7,13,14,16]),([9,16,11,9,12],[18,16,4,5,7]),([9,16,11,9,12],[18,16,4,5,16]),([9,16,11,9,12],[18,16,4,14,7]),([9,16,11,9,12],[18,16,4,14,16]),([9,16,11,9,12],[18,16,13,5,7]),([9,16,11,9,12],[18,16,13,5,16]),([9,16,11,9,12],[18,16,13,14,7]),([9,16,11,9,12],[18,16,13,14,16]),([9,16,11,9,13],[18,7,4,5,8]),([9,16,11,9,13],[18,7,4,5,17]),([9,16,11,9,13],[18,7,4,14,8]),([9,16,11,9,13],[18,7,4,14,17]),([9,16,11,9,13],[18,7,13,5,8]),([9,16,11,9,13],[18,7,13,5,17]),([9,16,11,9,13],[18,7,13,14,8]),([9,16,11,9,13],[18,7,13,14,17]),([9,16,11,9,13],[18,16,4,5,8]),([9,16,11,9,13],[18,16,4,5,17]),([9,16,11,9,13],[18,16,4,14,8]),([9,16,11,9,13],[18,16,4,14,17]),([9,16,11,9,13],[18,16,13,5,8]),([9,16,11,9,13],[18,16,13,5,17]),([9,16,11,9,13],[18,16,13,14,8]),([9,16,11,9,13],[18,16,13,14,17]),([9,16,11,9,14],[18,7,4,5,9]),([9,16,11,9,14],[18,7,4,5,18]),([9,16,11,9,14],[18,7,4,14,18]),([9,16,11,9,14],[18,7,13,5,9]),([9,16,11,9,14],[18,7,13,5,18]),([9,16,11,9,14],[18,7,13,14,18]),([9,16,11,9,14],[18,16,4,5,9]),([9,16,11,9,14],[18,16,4,5,18]),([9,16,11,9,14],[18,16,4,14,18]),([9,16,11,9,14],[18,16,13,5,9]),([9,16,11,9,14],[18,16,13,5,18]),([9,16,11,9,14],[18,16,13,14,18]),([9,16,11,9,15],[18,7,4,5,9]),([9,16,11,9,15],[18,7,13,5,9]),([9,16,11,9,15],[18,16,4,5,9]),([9,16,11,9,15],[18,16,13,5,9])] : List (Word × Word)) ∧
      6 ≤ B ∧ U = B ∧ columnSum b B 0 = 9 ∧
      carry (columnSum b B) B = 0 ∧ carry (columnSum b B) (B-1) = 0 ∧
      [carry (columnSum b B) B,carry (columnSum f U) U,
        carry (columnSum a V) V,carry (columnSum e W) W] = [0,1,1,1]) ∧
    (6 ≤ C ∧ 6 ≤ B ∧ U = B ∧ B = C ∧
      carry (columnSum c C) C = 0 ∧ carry (columnSum b B) B = 0 ∧
      columnSum f U 0 = 18 ∧ columnSum b B 0 = 9 ∧ columnSum c C 0 = 4 ∧
      (wordPrefix (columnSum f U) 5,wordPrefix (columnSum b B) 5,
        wordPrefix (columnSum c C) 5) ∈ ([([18,7,4,5,7],[9,3,12,2,3],[4,11,15,10,11]),([18,16,13,5,7],[9,8,6,12,13],[4,14,2,16,6]),([18,16,13,5,16],[9,8,6,12,17],[4,14,2,16,8]),([18,7,4,5,8],[9,3,12,2,4],[4,11,15,10,11]),([18,16,13,5,8],[9,8,6,12,13],[4,14,2,16,6]),([18,16,13,5,17],[9,8,6,12,18],[4,14,2,16,8]),([18,7,4,5,9],[9,3,12,2,4],[4,11,15,10,11]),([18,16,4,5,9],[9,8,2,2,9],[4,14,0,11,9]),([18,16,4,14,18],[9,8,2,7,9],[4,14,0,13,14]),([18,16,13,5,9],[9,8,6,12,14],[4,14,2,16,6]),([18,16,13,5,18],[9,8,6,12,18],[4,14,2,16,8])] : List (Word × Word × Word))) ∧
    L = C+3 ∧
    [carry (columnSum c C) C,carry (columnSum b B) B,carry (columnSum f U) U,
      carry (columnSum a V) V,carry (columnSum e W) W] = [0,0,1,1,1] ∧
    (wordPrefix (columnSum a V) 5,wordPrefix (columnSum f U) 5,
      wordPrefix (columnSum b B) 5,wordPrefix (columnSum c C) 5) ∈ ([([9,16,11,9,12],[18,7,4,5,7],[9,3,12,2,3],[4,11,15,10,11]),([9,16,11,9,12],[18,16,13,5,7],[9,8,6,12,13],[4,14,2,16,6]),([9,16,11,9,12],[18,16,13,5,16],[9,8,6,12,17],[4,14,2,16,8]),([9,16,11,9,13],[18,7,4,5,8],[9,3,12,2,4],[4,11,15,10,11]),([9,16,11,9,13],[18,16,13,5,8],[9,8,6,12,13],[4,14,2,16,6]),([9,16,11,9,13],[18,16,13,5,17],[9,8,6,12,18],[4,14,2,16,8]),([9,16,11,9,14],[18,7,4,5,9],[9,3,12,2,4],[4,11,15,10,11]),([9,16,11,9,14],[18,16,4,5,9],[9,8,2,2,9],[4,14,0,11,9]),([9,16,11,9,14],[18,16,4,14,18],[9,8,2,7,9],[4,14,0,13,14]),([9,16,11,9,14],[18,16,13,5,9],[9,8,6,12,14],[4,14,2,16,6]),([9,16,11,9,14],[18,16,13,5,18],[9,8,6,12,18],[4,14,2,16,8]),([9,16,11,9,15],[18,7,4,5,9],[9,3,12,2,4],[4,11,15,10,11]),([9,16,11,9,15],[18,16,4,5,9],[9,8,2,2,9],[4,14,0,11,9]),([9,16,11,9,15],[18,16,13,5,9],[9,8,6,12,14],[4,14,2,16,6])] : List (Word × Word × Word × Word))) ∧
    (wordPrefix (columnSum f U) 5,wordPrefix (columnSum b B) 5,
      wordPrefix (columnSum c C) 5) ∈ ([([18,7,4,5,7],[9,3,12,2,3],[4,11,15,10,11]),([18,16,13,5,7],[9,8,6,12,13],[4,14,2,16,6]),([18,16,13,5,16],[9,8,6,12,17],[4,14,2,16,8]),([18,7,4,5,8],[9,3,12,2,4],[4,11,15,10,11]),([18,16,13,5,8],[9,8,6,12,13],[4,14,2,16,6]),([18,16,13,5,17],[9,8,6,12,18],[4,14,2,16,8]),([18,7,4,5,9],[9,3,12,2,4],[4,11,15,10,11]),([18,16,13,5,9],[9,8,6,12,14],[4,14,2,16,6]),([18,16,13,5,18],[9,8,6,12,18],[4,14,2,16,8])] : List (Word × Word × Word)) ∧
    (wordPrefix (columnSum a V) 5,wordPrefix (columnSum f U) 5,
      wordPrefix (columnSum b B) 5,wordPrefix (columnSum c C) 5) ∈ ([([9,16,11,9,12],[18,7,4,5,7],[9,3,12,2,3],[4,11,15,10,11]),([9,16,11,9,12],[18,16,13,5,7],[9,8,6,12,13],[4,14,2,16,6]),([9,16,11,9,12],[18,16,13,5,16],[9,8,6,12,17],[4,14,2,16,8]),([9,16,11,9,13],[18,7,4,5,8],[9,3,12,2,4],[4,11,15,10,11]),([9,16,11,9,13],[18,16,13,5,8],[9,8,6,12,13],[4,14,2,16,6]),([9,16,11,9,13],[18,16,13,5,17],[9,8,6,12,18],[4,14,2,16,8]),([9,16,11,9,14],[18,7,4,5,9],[9,3,12,2,4],[4,11,15,10,11]),([9,16,11,9,14],[18,16,13,5,9],[9,8,6,12,14],[4,14,2,16,6]),([9,16,11,9,14],[18,16,13,5,18],[9,8,6,12,18],[4,14,2,16,8]),([9,16,11,9,15],[18,7,4,5,9],[9,3,12,2,4],[4,11,15,10,11]),([9,16,11,9,15],[18,16,13,5,9],[9,8,6,12,14],[4,14,2,16,6])] : List (Word × Word × Word × Word)) ∧
    columnSum f U 3 = 5 ∧
    ((columnSum f U 1 = 7 ∧ columnSum f U 2 = 4) ∨
      (columnSum f U 1 = 16 ∧ columnSum f U 2 = 13))) ∧
    13 ≤ L ∧
    ∃ (j : Nat → Nat) (J : Nat),
      Canonical (orbit 196 (t-6)) j J ∧
      ((columnSum f U 1 = 7 ∧ columnSum f U 2 = 4 ∧
        wordPrefix (columnSum c C) 5 = [4,11,15,10,11] ∧
        9 ≤ J ∧ C = J+1 ∧ L = J+4 ∧
        wordPrefix (columnSum j J) 5 ∈ ([[13,7,8,2,9],[13,7,8,2,18],[13,7,8,11,18],[13,7,17,2,9],[13,7,17,2,18],[13,7,17,11,18],[13,16,8,2,9],[13,16,8,2,18],[13,16,8,11,18],[13,16,17,2,9],[13,16,17,2,18],[13,16,17,11,18]] : List Word) ∧
        carry (columnSum j J) J = 1 ∧
        [carry (columnSum j J) J,carry (columnSum c C) C,
          carry (columnSum b B) B,carry (columnSum f U) U,
          carry (columnSum a V) V,carry (columnSum e W) W] = [1,0,0,1,1,1]) ∨
      ∃ (g h : Nat → Nat) (G H : Nat),
        Canonical (orbit 196 (t-7)) g G ∧
        Canonical (orbit 196 (t-8)) h H ∧
        columnSum f U 1 = 16 ∧ columnSum f U 2 = 13 ∧
        6 ≤ J ∧ 6 ≤ G ∧ 9 ≤ H ∧ J = C ∧ G = J ∧ G = H+1 ∧ L = H+4 ∧
        ((wordPrefix (columnSum c C) 5 = [4,14,2,16,6] ∧
          wordPrefix (columnSum j J) 5 = [2,7,1,8,3]) ∨
         (wordPrefix (columnSum c C) 5 = [4,14,2,16,8] ∧
          wordPrefix (columnSum j J) 5 = [2,7,1,8,4])) ∧
        wordPrefix (columnSum g G) 5 = [1,3,10,13,11] ∧
        wordPrefix (columnSum h H) 5 ∈ ([[10,2,8,5,6],[10,2,8,5,15],[10,2,8,14,6],[10,2,8,14,15],[10,2,17,5,6],[10,2,17,5,15],[10,2,17,14,6],[10,2,17,14,15],[10,11,8,5,6],[10,11,8,5,15],[10,11,8,14,6],[10,11,8,14,15],[10,11,17,5,6],[10,11,17,5,15],[10,11,17,14,6],[10,11,17,14,15]] : List Word) ∧
        carry (columnSum h H) H = 1 ∧ carry (columnSum g G) G = 0 ∧
        carry (columnSum j J) J = 0 ∧
        [carry (columnSum h H) H,carry (columnSum g G) G,carry (columnSum j J) J,
          carry (columnSum c C) C,carry (columnSum b B) B,carry (columnSum f U) U,
          carry (columnSum a V) V,carry (columnSum e W) W] = [1,0,0,0,0,1,1,1])) ∧
    (columnSum b B 4 = 13 → wordPrefix (columnSum c C) 5 ≠ [4,14,2,16,6])) ∧
    (r = 6 → wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →
      (carry (columnSum c C) 5 = 0 ∧ backCarry (columnSum c C) C 5 = 1 ∧
        carry (columnSum b B) 5 = 1 ∧ backCarry (columnSum b B) B 5 = 0) ∧
      (9 ≤ (columnSum c C 5) ∧ (columnSum c C 5) ≤ 14 ∧
  (((columnSum c C 5) = 9 ∧ (columnSum b B 5) = 9 ∧ (columnSum f U 5) = 9 ∧ (backCarry (columnSum c C) C 6) = 1 ∧ (backCarry (columnSum b B) B 6) = 0 ∧ (carry (columnSum c C) 6) = 0 ∧ (carry (columnSum b B) 6) = 1) ∨
   (10 ≤ (columnSum c C 5) ∧ (columnSum c C 5) ≤ 13 ∧ (columnSum b B 5)+20 = 2*(columnSum c C 5)+(backCarry (columnSum c C) C 6) ∧
    (columnSum f U 5) = 2*(columnSum b B 5)+1+(backCarry (columnSum b B) B 6) ∧ (carry (columnSum c C) 6) = 1 ∧ (carry (columnSum b B) 6) = 0) ∨
   ((columnSum c C 5) = 14 ∧ (columnSum b B 5) = 8+(backCarry (columnSum c C) C 6) ∧ (backCarry (columnSum c C) C 6)+(backCarry (columnSum b B) B 6) ≤ 1 ∧
    (columnSum f U 5)+8*(backCarry (columnSum c C) C 6) = 17+(backCarry (columnSum b B) B 6) ∧ (carry (columnSum c C) 6) = 1 ∧ (carry (columnSum b B) 6) = (backCarry (columnSum c C) C 6)))))) ∧
    (r = 6 → columnSum d L 5 = 14 →
      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →
      columnSum a V 5 = 14 ∧ columnSum e W 5 = 9 ∧
      ∃ (j k : Nat → Nat) (J K : Nat),
        Canonical (orbit 196 (t-6)) j J ∧
        Canonical (orbit 196 (t-7)) k K ∧
        J = C ∧ K = J ∧
        wordPrefix (columnSum j J) 5 = [2,7,1,8,4] ∧
        wordPrefix (columnSum k K) 5 = [1,3,10,13,11] ∧
        carry (columnSum j J) J = 0 ∧ carry (columnSum k K) K = 0 ∧
        columnSum k K 5 = 12 ∧
        carry (columnSum k K) 6 = 1 ∧ carry (columnSum j J) 6 = 0 ∧
        carry (columnSum c C) 6 = 1 ∧ carry (columnSum b B) 6 = 0 ∧
        backCarry (columnSum j J) J 6 = 1 ∧
        ((columnSum f U 5 = 6 ∧ columnSum j J 5 = 5 ∧
          columnSum c C 5 = 11 ∧ columnSum b B 5 = 2 ∧
          backCarry (columnSum k K) K 6 = 0 ∧
          backCarry (columnSum c C) C 6 = 0 ∧
          backCarry (columnSum b B) B 6 = 1) ∨
         (columnSum f U 5 = 15 ∧ columnSum j J 5 = 6 ∧
          columnSum c C 5 = 13 ∧ columnSum b B 5 = 7 ∧
          backCarry (columnSum k K) K 6 = 1 ∧
          backCarry (columnSum c C) C 6 = 1 ∧
          backCarry (columnSum b B) B 6 = 0)))) ∧
    (r = 6 → columnSum d L 5 = 14 →
      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →
      columnSum a V 5 = 14 ∧ columnSum e W 5 = 9 ∧
      ∃ (j k : Nat → Nat) (J K : Nat),
        (Canonical (orbit 196 (t-6)) j J ∧
        Canonical (orbit 196 (t-7)) k K ∧
        J = C ∧ K = J ∧
        wordPrefix (columnSum j J) 5 = [2,7,1,8,4] ∧
        wordPrefix (columnSum k K) 5 = [1,3,10,13,11] ∧
        carry (columnSum j J) J = 0 ∧ carry (columnSum k K) K = 0 ∧
        columnSum k K 5 = 12 ∧
        carry (columnSum k K) 6 = 1 ∧ carry (columnSum j J) 6 = 0 ∧
        carry (columnSum c C) 6 = 1 ∧ carry (columnSum b B) 6 = 0 ∧
        backCarry (columnSum j J) J 6 = 1 ∧
        ((columnSum f U 5 = 6 ∧ columnSum j J 5 = 5 ∧
          columnSum c C 5 = 11 ∧ columnSum b B 5 = 2 ∧
          backCarry (columnSum k K) K 6 = 0 ∧
          backCarry (columnSum c C) C 6 = 0 ∧
          backCarry (columnSum b B) B 6 = 1) ∨
         (columnSum f U 5 = 15 ∧ columnSum j J 5 = 6 ∧
          columnSum c C 5 = 13 ∧ columnSum b B 5 = 7 ∧
          backCarry (columnSum k K) K 6 = 1 ∧
          backCarry (columnSum c C) C 6 = 1 ∧
          backCarry (columnSum b B) B 6 = 0))) ∧
        ∃ (m : Nat → Nat) (N : Nat),
          Canonical (orbit 196 (t-8)) m N ∧
          K = N+1 ∧ L = N+4 ∧ 13 ≤ N ∧ 17 ≤ L ∧
          wordPrefix (columnSum m N) 5 ∈ [[10,2,8,5,6],[10,2,8,5,15],[10,2,8,14,6],[10,2,8,14,15],[10,2,17,5,6],[10,2,17,5,15],[10,2,17,14,6],[10,2,17,14,15],[10,11,8,5,6],[10,11,8,5,15],[10,11,8,14,6],[10,11,8,14,15],[10,11,17,5,6],[10,11,17,5,15],[10,11,17,14,6],[10,11,17,14,15]] ∧
          carry (columnSum m N) N = 1 ∧
          (∀ i, i < K → nextColumns (columnSum m N) N i = columnSum k K i) ∧
          carry (columnSum m N) 5 = backCarry (columnSum m N) N 4 ∧
          columnSum m N 5 = 6 + 9 * backCarry (columnSum m N) N 5 ∧
          carry (columnSum m N) 6 = backCarry (columnSum m N) N 5 ∧
          ((columnSum m N 5 = 6 ∧ carry (columnSum m N) 6 = 0 ∧
            backCarry (columnSum m N) N 5 = 0) ∨
           (columnSum m N 5 = 15 ∧ carry (columnSum m N) 6 = 1 ∧
            backCarry (columnSum m N) N 5 = 1)))) ∧
    (r = 6 → columnSum d L 5 = 14 →
      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →
      columnSum a V 5 = 14 ∧ columnSum e W 5 = 9 ∧
      ∃ (j k : Nat → Nat) (J K : Nat),
        (Canonical (orbit 196 (t-6)) j J ∧
        Canonical (orbit 196 (t-7)) k K ∧
        J = C ∧ K = J ∧
        wordPrefix (columnSum j J) 5 = [2,7,1,8,4] ∧
        wordPrefix (columnSum k K) 5 = [1,3,10,13,11] ∧
        carry (columnSum j J) J = 0 ∧ carry (columnSum k K) K = 0 ∧
        columnSum k K 5 = 12 ∧
        carry (columnSum k K) 6 = 1 ∧ carry (columnSum j J) 6 = 0 ∧
        carry (columnSum c C) 6 = 1 ∧ carry (columnSum b B) 6 = 0 ∧
        backCarry (columnSum j J) J 6 = 1 ∧
        ((columnSum f U 5 = 6 ∧ columnSum j J 5 = 5 ∧
          columnSum c C 5 = 11 ∧ columnSum b B 5 = 2 ∧
          backCarry (columnSum k K) K 6 = 0 ∧
          backCarry (columnSum c C) C 6 = 0 ∧
          backCarry (columnSum b B) B 6 = 1) ∨
         (columnSum f U 5 = 15 ∧ columnSum j J 5 = 6 ∧
          columnSum c C 5 = 13 ∧ columnSum b B 5 = 7 ∧
          backCarry (columnSum k K) K 6 = 1 ∧
          backCarry (columnSum c C) C 6 = 1 ∧
          backCarry (columnSum b B) B 6 = 0))) ∧
        ∃ (m : Nat → Nat) (N : Nat),
          (Canonical (orbit 196 (t-8)) m N ∧
          K = N+1 ∧ L = N+4 ∧ 13 ≤ N ∧ 17 ≤ L ∧
          wordPrefix (columnSum m N) 5 ∈ [[10,2,8,5,6],[10,2,8,5,15],[10,2,8,14,6],[10,2,8,14,15],[10,2,17,5,6],[10,2,17,5,15],[10,2,17,14,6],[10,2,17,14,15],[10,11,8,5,6],[10,11,8,5,15],[10,11,8,14,6],[10,11,8,14,15],[10,11,17,5,6],[10,11,17,5,15],[10,11,17,14,6],[10,11,17,14,15]] ∧
          carry (columnSum m N) N = 1 ∧
          (∀ i, i < K → nextColumns (columnSum m N) N i = columnSum k K i) ∧
          carry (columnSum m N) 5 = backCarry (columnSum m N) N 4 ∧
          columnSum m N 5 = 6 + 9 * backCarry (columnSum m N) N 5 ∧
          carry (columnSum m N) 6 = backCarry (columnSum m N) N 5 ∧
          ((columnSum m N 5 = 6 ∧ carry (columnSum m N) 6 = 0 ∧
            backCarry (columnSum m N) N 5 = 0) ∨
           (columnSum m N 5 = 15 ∧ carry (columnSum m N) 6 = 1 ∧
            backCarry (columnSum m N) N 5 = 1))) ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,6] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,15] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,11,17,14,15] ∧
          (columnSum m N 2 = 17 → columnSum m N 3 = 14 →
            wordPrefix (columnSum m N) 5 = [10,11,17,14,6]) ∧
          ∃ (s : Nat → Nat) (P : Nat),
            Canonical (orbit 196 (t-9)) s P ∧ 12 ≤ P ∧
            (∀ i, i < N → nextColumns (columnSum s P) P i = columnSum m N i) ∧
            wordPrefix (columnSum s P) 6 ∈
              SevenColumn.prefixPredecessors (wordPrefix (columnSum m N) 6) ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,6] ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,15] ∧
            ((columnSum s P 0 = 5 ∧ carry (columnSum s P) P = 0 ∧ P = N ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 0) ∨
             (columnSum s P 0 = 9 ∧ carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 1 ∧
              columnSum m N 1 = 2 ∧ columnSum m N 2 = 8 ∧
              ((columnSum m N 3 = 5 ∧ columnSum m N 4 = 6) ∨
               (columnSum m N 3 = 14 ∧ columnSum m N 4 = 15)))))) ∧
    (r = 6 → columnSum d L 5 = 14 →
      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →
      columnSum a V 5 = 14 ∧ columnSum e W 5 = 9 ∧
      ∃ (j k : Nat → Nat) (J K : Nat),
        (Canonical (orbit 196 (t-6)) j J ∧
        Canonical (orbit 196 (t-7)) k K ∧
        J = C ∧ K = J ∧
        wordPrefix (columnSum j J) 5 = [2,7,1,8,4] ∧
        wordPrefix (columnSum k K) 5 = [1,3,10,13,11] ∧
        carry (columnSum j J) J = 0 ∧ carry (columnSum k K) K = 0 ∧
        columnSum k K 5 = 12 ∧
        carry (columnSum k K) 6 = 1 ∧ carry (columnSum j J) 6 = 0 ∧
        carry (columnSum c C) 6 = 1 ∧ carry (columnSum b B) 6 = 0 ∧
        backCarry (columnSum j J) J 6 = 1 ∧
        ((columnSum f U 5 = 6 ∧ columnSum j J 5 = 5 ∧
          columnSum c C 5 = 11 ∧ columnSum b B 5 = 2 ∧
          backCarry (columnSum k K) K 6 = 0 ∧
          backCarry (columnSum c C) C 6 = 0 ∧
          backCarry (columnSum b B) B 6 = 1) ∨
         (columnSum f U 5 = 15 ∧ columnSum j J 5 = 6 ∧
          columnSum c C 5 = 13 ∧ columnSum b B 5 = 7 ∧
          backCarry (columnSum k K) K 6 = 1 ∧
          backCarry (columnSum c C) C 6 = 1 ∧
          backCarry (columnSum b B) B 6 = 0))) ∧
        ∃ (m : Nat → Nat) (N : Nat),
          (Canonical (orbit 196 (t-8)) m N ∧
          K = N+1 ∧ L = N+4 ∧ 13 ≤ N ∧ 17 ≤ L ∧
          wordPrefix (columnSum m N) 5 ∈ [[10,2,8,5,6],[10,2,8,5,15],[10,2,8,14,6],[10,2,8,14,15],[10,2,17,5,6],[10,2,17,5,15],[10,2,17,14,6],[10,2,17,14,15],[10,11,8,5,6],[10,11,8,5,15],[10,11,8,14,6],[10,11,8,14,15],[10,11,17,5,6],[10,11,17,5,15],[10,11,17,14,6],[10,11,17,14,15]] ∧
          carry (columnSum m N) N = 1 ∧
          (∀ i, i < K → nextColumns (columnSum m N) N i = columnSum k K i) ∧
          carry (columnSum m N) 5 = backCarry (columnSum m N) N 4 ∧
          columnSum m N 5 = 6 + 9 * backCarry (columnSum m N) N 5 ∧
          carry (columnSum m N) 6 = backCarry (columnSum m N) N 5 ∧
          ((columnSum m N 5 = 6 ∧ carry (columnSum m N) 6 = 0 ∧
            backCarry (columnSum m N) N 5 = 0) ∨
           (columnSum m N 5 = 15 ∧ carry (columnSum m N) 6 = 1 ∧
            backCarry (columnSum m N) N 5 = 1))) ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,6] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,15] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,11,17,14,15] ∧
          (columnSum m N 2 = 17 → columnSum m N 3 = 14 →
            wordPrefix (columnSum m N) 5 = [10,11,17,14,6]) ∧
          ∃ (s : Nat → Nat) (P : Nat),
            (Canonical (orbit 196 (t-9)) s P ∧ 12 ≤ P ∧
            (∀ i, i < N → nextColumns (columnSum s P) P i = columnSum m N i) ∧
            wordPrefix (columnSum s P) 6 ∈
              SevenColumn.prefixPredecessors (wordPrefix (columnSum m N) 6) ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,6] ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,15] ∧
            ((columnSum s P 0 = 5 ∧ carry (columnSum s P) P = 0 ∧ P = N ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 0) ∨
             (columnSum s P 0 = 9 ∧ carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 1 ∧
              columnSum m N 1 = 2 ∧ columnSum m N 2 = 8 ∧
              ((columnSum m N 3 = 5 ∧ columnSum m N 4 = 6) ∨
               (columnSum m N 3 = 14 ∧ columnSum m N 4 = 15))))) ∧
            (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6) ∈ [([10,2,8,14,15,15],[9,12,5,9,6,9]),([10,2,8,14,15,15],[9,12,5,9,6,18]),([10,11,8,5,6,6],[5,5,14,2,3,3]),([10,11,8,5,6,15],[5,5,14,2,3,7]),([10,11,8,5,15,6],[5,5,14,2,7,13]),([10,11,8,5,15,15],[5,5,14,2,7,17])] ∧
            ((columnSum m N 1 = 2 ∧
              carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              columnSum m N 5 = 15 ∧
              (columnSum s P 5 = 9 ∨ columnSum s P 5 = 18)) ∨
             (columnSum m N 1 = 11 ∧
              carry (columnSum s P) P = 0 ∧ P = N)))) ∧
    (r = 6 → columnSum d L 5 = 14 →
      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →
      columnSum a V 5 = 14 ∧ columnSum e W 5 = 9 ∧
      ∃ (j k : Nat → Nat) (J K : Nat),
        (Canonical (orbit 196 (t-6)) j J ∧
        Canonical (orbit 196 (t-7)) k K ∧
        J = C ∧ K = J ∧
        wordPrefix (columnSum j J) 5 = [2,7,1,8,4] ∧
        wordPrefix (columnSum k K) 5 = [1,3,10,13,11] ∧
        carry (columnSum j J) J = 0 ∧ carry (columnSum k K) K = 0 ∧
        columnSum k K 5 = 12 ∧
        carry (columnSum k K) 6 = 1 ∧ carry (columnSum j J) 6 = 0 ∧
        carry (columnSum c C) 6 = 1 ∧ carry (columnSum b B) 6 = 0 ∧
        backCarry (columnSum j J) J 6 = 1 ∧
        ((columnSum f U 5 = 6 ∧ columnSum j J 5 = 5 ∧
          columnSum c C 5 = 11 ∧ columnSum b B 5 = 2 ∧
          backCarry (columnSum k K) K 6 = 0 ∧
          backCarry (columnSum c C) C 6 = 0 ∧
          backCarry (columnSum b B) B 6 = 1) ∨
         (columnSum f U 5 = 15 ∧ columnSum j J 5 = 6 ∧
          columnSum c C 5 = 13 ∧ columnSum b B 5 = 7 ∧
          backCarry (columnSum k K) K 6 = 1 ∧
          backCarry (columnSum c C) C 6 = 1 ∧
          backCarry (columnSum b B) B 6 = 0))) ∧
        ∃ (m : Nat → Nat) (N : Nat),
          (Canonical (orbit 196 (t-8)) m N ∧
          K = N+1 ∧ L = N+4 ∧ 13 ≤ N ∧ 17 ≤ L ∧
          wordPrefix (columnSum m N) 5 ∈ [[10,2,8,5,6],[10,2,8,5,15],[10,2,8,14,6],[10,2,8,14,15],[10,2,17,5,6],[10,2,17,5,15],[10,2,17,14,6],[10,2,17,14,15],[10,11,8,5,6],[10,11,8,5,15],[10,11,8,14,6],[10,11,8,14,15],[10,11,17,5,6],[10,11,17,5,15],[10,11,17,14,6],[10,11,17,14,15]] ∧
          carry (columnSum m N) N = 1 ∧
          (∀ i, i < K → nextColumns (columnSum m N) N i = columnSum k K i) ∧
          carry (columnSum m N) 5 = backCarry (columnSum m N) N 4 ∧
          columnSum m N 5 = 6 + 9 * backCarry (columnSum m N) N 5 ∧
          carry (columnSum m N) 6 = backCarry (columnSum m N) N 5 ∧
          ((columnSum m N 5 = 6 ∧ carry (columnSum m N) 6 = 0 ∧
            backCarry (columnSum m N) N 5 = 0) ∨
           (columnSum m N 5 = 15 ∧ carry (columnSum m N) 6 = 1 ∧
            backCarry (columnSum m N) N 5 = 1))) ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,6] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,15] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,11,17,14,15] ∧
          (columnSum m N 2 = 17 → columnSum m N 3 = 14 →
            wordPrefix (columnSum m N) 5 = [10,11,17,14,6]) ∧
          ∃ (s : Nat → Nat) (P : Nat),
            ((Canonical (orbit 196 (t-9)) s P ∧ 12 ≤ P ∧
            (∀ i, i < N → nextColumns (columnSum s P) P i = columnSum m N i) ∧
            wordPrefix (columnSum s P) 6 ∈
              SevenColumn.prefixPredecessors (wordPrefix (columnSum m N) 6) ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,6] ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,15] ∧
            ((columnSum s P 0 = 5 ∧ carry (columnSum s P) P = 0 ∧ P = N ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 0) ∨
             (columnSum s P 0 = 9 ∧ carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 1 ∧
              columnSum m N 1 = 2 ∧ columnSum m N 2 = 8 ∧
              ((columnSum m N 3 = 5 ∧ columnSum m N 4 = 6) ∨
               (columnSum m N 3 = 14 ∧ columnSum m N 4 = 15))))) ∧
            (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6) ∈ [([10,2,8,14,15,15],[9,12,5,9,6,9]),([10,2,8,14,15,15],[9,12,5,9,6,18]),([10,11,8,5,6,6],[5,5,14,2,3,3]),([10,11,8,5,6,15],[5,5,14,2,3,7]),([10,11,8,5,15,6],[5,5,14,2,7,13]),([10,11,8,5,15,15],[5,5,14,2,7,17])] ∧
            ((columnSum m N 1 = 2 ∧
              carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              columnSum m N 5 = 15 ∧
              (columnSum s P 5 = 9 ∨ columnSum s P 5 = 18)) ∨
             (columnSum m N 1 = 11 ∧
              carry (columnSum s P) P = 0 ∧ P = N))) ∧
            ∃ (v : Nat → Nat) (R : Nat),
              Canonical (orbit 196 (t-10)) v R ∧ 11 ≤ R ∧ R ≤ P ∧
              (∀ i, i < P → nextColumns (columnSum v R) R i = columnSum s P i) ∧
              columnSum s P 5 ≠ 9 ∧
              (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                wordPrefix (columnSum v R) 6) ∈ [([10,2,8,14,15,15],[9,12,5,9,6,18],[18,12,11,16,9,8]),([10,11,8,5,6,6],[5,5,14,2,3,3],[2,12,16,10,11,1]),([10,11,8,5,6,15],[5,5,14,2,3,7],[2,12,16,10,11,3]),([10,11,8,5,15,6],[5,5,14,2,7,13],[2,12,16,10,13,6]),([10,11,8,5,15,15],[5,5,14,2,7,17],[2,12,16,10,13,8])] ∧
              ((columnSum m N 1 = 2 ∧ columnSum s P 5 = 18 ∧
                carry (columnSum v R) R = 1 ∧ P = R+1 ∧ N = R+2) ∨
               (columnSum m N 1 = 11 ∧
                carry (columnSum v R) R = 0 ∧ P = R ∧ N = R)))) ∧
    (r = 6 → columnSum d L 5 = 14 →
      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →
      columnSum a V 5 = 14 ∧ columnSum e W 5 = 9 ∧
      ∃ (j k : Nat → Nat) (J K : Nat),
        (Canonical (orbit 196 (t-6)) j J ∧
        Canonical (orbit 196 (t-7)) k K ∧
        J = C ∧ K = J ∧
        wordPrefix (columnSum j J) 5 = [2,7,1,8,4] ∧
        wordPrefix (columnSum k K) 5 = [1,3,10,13,11] ∧
        carry (columnSum j J) J = 0 ∧ carry (columnSum k K) K = 0 ∧
        columnSum k K 5 = 12 ∧
        carry (columnSum k K) 6 = 1 ∧ carry (columnSum j J) 6 = 0 ∧
        carry (columnSum c C) 6 = 1 ∧ carry (columnSum b B) 6 = 0 ∧
        backCarry (columnSum j J) J 6 = 1 ∧
        ((columnSum f U 5 = 6 ∧ columnSum j J 5 = 5 ∧
          columnSum c C 5 = 11 ∧ columnSum b B 5 = 2 ∧
          backCarry (columnSum k K) K 6 = 0 ∧
          backCarry (columnSum c C) C 6 = 0 ∧
          backCarry (columnSum b B) B 6 = 1) ∨
         (columnSum f U 5 = 15 ∧ columnSum j J 5 = 6 ∧
          columnSum c C 5 = 13 ∧ columnSum b B 5 = 7 ∧
          backCarry (columnSum k K) K 6 = 1 ∧
          backCarry (columnSum c C) C 6 = 1 ∧
          backCarry (columnSum b B) B 6 = 0))) ∧
        ∃ (m : Nat → Nat) (N : Nat),
          (Canonical (orbit 196 (t-8)) m N ∧
          K = N+1 ∧ L = N+4 ∧ 13 ≤ N ∧ 17 ≤ L ∧
          wordPrefix (columnSum m N) 5 ∈ [[10,2,8,5,6],[10,2,8,5,15],[10,2,8,14,6],[10,2,8,14,15],[10,2,17,5,6],[10,2,17,5,15],[10,2,17,14,6],[10,2,17,14,15],[10,11,8,5,6],[10,11,8,5,15],[10,11,8,14,6],[10,11,8,14,15],[10,11,17,5,6],[10,11,17,5,15],[10,11,17,14,6],[10,11,17,14,15]] ∧
          carry (columnSum m N) N = 1 ∧
          (∀ i, i < K → nextColumns (columnSum m N) N i = columnSum k K i) ∧
          carry (columnSum m N) 5 = backCarry (columnSum m N) N 4 ∧
          columnSum m N 5 = 6 + 9 * backCarry (columnSum m N) N 5 ∧
          carry (columnSum m N) 6 = backCarry (columnSum m N) N 5 ∧
          ((columnSum m N 5 = 6 ∧ carry (columnSum m N) 6 = 0 ∧
            backCarry (columnSum m N) N 5 = 0) ∨
           (columnSum m N 5 = 15 ∧ carry (columnSum m N) 6 = 1 ∧
            backCarry (columnSum m N) N 5 = 1))) ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,6] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,15] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,11,17,14,15] ∧
          (columnSum m N 2 = 17 → columnSum m N 3 = 14 →
            wordPrefix (columnSum m N) 5 = [10,11,17,14,6]) ∧
          ∃ (s : Nat → Nat) (P : Nat),
            ((Canonical (orbit 196 (t-9)) s P ∧ 12 ≤ P ∧
            (∀ i, i < N → nextColumns (columnSum s P) P i = columnSum m N i) ∧
            wordPrefix (columnSum s P) 6 ∈
              SevenColumn.prefixPredecessors (wordPrefix (columnSum m N) 6) ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,6] ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,15] ∧
            ((columnSum s P 0 = 5 ∧ carry (columnSum s P) P = 0 ∧ P = N ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 0) ∨
             (columnSum s P 0 = 9 ∧ carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 1 ∧
              columnSum m N 1 = 2 ∧ columnSum m N 2 = 8 ∧
              ((columnSum m N 3 = 5 ∧ columnSum m N 4 = 6) ∨
               (columnSum m N 3 = 14 ∧ columnSum m N 4 = 15))))) ∧
            (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6) ∈ [([10,2,8,14,15,15],[9,12,5,9,6,9]),([10,2,8,14,15,15],[9,12,5,9,6,18]),([10,11,8,5,6,6],[5,5,14,2,3,3]),([10,11,8,5,6,15],[5,5,14,2,3,7]),([10,11,8,5,15,6],[5,5,14,2,7,13]),([10,11,8,5,15,15],[5,5,14,2,7,17])] ∧
            ((columnSum m N 1 = 2 ∧
              carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              columnSum m N 5 = 15 ∧
              (columnSum s P 5 = 9 ∨ columnSum s P 5 = 18)) ∨
             (columnSum m N 1 = 11 ∧
              carry (columnSum s P) P = 0 ∧ P = N))) ∧
            ∃ (v : Nat → Nat) (R : Nat),
              (Canonical (orbit 196 (t-10)) v R ∧ 11 ≤ R ∧ R ≤ P ∧
              (∀ i, i < P → nextColumns (columnSum v R) R i = columnSum s P i) ∧
              columnSum s P 5 ≠ 9 ∧
              (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                wordPrefix (columnSum v R) 6) ∈ [([10,2,8,14,15,15],[9,12,5,9,6,18],[18,12,11,16,9,8]),([10,11,8,5,6,6],[5,5,14,2,3,3],[2,12,16,10,11,1]),([10,11,8,5,6,15],[5,5,14,2,3,7],[2,12,16,10,11,3]),([10,11,8,5,15,6],[5,5,14,2,7,13],[2,12,16,10,13,6]),([10,11,8,5,15,15],[5,5,14,2,7,17],[2,12,16,10,13,8])] ∧
              ((columnSum m N 1 = 2 ∧ columnSum s P 5 = 18 ∧
                carry (columnSum v R) R = 1 ∧ P = R+1 ∧ N = R+2) ∨
               (columnSum m N 1 = 11 ∧
                carry (columnSum v R) R = 0 ∧ P = R ∧ N = R))) ∧
              ∃ (w : Nat → Nat) (Q : Nat),
                Canonical (orbit 196 (t-11)) w Q ∧ Q = R ∧
                (∀ i, i < R → nextColumns (columnSum w Q) Q i = columnSum v R i) ∧
                carry (columnSum w Q) Q = 0 ∧
                (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                  wordPrefix (columnSum v R) 6, wordPrefix (columnSum w Q) 6) ∈
                  [([10,2,8,14,15,15],[9,12,5,9,6,18],[18,12,11,16,9,8],[9,6,5,18,4,4]),([10,11,8,5,6,6],[5,5,14,2,3,3],[2,12,16,10,11,1],[1,6,8,5,5,10]),([10,11,8,5,6,15],[5,5,14,2,3,7],[2,12,16,10,11,3],[1,6,8,5,5,11]),([10,11,8,5,15,6],[5,5,14,2,7,13],[2,12,16,10,13,6],[1,6,8,5,6,13]),([10,11,8,5,15,15],[5,5,14,2,7,17],[2,12,16,10,13,8],[1,6,8,5,6,14])])) ∧
    (r = 6 → columnSum d L 5 = 14 →
      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →
      columnSum a V 5 = 14 ∧ columnSum e W 5 = 9 ∧
      ∃ (j k : Nat → Nat) (J K : Nat),
        (Canonical (orbit 196 (t-6)) j J ∧
        Canonical (orbit 196 (t-7)) k K ∧
        J = C ∧ K = J ∧
        wordPrefix (columnSum j J) 5 = [2,7,1,8,4] ∧
        wordPrefix (columnSum k K) 5 = [1,3,10,13,11] ∧
        carry (columnSum j J) J = 0 ∧ carry (columnSum k K) K = 0 ∧
        columnSum k K 5 = 12 ∧
        carry (columnSum k K) 6 = 1 ∧ carry (columnSum j J) 6 = 0 ∧
        carry (columnSum c C) 6 = 1 ∧ carry (columnSum b B) 6 = 0 ∧
        backCarry (columnSum j J) J 6 = 1 ∧
        ((columnSum f U 5 = 6 ∧ columnSum j J 5 = 5 ∧
          columnSum c C 5 = 11 ∧ columnSum b B 5 = 2 ∧
          backCarry (columnSum k K) K 6 = 0 ∧
          backCarry (columnSum c C) C 6 = 0 ∧
          backCarry (columnSum b B) B 6 = 1) ∨
         (columnSum f U 5 = 15 ∧ columnSum j J 5 = 6 ∧
          columnSum c C 5 = 13 ∧ columnSum b B 5 = 7 ∧
          backCarry (columnSum k K) K 6 = 1 ∧
          backCarry (columnSum c C) C 6 = 1 ∧
          backCarry (columnSum b B) B 6 = 0))) ∧
        ∃ (m : Nat → Nat) (N : Nat),
          (Canonical (orbit 196 (t-8)) m N ∧
          K = N+1 ∧ L = N+4 ∧ 13 ≤ N ∧ 17 ≤ L ∧
          wordPrefix (columnSum m N) 5 ∈ [[10,2,8,5,6],[10,2,8,5,15],[10,2,8,14,6],[10,2,8,14,15],[10,2,17,5,6],[10,2,17,5,15],[10,2,17,14,6],[10,2,17,14,15],[10,11,8,5,6],[10,11,8,5,15],[10,11,8,14,6],[10,11,8,14,15],[10,11,17,5,6],[10,11,17,5,15],[10,11,17,14,6],[10,11,17,14,15]] ∧
          carry (columnSum m N) N = 1 ∧
          (∀ i, i < K → nextColumns (columnSum m N) N i = columnSum k K i) ∧
          carry (columnSum m N) 5 = backCarry (columnSum m N) N 4 ∧
          columnSum m N 5 = 6 + 9 * backCarry (columnSum m N) N 5 ∧
          carry (columnSum m N) 6 = backCarry (columnSum m N) N 5 ∧
          ((columnSum m N 5 = 6 ∧ carry (columnSum m N) 6 = 0 ∧
            backCarry (columnSum m N) N 5 = 0) ∨
           (columnSum m N 5 = 15 ∧ carry (columnSum m N) 6 = 1 ∧
            backCarry (columnSum m N) N 5 = 1))) ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,6] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,15] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,11,17,14,15] ∧
          (columnSum m N 2 = 17 → columnSum m N 3 = 14 →
            wordPrefix (columnSum m N) 5 = [10,11,17,14,6]) ∧
          ∃ (s : Nat → Nat) (P : Nat),
            ((Canonical (orbit 196 (t-9)) s P ∧ 12 ≤ P ∧
            (∀ i, i < N → nextColumns (columnSum s P) P i = columnSum m N i) ∧
            wordPrefix (columnSum s P) 6 ∈
              SevenColumn.prefixPredecessors (wordPrefix (columnSum m N) 6) ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,6] ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,15] ∧
            ((columnSum s P 0 = 5 ∧ carry (columnSum s P) P = 0 ∧ P = N ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 0) ∨
             (columnSum s P 0 = 9 ∧ carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 1 ∧
              columnSum m N 1 = 2 ∧ columnSum m N 2 = 8 ∧
              ((columnSum m N 3 = 5 ∧ columnSum m N 4 = 6) ∨
               (columnSum m N 3 = 14 ∧ columnSum m N 4 = 15))))) ∧
            (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6) ∈ [([10,2,8,14,15,15],[9,12,5,9,6,9]),([10,2,8,14,15,15],[9,12,5,9,6,18]),([10,11,8,5,6,6],[5,5,14,2,3,3]),([10,11,8,5,6,15],[5,5,14,2,3,7]),([10,11,8,5,15,6],[5,5,14,2,7,13]),([10,11,8,5,15,15],[5,5,14,2,7,17])] ∧
            ((columnSum m N 1 = 2 ∧
              carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              columnSum m N 5 = 15 ∧
              (columnSum s P 5 = 9 ∨ columnSum s P 5 = 18)) ∨
             (columnSum m N 1 = 11 ∧
              carry (columnSum s P) P = 0 ∧ P = N))) ∧
            ∃ (v : Nat → Nat) (R : Nat),
              (Canonical (orbit 196 (t-10)) v R ∧ 11 ≤ R ∧ R ≤ P ∧
              (∀ i, i < P → nextColumns (columnSum v R) R i = columnSum s P i) ∧
              columnSum s P 5 ≠ 9 ∧
              (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                wordPrefix (columnSum v R) 6) ∈ [([10,2,8,14,15,15],[9,12,5,9,6,18],[18,12,11,16,9,8]),([10,11,8,5,6,6],[5,5,14,2,3,3],[2,12,16,10,11,1]),([10,11,8,5,6,15],[5,5,14,2,3,7],[2,12,16,10,11,3]),([10,11,8,5,15,6],[5,5,14,2,7,13],[2,12,16,10,13,6]),([10,11,8,5,15,15],[5,5,14,2,7,17],[2,12,16,10,13,8])] ∧
              ((columnSum m N 1 = 2 ∧ columnSum s P 5 = 18 ∧
                carry (columnSum v R) R = 1 ∧ P = R+1 ∧ N = R+2) ∨
               (columnSum m N 1 = 11 ∧
                carry (columnSum v R) R = 0 ∧ P = R ∧ N = R))) ∧
              ∃ (w : Nat → Nat) (Q : Nat),
                (Canonical (orbit 196 (t-11)) w Q ∧ Q = R ∧
                (∀ i, i < R → nextColumns (columnSum w Q) Q i = columnSum v R i) ∧
                carry (columnSum w Q) Q = 0 ∧
                (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                  wordPrefix (columnSum v R) 6, wordPrefix (columnSum w Q) 6) ∈
                  [([10,2,8,14,15,15],[9,12,5,9,6,18],[18,12,11,16,9,8],[9,6,5,18,4,4]),([10,11,8,5,6,6],[5,5,14,2,3,3],[2,12,16,10,11,1],[1,6,8,5,5,10]),([10,11,8,5,6,15],[5,5,14,2,3,7],[2,12,16,10,11,3],[1,6,8,5,5,11]),([10,11,8,5,15,6],[5,5,14,2,7,13],[2,12,16,10,13,6],[1,6,8,5,6,13]),([10,11,8,5,15,15],[5,5,14,2,7,17],[2,12,16,10,13,8],[1,6,8,5,6,14])]) ∧
                (columnSum m N 1 = 11 →
                ∃ (x : Nat → Nat) (T : Nat),
                  Canonical (orbit 196 (t-12)) x T ∧ 12 ≤ T ∧
                  (∀ i, i < Q → nextColumns (columnSum x T) T i = columnSum w Q i) ∧
                  wordPrefix (columnSum x T) 6 ∈
                    SevenColumn.prefixPredecessors (wordPrefix (columnSum w Q) 6) ∧
                  wordPrefix (columnSum x T) 6 ∉
                    [[10,5,3,2,3,7],[10,5,3,2,3,16],[10,5,3,2,12,7],[10,5,3,11,12,7],[10,5,3,11,12,16],[10,5,12,2,3,7],[10,5,12,2,3,16],[10,5,12,2,12,7],[10,5,12,2,12,16],[10,14,3,2,12,16],[10,14,3,11,3,7],[10,14,3,11,3,16],[10,14,3,11,12,16],[10,14,12,2,3,7],[10,14,12,2,3,16],[10,14,12,2,12,7],[10,14,12,2,12,16],[10,14,12,11,3,7],[10,14,12,11,3,16],[10,14,12,11,12,7],[10,14,12,11,12,16],[10,5,3,2,3,8],[10,5,3,2,3,17],[10,5,3,2,12,8],[10,5,3,2,12,17],[10,5,3,11,12,8],[10,5,3,11,12,17],[10,5,12,2,3,8],[10,5,12,2,12,8],[10,5,12,2,12,17],[10,14,3,2,12,17],[10,14,3,11,3,8],[10,14,3,11,3,17],[10,14,3,11,12,17],[10,14,12,2,3,8],[10,14,12,2,3,17],[10,14,12,2,12,8],[10,14,12,2,12,17],[10,14,12,11,3,8],[10,14,12,11,3,17],[10,14,12,11,12,8],[10,14,12,11,12,17],[10,5,3,2,4,9],[10,5,3,2,4,18],[10,5,3,11,4,18],[10,5,12,2,13,18],[10,14,3,2,4,18],[10,14,3,11,4,9],[10,14,3,11,4,18],[10,14,12,2,4,9],[10,14,12,2,4,18],[10,14,12,2,13,18],[10,14,12,11,4,9],[10,14,12,11,4,18],[10,14,12,11,13,18]] ∧
                  wordPrefix (columnSum x T) 5 ∉
                    [[10,14,3,2,3],[10,14,3,2,12],[10,14,3,2,4],[10,14,3,2,13]] ∧
                  (wordPrefix (columnSum w Q) 6, wordPrefix (columnSum x T) 6) ∈
                    [([1,6,8,5,5,10],[10,5,3,2,12,16]),([1,6,8,5,5,10],[10,5,3,11,3,7]),([1,6,8,5,5,10],[10,5,3,11,3,16]),([1,6,8,5,5,10],[10,5,12,11,3,7]),([1,6,8,5,5,10],[10,5,12,11,3,16]),([1,6,8,5,5,10],[10,5,12,11,12,7]),([1,6,8,5,5,10],[10,5,12,11,12,16]),([1,6,8,5,5,10],[10,14,3,11,12,7]),([1,6,8,5,5,11],[10,5,3,11,3,8]),([1,6,8,5,5,11],[10,5,3,11,3,17]),([1,6,8,5,5,11],[10,5,12,2,3,17]),([1,6,8,5,5,11],[10,5,12,11,3,8]),([1,6,8,5,5,11],[10,5,12,11,3,17]),([1,6,8,5,5,11],[10,5,12,11,12,8]),([1,6,8,5,5,11],[10,5,12,11,12,17]),([1,6,8,5,5,11],[10,14,3,11,12,8]),([1,6,8,5,6,13],[10,5,3,2,13,18]),([1,6,8,5,6,13],[10,5,3,11,4,9]),([1,6,8,5,6,13],[10,5,3,11,13,18]),([1,6,8,5,6,13],[10,5,12,2,4,9]),([1,6,8,5,6,13],[10,5,12,2,4,18]),([1,6,8,5,6,13],[10,5,12,11,4,9]),([1,6,8,5,6,13],[10,5,12,11,4,18]),([1,6,8,5,6,13],[10,5,12,11,13,18]),([1,6,8,5,6,13],[10,14,3,11,13,18]),([1,6,8,5,6,14],[10,5,3,11,4,9]),([1,6,8,5,6,14],[10,5,12,2,4,9]),([1,6,8,5,6,14],[10,5,12,11,4,9])] ∧
                  carry (columnSum x T) T = 1 ∧ Q = T+1 ∧
                  [carry (columnSum x T) T, carry (columnSum w Q) Q,
                    carry (columnSum v R) R, carry (columnSum s P) P,
                    carry (columnSum m N) N] = [1,0,0,0,1] ∧
                  N = T+1 ∧ L = T+5))) ∧
    (r = 6 → columnSum d L 5 = 14 →
      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →
      columnSum a V 5 = 14 ∧ columnSum e W 5 = 9 ∧
      ∃ (j k : Nat → Nat) (J K : Nat),
        (Canonical (orbit 196 (t-6)) j J ∧
        Canonical (orbit 196 (t-7)) k K ∧
        J = C ∧ K = J ∧
        wordPrefix (columnSum j J) 5 = [2,7,1,8,4] ∧
        wordPrefix (columnSum k K) 5 = [1,3,10,13,11] ∧
        carry (columnSum j J) J = 0 ∧ carry (columnSum k K) K = 0 ∧
        columnSum k K 5 = 12 ∧
        carry (columnSum k K) 6 = 1 ∧ carry (columnSum j J) 6 = 0 ∧
        carry (columnSum c C) 6 = 1 ∧ carry (columnSum b B) 6 = 0 ∧
        backCarry (columnSum j J) J 6 = 1 ∧
        ((columnSum f U 5 = 6 ∧ columnSum j J 5 = 5 ∧
          columnSum c C 5 = 11 ∧ columnSum b B 5 = 2 ∧
          backCarry (columnSum k K) K 6 = 0 ∧
          backCarry (columnSum c C) C 6 = 0 ∧
          backCarry (columnSum b B) B 6 = 1) ∨
         (columnSum f U 5 = 15 ∧ columnSum j J 5 = 6 ∧
          columnSum c C 5 = 13 ∧ columnSum b B 5 = 7 ∧
          backCarry (columnSum k K) K 6 = 1 ∧
          backCarry (columnSum c C) C 6 = 1 ∧
          backCarry (columnSum b B) B 6 = 0))) ∧
        ∃ (m : Nat → Nat) (N : Nat),
          (Canonical (orbit 196 (t-8)) m N ∧
          K = N+1 ∧ L = N+4 ∧ 13 ≤ N ∧ 17 ≤ L ∧
          wordPrefix (columnSum m N) 5 ∈ [[10,2,8,5,6],[10,2,8,5,15],[10,2,8,14,6],[10,2,8,14,15],[10,2,17,5,6],[10,2,17,5,15],[10,2,17,14,6],[10,2,17,14,15],[10,11,8,5,6],[10,11,8,5,15],[10,11,8,14,6],[10,11,8,14,15],[10,11,17,5,6],[10,11,17,5,15],[10,11,17,14,6],[10,11,17,14,15]] ∧
          carry (columnSum m N) N = 1 ∧
          (∀ i, i < K → nextColumns (columnSum m N) N i = columnSum k K i) ∧
          carry (columnSum m N) 5 = backCarry (columnSum m N) N 4 ∧
          columnSum m N 5 = 6 + 9 * backCarry (columnSum m N) N 5 ∧
          carry (columnSum m N) 6 = backCarry (columnSum m N) N 5 ∧
          ((columnSum m N 5 = 6 ∧ carry (columnSum m N) 6 = 0 ∧
            backCarry (columnSum m N) N 5 = 0) ∨
           (columnSum m N 5 = 15 ∧ carry (columnSum m N) 6 = 1 ∧
            backCarry (columnSum m N) N 5 = 1))) ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,6] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,15] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,11,17,14,15] ∧
          (columnSum m N 2 = 17 → columnSum m N 3 = 14 →
            wordPrefix (columnSum m N) 5 = [10,11,17,14,6]) ∧
          ∃ (s : Nat → Nat) (P : Nat),
            ((Canonical (orbit 196 (t-9)) s P ∧ 12 ≤ P ∧
            (∀ i, i < N → nextColumns (columnSum s P) P i = columnSum m N i) ∧
            wordPrefix (columnSum s P) 6 ∈
              SevenColumn.prefixPredecessors (wordPrefix (columnSum m N) 6) ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,6] ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,15] ∧
            ((columnSum s P 0 = 5 ∧ carry (columnSum s P) P = 0 ∧ P = N ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 0) ∨
             (columnSum s P 0 = 9 ∧ carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 1 ∧
              columnSum m N 1 = 2 ∧ columnSum m N 2 = 8 ∧
              ((columnSum m N 3 = 5 ∧ columnSum m N 4 = 6) ∨
               (columnSum m N 3 = 14 ∧ columnSum m N 4 = 15))))) ∧
            (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6) ∈ [([10,2,8,14,15,15],[9,12,5,9,6,9]),([10,2,8,14,15,15],[9,12,5,9,6,18]),([10,11,8,5,6,6],[5,5,14,2,3,3]),([10,11,8,5,6,15],[5,5,14,2,3,7]),([10,11,8,5,15,6],[5,5,14,2,7,13]),([10,11,8,5,15,15],[5,5,14,2,7,17])] ∧
            ((columnSum m N 1 = 2 ∧
              carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              columnSum m N 5 = 15 ∧
              (columnSum s P 5 = 9 ∨ columnSum s P 5 = 18)) ∨
             (columnSum m N 1 = 11 ∧
              carry (columnSum s P) P = 0 ∧ P = N))) ∧
            ∃ (v : Nat → Nat) (R : Nat),
              (Canonical (orbit 196 (t-10)) v R ∧ 11 ≤ R ∧ R ≤ P ∧
              (∀ i, i < P → nextColumns (columnSum v R) R i = columnSum s P i) ∧
              columnSum s P 5 ≠ 9 ∧
              (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                wordPrefix (columnSum v R) 6) ∈ [([10,2,8,14,15,15],[9,12,5,9,6,18],[18,12,11,16,9,8]),([10,11,8,5,6,6],[5,5,14,2,3,3],[2,12,16,10,11,1]),([10,11,8,5,6,15],[5,5,14,2,3,7],[2,12,16,10,11,3]),([10,11,8,5,15,6],[5,5,14,2,7,13],[2,12,16,10,13,6]),([10,11,8,5,15,15],[5,5,14,2,7,17],[2,12,16,10,13,8])] ∧
              ((columnSum m N 1 = 2 ∧ columnSum s P 5 = 18 ∧
                carry (columnSum v R) R = 1 ∧ P = R+1 ∧ N = R+2) ∨
               (columnSum m N 1 = 11 ∧
                carry (columnSum v R) R = 0 ∧ P = R ∧ N = R))) ∧
              ∃ (w : Nat → Nat) (Q : Nat),
                (Canonical (orbit 196 (t-11)) w Q ∧ Q = R ∧
                (∀ i, i < R → nextColumns (columnSum w Q) Q i = columnSum v R i) ∧
                carry (columnSum w Q) Q = 0 ∧
                (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                  wordPrefix (columnSum v R) 6, wordPrefix (columnSum w Q) 6) ∈
                  [([10,2,8,14,15,15],[9,12,5,9,6,18],[18,12,11,16,9,8],[9,6,5,18,4,4]),([10,11,8,5,6,6],[5,5,14,2,3,3],[2,12,16,10,11,1],[1,6,8,5,5,10]),([10,11,8,5,6,15],[5,5,14,2,3,7],[2,12,16,10,11,3],[1,6,8,5,5,11]),([10,11,8,5,15,6],[5,5,14,2,7,13],[2,12,16,10,13,6],[1,6,8,5,6,13]),([10,11,8,5,15,15],[5,5,14,2,7,17],[2,12,16,10,13,8],[1,6,8,5,6,14])]) ∧
                (columnSum m N 1 = 11 →
                ∃ (x : Nat → Nat) (T : Nat),
                  Canonical (orbit 196 (t-12)) x T ∧ 12 ≤ T ∧
                  (∀ i, i < Q → nextColumns (columnSum x T) T i = columnSum w Q i) ∧
                  wordPrefix (columnSum x T) 6 ∈
                    SevenColumn.prefixPredecessors (wordPrefix (columnSum w Q) 6) ∧
                  wordPrefix (columnSum x T) 6 ∉
                    [[10,5,3,2,3,7],[10,5,3,2,3,16],[10,5,3,2,12,7],[10,5,3,11,12,7],[10,5,3,11,12,16],[10,5,12,2,3,7],[10,5,12,2,3,16],[10,5,12,2,12,7],[10,5,12,2,12,16],[10,14,3,2,12,16],[10,14,3,11,3,7],[10,14,3,11,3,16],[10,14,3,11,12,16],[10,14,12,2,3,7],[10,14,12,2,3,16],[10,14,12,2,12,7],[10,14,12,2,12,16],[10,14,12,11,3,7],[10,14,12,11,3,16],[10,14,12,11,12,7],[10,14,12,11,12,16],[10,5,3,2,3,8],[10,5,3,2,3,17],[10,5,3,2,12,8],[10,5,3,2,12,17],[10,5,3,11,12,8],[10,5,3,11,12,17],[10,5,12,2,3,8],[10,5,12,2,12,8],[10,5,12,2,12,17],[10,14,3,2,12,17],[10,14,3,11,3,8],[10,14,3,11,3,17],[10,14,3,11,12,17],[10,14,12,2,3,8],[10,14,12,2,3,17],[10,14,12,2,12,8],[10,14,12,2,12,17],[10,14,12,11,3,8],[10,14,12,11,3,17],[10,14,12,11,12,8],[10,14,12,11,12,17],[10,5,3,2,4,9],[10,5,3,2,4,18],[10,5,3,11,4,18],[10,5,12,2,13,18],[10,14,3,2,4,18],[10,14,3,11,4,9],[10,14,3,11,4,18],[10,14,12,2,4,9],[10,14,12,2,4,18],[10,14,12,2,13,18],[10,14,12,11,4,9],[10,14,12,11,4,18],[10,14,12,11,13,18]] ∧
                  wordPrefix (columnSum x T) 5 ∉
                    [[10,14,3,2,3],[10,14,3,2,12],[10,14,3,2,4],[10,14,3,2,13]] ∧
                  (wordPrefix (columnSum w Q) 6, wordPrefix (columnSum x T) 6) ∈
                    [([1,6,8,5,5,10],[10,5,3,2,12,16]),([1,6,8,5,5,10],[10,5,3,11,3,7]),([1,6,8,5,5,10],[10,5,3,11,3,16]),([1,6,8,5,5,10],[10,5,12,11,3,7]),([1,6,8,5,5,10],[10,5,12,11,3,16]),([1,6,8,5,5,10],[10,5,12,11,12,7]),([1,6,8,5,5,10],[10,5,12,11,12,16]),([1,6,8,5,5,10],[10,14,3,11,12,7]),([1,6,8,5,5,11],[10,5,3,11,3,8]),([1,6,8,5,5,11],[10,5,3,11,3,17]),([1,6,8,5,5,11],[10,5,12,2,3,17]),([1,6,8,5,5,11],[10,5,12,11,3,8]),([1,6,8,5,5,11],[10,5,12,11,3,17]),([1,6,8,5,5,11],[10,5,12,11,12,8]),([1,6,8,5,5,11],[10,5,12,11,12,17]),([1,6,8,5,5,11],[10,14,3,11,12,8]),([1,6,8,5,6,13],[10,5,3,2,13,18]),([1,6,8,5,6,13],[10,5,3,11,4,9]),([1,6,8,5,6,13],[10,5,3,11,13,18]),([1,6,8,5,6,13],[10,5,12,2,4,9]),([1,6,8,5,6,13],[10,5,12,2,4,18]),([1,6,8,5,6,13],[10,5,12,11,4,9]),([1,6,8,5,6,13],[10,5,12,11,4,18]),([1,6,8,5,6,13],[10,5,12,11,13,18]),([1,6,8,5,6,13],[10,14,3,11,13,18]),([1,6,8,5,6,14],[10,5,3,11,4,9]),([1,6,8,5,6,14],[10,5,12,2,4,9]),([1,6,8,5,6,14],[10,5,12,11,4,9])] ∧
                  carry (columnSum x T) T = 1 ∧ Q = T+1 ∧
                  [carry (columnSum x T) T, carry (columnSum w Q) Q,
                    carry (columnSum v R) R, carry (columnSum s P) P,
                    carry (columnSum m N) N] = [1,0,0,0,1] ∧
                  N = T+1 ∧ L = T+5 ∧
                  wordPrefix (columnSum w Q) 6 ≠ [1,6,8,5,6,13] ∧
                  (wordPrefix (columnSum w Q) 6, wordPrefix (columnSum x T) 6) ∈
                    [([1,6,8,5,5,10],[10,5,3,2,12,16]),([1,6,8,5,5,10],[10,5,3,11,3,7]),([1,6,8,5,5,10],[10,5,3,11,3,16]),([1,6,8,5,5,10],[10,5,12,11,3,7]),([1,6,8,5,5,10],[10,5,12,11,3,16]),([1,6,8,5,5,10],[10,5,12,11,12,7]),([1,6,8,5,5,10],[10,5,12,11,12,16]),([1,6,8,5,5,10],[10,14,3,11,12,7]),([1,6,8,5,5,11],[10,5,3,11,3,8]),([1,6,8,5,5,11],[10,5,3,11,3,17]),([1,6,8,5,5,11],[10,5,12,2,3,17]),([1,6,8,5,5,11],[10,5,12,11,3,8]),([1,6,8,5,5,11],[10,5,12,11,3,17]),([1,6,8,5,5,11],[10,5,12,11,12,8]),([1,6,8,5,5,11],[10,5,12,11,12,17]),([1,6,8,5,5,11],[10,14,3,11,12,8]),([1,6,8,5,6,14],[10,5,3,11,4,9]),([1,6,8,5,6,14],[10,5,12,2,4,9]),([1,6,8,5,6,14],[10,5,12,11,4,9])]))) ∧
    (r = 6 → columnSum d L 5 = 14 →
      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →
      columnSum a V 5 = 14 ∧ columnSum e W 5 = 9 ∧
      ∃ (j k : Nat → Nat) (J K : Nat),
        (Canonical (orbit 196 (t-6)) j J ∧
        Canonical (orbit 196 (t-7)) k K ∧
        J = C ∧ K = J ∧
        wordPrefix (columnSum j J) 5 = [2,7,1,8,4] ∧
        wordPrefix (columnSum k K) 5 = [1,3,10,13,11] ∧
        carry (columnSum j J) J = 0 ∧ carry (columnSum k K) K = 0 ∧
        columnSum k K 5 = 12 ∧
        carry (columnSum k K) 6 = 1 ∧ carry (columnSum j J) 6 = 0 ∧
        carry (columnSum c C) 6 = 1 ∧ carry (columnSum b B) 6 = 0 ∧
        backCarry (columnSum j J) J 6 = 1 ∧
        ((columnSum f U 5 = 6 ∧ columnSum j J 5 = 5 ∧
          columnSum c C 5 = 11 ∧ columnSum b B 5 = 2 ∧
          backCarry (columnSum k K) K 6 = 0 ∧
          backCarry (columnSum c C) C 6 = 0 ∧
          backCarry (columnSum b B) B 6 = 1) ∨
         (columnSum f U 5 = 15 ∧ columnSum j J 5 = 6 ∧
          columnSum c C 5 = 13 ∧ columnSum b B 5 = 7 ∧
          backCarry (columnSum k K) K 6 = 1 ∧
          backCarry (columnSum c C) C 6 = 1 ∧
          backCarry (columnSum b B) B 6 = 0))) ∧
        ∃ (m : Nat → Nat) (N : Nat),
          (Canonical (orbit 196 (t-8)) m N ∧
          K = N+1 ∧ L = N+4 ∧ 13 ≤ N ∧ 17 ≤ L ∧
          wordPrefix (columnSum m N) 5 ∈ [[10,2,8,5,6],[10,2,8,5,15],[10,2,8,14,6],[10,2,8,14,15],[10,2,17,5,6],[10,2,17,5,15],[10,2,17,14,6],[10,2,17,14,15],[10,11,8,5,6],[10,11,8,5,15],[10,11,8,14,6],[10,11,8,14,15],[10,11,17,5,6],[10,11,17,5,15],[10,11,17,14,6],[10,11,17,14,15]] ∧
          carry (columnSum m N) N = 1 ∧
          (∀ i, i < K → nextColumns (columnSum m N) N i = columnSum k K i) ∧
          carry (columnSum m N) 5 = backCarry (columnSum m N) N 4 ∧
          columnSum m N 5 = 6 + 9 * backCarry (columnSum m N) N 5 ∧
          carry (columnSum m N) 6 = backCarry (columnSum m N) N 5 ∧
          ((columnSum m N 5 = 6 ∧ carry (columnSum m N) 6 = 0 ∧
            backCarry (columnSum m N) N 5 = 0) ∨
           (columnSum m N 5 = 15 ∧ carry (columnSum m N) 6 = 1 ∧
            backCarry (columnSum m N) N 5 = 1))) ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,6] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,15] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,11,17,14,15] ∧
          (columnSum m N 2 = 17 → columnSum m N 3 = 14 →
            wordPrefix (columnSum m N) 5 = [10,11,17,14,6]) ∧
          ∃ (s : Nat → Nat) (P : Nat),
            ((Canonical (orbit 196 (t-9)) s P ∧ 12 ≤ P ∧
            (∀ i, i < N → nextColumns (columnSum s P) P i = columnSum m N i) ∧
            wordPrefix (columnSum s P) 6 ∈
              SevenColumn.prefixPredecessors (wordPrefix (columnSum m N) 6) ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,6] ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,15] ∧
            ((columnSum s P 0 = 5 ∧ carry (columnSum s P) P = 0 ∧ P = N ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 0) ∨
             (columnSum s P 0 = 9 ∧ carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 1 ∧
              columnSum m N 1 = 2 ∧ columnSum m N 2 = 8 ∧
              ((columnSum m N 3 = 5 ∧ columnSum m N 4 = 6) ∨
               (columnSum m N 3 = 14 ∧ columnSum m N 4 = 15))))) ∧
            (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6) ∈ [([10,2,8,14,15,15],[9,12,5,9,6,9]),([10,2,8,14,15,15],[9,12,5,9,6,18]),([10,11,8,5,6,6],[5,5,14,2,3,3]),([10,11,8,5,6,15],[5,5,14,2,3,7]),([10,11,8,5,15,6],[5,5,14,2,7,13]),([10,11,8,5,15,15],[5,5,14,2,7,17])] ∧
            ((columnSum m N 1 = 2 ∧
              carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              columnSum m N 5 = 15 ∧
              (columnSum s P 5 = 9 ∨ columnSum s P 5 = 18)) ∨
             (columnSum m N 1 = 11 ∧
              carry (columnSum s P) P = 0 ∧ P = N))) ∧
            ∃ (v : Nat → Nat) (R : Nat),
              (Canonical (orbit 196 (t-10)) v R ∧ 11 ≤ R ∧ R ≤ P ∧
              (∀ i, i < P → nextColumns (columnSum v R) R i = columnSum s P i) ∧
              columnSum s P 5 ≠ 9 ∧
              (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                wordPrefix (columnSum v R) 6) ∈ [([10,2,8,14,15,15],[9,12,5,9,6,18],[18,12,11,16,9,8]),([10,11,8,5,6,6],[5,5,14,2,3,3],[2,12,16,10,11,1]),([10,11,8,5,6,15],[5,5,14,2,3,7],[2,12,16,10,11,3]),([10,11,8,5,15,6],[5,5,14,2,7,13],[2,12,16,10,13,6]),([10,11,8,5,15,15],[5,5,14,2,7,17],[2,12,16,10,13,8])] ∧
              ((columnSum m N 1 = 2 ∧ columnSum s P 5 = 18 ∧
                carry (columnSum v R) R = 1 ∧ P = R+1 ∧ N = R+2) ∨
               (columnSum m N 1 = 11 ∧
                carry (columnSum v R) R = 0 ∧ P = R ∧ N = R))) ∧
              ∃ (w : Nat → Nat) (Q : Nat),
                (Canonical (orbit 196 (t-11)) w Q ∧ Q = R ∧
                (∀ i, i < R → nextColumns (columnSum w Q) Q i = columnSum v R i) ∧
                carry (columnSum w Q) Q = 0 ∧
                (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                  wordPrefix (columnSum v R) 6, wordPrefix (columnSum w Q) 6) ∈
                  [([10,2,8,14,15,15],[9,12,5,9,6,18],[18,12,11,16,9,8],[9,6,5,18,4,4]),([10,11,8,5,6,6],[5,5,14,2,3,3],[2,12,16,10,11,1],[1,6,8,5,5,10]),([10,11,8,5,6,15],[5,5,14,2,3,7],[2,12,16,10,11,3],[1,6,8,5,5,11]),([10,11,8,5,15,6],[5,5,14,2,7,13],[2,12,16,10,13,6],[1,6,8,5,6,13]),([10,11,8,5,15,15],[5,5,14,2,7,17],[2,12,16,10,13,8],[1,6,8,5,6,14])]) ∧
                (columnSum m N 1 = 11 →
                ∃ (x : Nat → Nat) (T : Nat),
                  Canonical (orbit 196 (t-12)) x T ∧ 12 ≤ T ∧
                  (∀ i, i < Q → nextColumns (columnSum x T) T i = columnSum w Q i) ∧
                  wordPrefix (columnSum x T) 6 ∈
                    SevenColumn.prefixPredecessors (wordPrefix (columnSum w Q) 6) ∧
                  wordPrefix (columnSum x T) 6 ∉
                    [[10,5,3,2,3,7],[10,5,3,2,3,16],[10,5,3,2,12,7],[10,5,3,11,12,7],[10,5,3,11,12,16],[10,5,12,2,3,7],[10,5,12,2,3,16],[10,5,12,2,12,7],[10,5,12,2,12,16],[10,14,3,2,12,16],[10,14,3,11,3,7],[10,14,3,11,3,16],[10,14,3,11,12,16],[10,14,12,2,3,7],[10,14,12,2,3,16],[10,14,12,2,12,7],[10,14,12,2,12,16],[10,14,12,11,3,7],[10,14,12,11,3,16],[10,14,12,11,12,7],[10,14,12,11,12,16],[10,5,3,2,3,8],[10,5,3,2,3,17],[10,5,3,2,12,8],[10,5,3,2,12,17],[10,5,3,11,12,8],[10,5,3,11,12,17],[10,5,12,2,3,8],[10,5,12,2,12,8],[10,5,12,2,12,17],[10,14,3,2,12,17],[10,14,3,11,3,8],[10,14,3,11,3,17],[10,14,3,11,12,17],[10,14,12,2,3,8],[10,14,12,2,3,17],[10,14,12,2,12,8],[10,14,12,2,12,17],[10,14,12,11,3,8],[10,14,12,11,3,17],[10,14,12,11,12,8],[10,14,12,11,12,17],[10,5,3,2,4,9],[10,5,3,2,4,18],[10,5,3,11,4,18],[10,5,12,2,13,18],[10,14,3,2,4,18],[10,14,3,11,4,9],[10,14,3,11,4,18],[10,14,12,2,4,9],[10,14,12,2,4,18],[10,14,12,2,13,18],[10,14,12,11,4,9],[10,14,12,11,4,18],[10,14,12,11,13,18]] ∧
                  wordPrefix (columnSum x T) 5 ∉
                    [[10,14,3,2,3],[10,14,3,2,12],[10,14,3,2,4],[10,14,3,2,13]] ∧
                  (wordPrefix (columnSum w Q) 6, wordPrefix (columnSum x T) 6) ∈
                    [([1,6,8,5,5,10],[10,5,3,2,12,16]),([1,6,8,5,5,10],[10,5,3,11,3,7]),([1,6,8,5,5,10],[10,5,3,11,3,16]),([1,6,8,5,5,10],[10,5,12,11,3,7]),([1,6,8,5,5,10],[10,5,12,11,3,16]),([1,6,8,5,5,10],[10,5,12,11,12,7]),([1,6,8,5,5,10],[10,5,12,11,12,16]),([1,6,8,5,5,10],[10,14,3,11,12,7]),([1,6,8,5,5,11],[10,5,3,11,3,8]),([1,6,8,5,5,11],[10,5,3,11,3,17]),([1,6,8,5,5,11],[10,5,12,2,3,17]),([1,6,8,5,5,11],[10,5,12,11,3,8]),([1,6,8,5,5,11],[10,5,12,11,3,17]),([1,6,8,5,5,11],[10,5,12,11,12,8]),([1,6,8,5,5,11],[10,5,12,11,12,17]),([1,6,8,5,5,11],[10,14,3,11,12,8]),([1,6,8,5,6,13],[10,5,3,2,13,18]),([1,6,8,5,6,13],[10,5,3,11,4,9]),([1,6,8,5,6,13],[10,5,3,11,13,18]),([1,6,8,5,6,13],[10,5,12,2,4,9]),([1,6,8,5,6,13],[10,5,12,2,4,18]),([1,6,8,5,6,13],[10,5,12,11,4,9]),([1,6,8,5,6,13],[10,5,12,11,4,18]),([1,6,8,5,6,13],[10,5,12,11,13,18]),([1,6,8,5,6,13],[10,14,3,11,13,18]),([1,6,8,5,6,14],[10,5,3,11,4,9]),([1,6,8,5,6,14],[10,5,12,2,4,9]),([1,6,8,5,6,14],[10,5,12,11,4,9])] ∧
                  carry (columnSum x T) T = 1 ∧ Q = T+1 ∧
                  [carry (columnSum x T) T, carry (columnSum w Q) Q,
                    carry (columnSum v R) R, carry (columnSum s P) P,
                    carry (columnSum m N) N] = [1,0,0,0,1] ∧
                  N = T+1 ∧ L = T+5 ∧
                  wordPrefix (columnSum w Q) 6 ≠ [1,6,8,5,6,13] ∧
                  (wordPrefix (columnSum w Q) 6, wordPrefix (columnSum x T) 6) ∈
                    [([1,6,8,5,5,10],[10,5,3,2,12,16]),([1,6,8,5,5,10],[10,5,3,11,3,7]),([1,6,8,5,5,10],[10,5,3,11,3,16]),([1,6,8,5,5,10],[10,5,12,11,3,7]),([1,6,8,5,5,10],[10,5,12,11,3,16]),([1,6,8,5,5,10],[10,5,12,11,12,7]),([1,6,8,5,5,10],[10,5,12,11,12,16]),([1,6,8,5,5,10],[10,14,3,11,12,7]),([1,6,8,5,5,11],[10,5,3,11,3,8]),([1,6,8,5,5,11],[10,5,3,11,3,17]),([1,6,8,5,5,11],[10,5,12,2,3,17]),([1,6,8,5,5,11],[10,5,12,11,3,8]),([1,6,8,5,5,11],[10,5,12,11,3,17]),([1,6,8,5,5,11],[10,5,12,11,12,8]),([1,6,8,5,5,11],[10,5,12,11,12,17]),([1,6,8,5,5,11],[10,14,3,11,12,8]),([1,6,8,5,6,14],[10,5,3,11,4,9]),([1,6,8,5,6,14],[10,5,12,2,4,9]),([1,6,8,5,6,14],[10,5,12,11,4,9])] ∧
                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →
                    ((columnSum x T) 6 = 9 ∨ (columnSum x T) 6 = 11 ∨ (columnSum x T) 6 = 12 ∨ (columnSum x T) 6 = 13 ∨ (columnSum x T) 6 = 14) ∧
    ((columnSum w Q) 6 = 1 ∨ (columnSum w Q) 6 = 2 ∨ (columnSum w Q) 6 = 3 ∨ (columnSum w Q) 6 = 4 ∨ (columnSum w Q) 6 = 9) ∧
    (columnSum m N) 6 ≠ 9 ∧
    ((columnSum m N) 6 = 0 →
      (columnSum x T) 6 = 11 ∧ (columnSum w Q) 6 = 1 ∧ (columnSum v R) 6 = 4 ∧ (columnSum s P) 6 = 9 ∧
      (columnSum w Q) 7 = 9 ∧ (columnSum v R) 7 = 9 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 0 ∧
      (columnSum x T) 7 = 7 + 9 * backCarry (columnSum x T) T 7 ∧
      carry (columnSum x T) 8 = backCarry (columnSum x T) T 7 ∧
      carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧ backCarry (columnSum s P) Q 8 = 1) ∧
    ((columnSum x T) 6 = 14 →
      (columnSum m N) 6 = 18 ∧ (columnSum x T) 7 = 9 ∧ (columnSum w Q) 7 = 4 ∧
      backCarry (columnSum x T) T 7 = 0 ∧ backCarry (columnSum x T) T 8 = 0 ∧
      carry (columnSum x T) 8 = 1 ∧ carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      (columnSum v R) 7 = 8 + backCarry (columnSum w Q) Q 8 ∧
      (columnSum s P) 7 = 16 + 2 * backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ∧
      (columnSum m N) 7 = 13 + 4 * backCarry (columnSum w Q) Q 8 + 2 * backCarry (columnSum v R) Q 8 + backCarry (columnSum s P) Q 8 ∧
      backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ≤ 1 ∧ 13 ≤ (columnSum m N) 7 ∧ (columnSum m N) 7 ≤ 18))))) ∧
    (r = 6 → columnSum d L 5 = 14 →
      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →
      columnSum a V 5 = 14 ∧ columnSum e W 5 = 9 ∧
      ∃ (j k : Nat → Nat) (J K : Nat),
        (Canonical (orbit 196 (t-6)) j J ∧
        Canonical (orbit 196 (t-7)) k K ∧
        J = C ∧ K = J ∧
        wordPrefix (columnSum j J) 5 = [2,7,1,8,4] ∧
        wordPrefix (columnSum k K) 5 = [1,3,10,13,11] ∧
        carry (columnSum j J) J = 0 ∧ carry (columnSum k K) K = 0 ∧
        columnSum k K 5 = 12 ∧
        carry (columnSum k K) 6 = 1 ∧ carry (columnSum j J) 6 = 0 ∧
        carry (columnSum c C) 6 = 1 ∧ carry (columnSum b B) 6 = 0 ∧
        backCarry (columnSum j J) J 6 = 1 ∧
        ((columnSum f U 5 = 6 ∧ columnSum j J 5 = 5 ∧
          columnSum c C 5 = 11 ∧ columnSum b B 5 = 2 ∧
          backCarry (columnSum k K) K 6 = 0 ∧
          backCarry (columnSum c C) C 6 = 0 ∧
          backCarry (columnSum b B) B 6 = 1) ∨
         (columnSum f U 5 = 15 ∧ columnSum j J 5 = 6 ∧
          columnSum c C 5 = 13 ∧ columnSum b B 5 = 7 ∧
          backCarry (columnSum k K) K 6 = 1 ∧
          backCarry (columnSum c C) C 6 = 1 ∧
          backCarry (columnSum b B) B 6 = 0))) ∧
        ∃ (m : Nat → Nat) (N : Nat),
          (Canonical (orbit 196 (t-8)) m N ∧
          K = N+1 ∧ L = N+4 ∧ 13 ≤ N ∧ 17 ≤ L ∧
          wordPrefix (columnSum m N) 5 ∈ [[10,2,8,5,6],[10,2,8,5,15],[10,2,8,14,6],[10,2,8,14,15],[10,2,17,5,6],[10,2,17,5,15],[10,2,17,14,6],[10,2,17,14,15],[10,11,8,5,6],[10,11,8,5,15],[10,11,8,14,6],[10,11,8,14,15],[10,11,17,5,6],[10,11,17,5,15],[10,11,17,14,6],[10,11,17,14,15]] ∧
          carry (columnSum m N) N = 1 ∧
          (∀ i, i < K → nextColumns (columnSum m N) N i = columnSum k K i) ∧
          carry (columnSum m N) 5 = backCarry (columnSum m N) N 4 ∧
          columnSum m N 5 = 6 + 9 * backCarry (columnSum m N) N 5 ∧
          carry (columnSum m N) 6 = backCarry (columnSum m N) N 5 ∧
          ((columnSum m N 5 = 6 ∧ carry (columnSum m N) 6 = 0 ∧
            backCarry (columnSum m N) N 5 = 0) ∨
           (columnSum m N 5 = 15 ∧ carry (columnSum m N) 6 = 1 ∧
            backCarry (columnSum m N) N 5 = 1))) ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,6] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,15] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,11,17,14,15] ∧
          (columnSum m N 2 = 17 → columnSum m N 3 = 14 →
            wordPrefix (columnSum m N) 5 = [10,11,17,14,6]) ∧
          ∃ (s : Nat → Nat) (P : Nat),
            ((Canonical (orbit 196 (t-9)) s P ∧ 12 ≤ P ∧
            (∀ i, i < N → nextColumns (columnSum s P) P i = columnSum m N i) ∧
            wordPrefix (columnSum s P) 6 ∈
              SevenColumn.prefixPredecessors (wordPrefix (columnSum m N) 6) ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,6] ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,15] ∧
            ((columnSum s P 0 = 5 ∧ carry (columnSum s P) P = 0 ∧ P = N ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 0) ∨
             (columnSum s P 0 = 9 ∧ carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 1 ∧
              columnSum m N 1 = 2 ∧ columnSum m N 2 = 8 ∧
              ((columnSum m N 3 = 5 ∧ columnSum m N 4 = 6) ∨
               (columnSum m N 3 = 14 ∧ columnSum m N 4 = 15))))) ∧
            (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6) ∈ [([10,2,8,14,15,15],[9,12,5,9,6,9]),([10,2,8,14,15,15],[9,12,5,9,6,18]),([10,11,8,5,6,6],[5,5,14,2,3,3]),([10,11,8,5,6,15],[5,5,14,2,3,7]),([10,11,8,5,15,6],[5,5,14,2,7,13]),([10,11,8,5,15,15],[5,5,14,2,7,17])] ∧
            ((columnSum m N 1 = 2 ∧
              carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              columnSum m N 5 = 15 ∧
              (columnSum s P 5 = 9 ∨ columnSum s P 5 = 18)) ∨
             (columnSum m N 1 = 11 ∧
              carry (columnSum s P) P = 0 ∧ P = N))) ∧
            ∃ (v : Nat → Nat) (R : Nat),
              (Canonical (orbit 196 (t-10)) v R ∧ 11 ≤ R ∧ R ≤ P ∧
              (∀ i, i < P → nextColumns (columnSum v R) R i = columnSum s P i) ∧
              columnSum s P 5 ≠ 9 ∧
              (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                wordPrefix (columnSum v R) 6) ∈ [([10,2,8,14,15,15],[9,12,5,9,6,18],[18,12,11,16,9,8]),([10,11,8,5,6,6],[5,5,14,2,3,3],[2,12,16,10,11,1]),([10,11,8,5,6,15],[5,5,14,2,3,7],[2,12,16,10,11,3]),([10,11,8,5,15,6],[5,5,14,2,7,13],[2,12,16,10,13,6]),([10,11,8,5,15,15],[5,5,14,2,7,17],[2,12,16,10,13,8])] ∧
              ((columnSum m N 1 = 2 ∧ columnSum s P 5 = 18 ∧
                carry (columnSum v R) R = 1 ∧ P = R+1 ∧ N = R+2) ∨
               (columnSum m N 1 = 11 ∧
                carry (columnSum v R) R = 0 ∧ P = R ∧ N = R))) ∧
              ∃ (w : Nat → Nat) (Q : Nat),
                (Canonical (orbit 196 (t-11)) w Q ∧ Q = R ∧
                (∀ i, i < R → nextColumns (columnSum w Q) Q i = columnSum v R i) ∧
                carry (columnSum w Q) Q = 0 ∧
                (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                  wordPrefix (columnSum v R) 6, wordPrefix (columnSum w Q) 6) ∈
                  [([10,2,8,14,15,15],[9,12,5,9,6,18],[18,12,11,16,9,8],[9,6,5,18,4,4]),([10,11,8,5,6,6],[5,5,14,2,3,3],[2,12,16,10,11,1],[1,6,8,5,5,10]),([10,11,8,5,6,15],[5,5,14,2,3,7],[2,12,16,10,11,3],[1,6,8,5,5,11]),([10,11,8,5,15,6],[5,5,14,2,7,13],[2,12,16,10,13,6],[1,6,8,5,6,13]),([10,11,8,5,15,15],[5,5,14,2,7,17],[2,12,16,10,13,8],[1,6,8,5,6,14])]) ∧
                (columnSum m N 1 = 11 →
                ∃ (x : Nat → Nat) (T : Nat),
                  Canonical (orbit 196 (t-12)) x T ∧ 12 ≤ T ∧
                  (∀ i, i < Q → nextColumns (columnSum x T) T i = columnSum w Q i) ∧
                  wordPrefix (columnSum x T) 6 ∈
                    SevenColumn.prefixPredecessors (wordPrefix (columnSum w Q) 6) ∧
                  wordPrefix (columnSum x T) 6 ∉
                    [[10,5,3,2,3,7],[10,5,3,2,3,16],[10,5,3,2,12,7],[10,5,3,11,12,7],[10,5,3,11,12,16],[10,5,12,2,3,7],[10,5,12,2,3,16],[10,5,12,2,12,7],[10,5,12,2,12,16],[10,14,3,2,12,16],[10,14,3,11,3,7],[10,14,3,11,3,16],[10,14,3,11,12,16],[10,14,12,2,3,7],[10,14,12,2,3,16],[10,14,12,2,12,7],[10,14,12,2,12,16],[10,14,12,11,3,7],[10,14,12,11,3,16],[10,14,12,11,12,7],[10,14,12,11,12,16],[10,5,3,2,3,8],[10,5,3,2,3,17],[10,5,3,2,12,8],[10,5,3,2,12,17],[10,5,3,11,12,8],[10,5,3,11,12,17],[10,5,12,2,3,8],[10,5,12,2,12,8],[10,5,12,2,12,17],[10,14,3,2,12,17],[10,14,3,11,3,8],[10,14,3,11,3,17],[10,14,3,11,12,17],[10,14,12,2,3,8],[10,14,12,2,3,17],[10,14,12,2,12,8],[10,14,12,2,12,17],[10,14,12,11,3,8],[10,14,12,11,3,17],[10,14,12,11,12,8],[10,14,12,11,12,17],[10,5,3,2,4,9],[10,5,3,2,4,18],[10,5,3,11,4,18],[10,5,12,2,13,18],[10,14,3,2,4,18],[10,14,3,11,4,9],[10,14,3,11,4,18],[10,14,12,2,4,9],[10,14,12,2,4,18],[10,14,12,2,13,18],[10,14,12,11,4,9],[10,14,12,11,4,18],[10,14,12,11,13,18]] ∧
                  wordPrefix (columnSum x T) 5 ∉
                    [[10,14,3,2,3],[10,14,3,2,12],[10,14,3,2,4],[10,14,3,2,13]] ∧
                  (wordPrefix (columnSum w Q) 6, wordPrefix (columnSum x T) 6) ∈
                    [([1,6,8,5,5,10],[10,5,3,2,12,16]),([1,6,8,5,5,10],[10,5,3,11,3,7]),([1,6,8,5,5,10],[10,5,3,11,3,16]),([1,6,8,5,5,10],[10,5,12,11,3,7]),([1,6,8,5,5,10],[10,5,12,11,3,16]),([1,6,8,5,5,10],[10,5,12,11,12,7]),([1,6,8,5,5,10],[10,5,12,11,12,16]),([1,6,8,5,5,10],[10,14,3,11,12,7]),([1,6,8,5,5,11],[10,5,3,11,3,8]),([1,6,8,5,5,11],[10,5,3,11,3,17]),([1,6,8,5,5,11],[10,5,12,2,3,17]),([1,6,8,5,5,11],[10,5,12,11,3,8]),([1,6,8,5,5,11],[10,5,12,11,3,17]),([1,6,8,5,5,11],[10,5,12,11,12,8]),([1,6,8,5,5,11],[10,5,12,11,12,17]),([1,6,8,5,5,11],[10,14,3,11,12,8]),([1,6,8,5,6,13],[10,5,3,2,13,18]),([1,6,8,5,6,13],[10,5,3,11,4,9]),([1,6,8,5,6,13],[10,5,3,11,13,18]),([1,6,8,5,6,13],[10,5,12,2,4,9]),([1,6,8,5,6,13],[10,5,12,2,4,18]),([1,6,8,5,6,13],[10,5,12,11,4,9]),([1,6,8,5,6,13],[10,5,12,11,4,18]),([1,6,8,5,6,13],[10,5,12,11,13,18]),([1,6,8,5,6,13],[10,14,3,11,13,18]),([1,6,8,5,6,14],[10,5,3,11,4,9]),([1,6,8,5,6,14],[10,5,12,2,4,9]),([1,6,8,5,6,14],[10,5,12,11,4,9])] ∧
                  carry (columnSum x T) T = 1 ∧ Q = T+1 ∧
                  [carry (columnSum x T) T, carry (columnSum w Q) Q,
                    carry (columnSum v R) R, carry (columnSum s P) P,
                    carry (columnSum m N) N] = [1,0,0,0,1] ∧
                  N = T+1 ∧ L = T+5 ∧
                  wordPrefix (columnSum w Q) 6 ≠ [1,6,8,5,6,13] ∧
                  (wordPrefix (columnSum w Q) 6, wordPrefix (columnSum x T) 6) ∈
                    [([1,6,8,5,5,10],[10,5,3,2,12,16]),([1,6,8,5,5,10],[10,5,3,11,3,7]),([1,6,8,5,5,10],[10,5,3,11,3,16]),([1,6,8,5,5,10],[10,5,12,11,3,7]),([1,6,8,5,5,10],[10,5,12,11,3,16]),([1,6,8,5,5,10],[10,5,12,11,12,7]),([1,6,8,5,5,10],[10,5,12,11,12,16]),([1,6,8,5,5,10],[10,14,3,11,12,7]),([1,6,8,5,5,11],[10,5,3,11,3,8]),([1,6,8,5,5,11],[10,5,3,11,3,17]),([1,6,8,5,5,11],[10,5,12,2,3,17]),([1,6,8,5,5,11],[10,5,12,11,3,8]),([1,6,8,5,5,11],[10,5,12,11,3,17]),([1,6,8,5,5,11],[10,5,12,11,12,8]),([1,6,8,5,5,11],[10,5,12,11,12,17]),([1,6,8,5,5,11],[10,14,3,11,12,8]),([1,6,8,5,6,14],[10,5,3,11,4,9]),([1,6,8,5,6,14],[10,5,12,2,4,9]),([1,6,8,5,6,14],[10,5,12,11,4,9])] ∧
                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →
                    ((columnSum x T) 6 = 9 ∨ (columnSum x T) 6 = 11 ∨ (columnSum x T) 6 = 12 ∨ (columnSum x T) 6 = 13 ∨ (columnSum x T) 6 = 14) ∧
    ((columnSum w Q) 6 = 1 ∨ (columnSum w Q) 6 = 2 ∨ (columnSum w Q) 6 = 3 ∨ (columnSum w Q) 6 = 4 ∨ (columnSum w Q) 6 = 9) ∧
    (columnSum m N) 6 ≠ 9 ∧
    ((columnSum m N) 6 = 0 →
      (columnSum x T) 6 = 11 ∧ (columnSum w Q) 6 = 1 ∧ (columnSum v R) 6 = 4 ∧ (columnSum s P) 6 = 9 ∧
      (columnSum w Q) 7 = 9 ∧ (columnSum v R) 7 = 9 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 0 ∧
      (columnSum x T) 7 = 7 + 9 * backCarry (columnSum x T) T 7 ∧
      carry (columnSum x T) 8 = backCarry (columnSum x T) T 7 ∧
      carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧ backCarry (columnSum s P) Q 8 = 1) ∧
    ((columnSum x T) 6 = 14 →
      (columnSum m N) 6 = 18 ∧ (columnSum x T) 7 = 9 ∧ (columnSum w Q) 7 = 4 ∧
      backCarry (columnSum x T) T 7 = 0 ∧ backCarry (columnSum x T) T 8 = 0 ∧
      carry (columnSum x T) 8 = 1 ∧ carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      (columnSum v R) 7 = 8 + backCarry (columnSum w Q) Q 8 ∧
      (columnSum s P) 7 = 16 + 2 * backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ∧
      (columnSum m N) 7 = 13 + 4 * backCarry (columnSum w Q) Q 8 + 2 * backCarry (columnSum v R) Q 8 + backCarry (columnSum s P) Q 8 ∧
      backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ≤ 1 ∧ 13 ≤ (columnSum m N) 7 ∧ (columnSum m N) 7 ≤ 18)) ∧
                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →
                    columnSum f U 5 = 15 →
                    ((columnSum k K) 6=14 ∧ (columnSum j J) 6=9 ∧ (columnSum c C) 6=9 ∧ nextColumns (columnSum c C) (N+1) 6=0 ∧
    backCarry (columnSum k K) (N+1) 7=0 ∧
    backCarry (columnSum j J) (N+1) 7=1 ∧
    backCarry (columnSum c C) (N+1) 7=1 ∧
    (((columnSum m N) 6=8 ∧ backCarry (columnSum m N) N 6=0 ∧ carry (columnSum m N) 7=0) ∨
     ((columnSum m N) 6=17 ∧ backCarry (columnSum m N) N 6=1 ∧ carry (columnSum m N) 7=1))) ∧
                    ((((columnSum x T) 6 = 9 ∨ (columnSum x T) 6 = 11 ∨ (columnSum x T) 6 = 12 ∨ (columnSum x T) 6 = 13 ∨ (columnSum x T) 6 = 14) ∧
    ((columnSum w Q) 6 = 1 ∨ (columnSum w Q) 6 = 2 ∨ (columnSum w Q) 6 = 3 ∨ (columnSum w Q) 6 = 4 ∨ (columnSum w Q) 6 = 9) ∧
    (columnSum m N) 6 ≠ 9 ∧
    ((columnSum m N) 6 = 0 →
      (columnSum x T) 6 = 11 ∧ (columnSum w Q) 6 = 1 ∧ (columnSum v R) 6 = 4 ∧ (columnSum s P) 6 = 9 ∧
      (columnSum w Q) 7 = 9 ∧ (columnSum v R) 7 = 9 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 0 ∧
      (columnSum x T) 7 = 7 + 9 * backCarry (columnSum x T) T 7 ∧
      carry (columnSum x T) 8 = backCarry (columnSum x T) T 7 ∧
      carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧ backCarry (columnSum s P) Q 8 = 1) ∧
    ((columnSum x T) 6 = 14 →
      (columnSum m N) 6 = 18 ∧ (columnSum x T) 7 = 9 ∧ (columnSum w Q) 7 = 4 ∧
      backCarry (columnSum x T) T 7 = 0 ∧ backCarry (columnSum x T) T 8 = 0 ∧
      carry (columnSum x T) 8 = 1 ∧ carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      (columnSum v R) 7 = 8 + backCarry (columnSum w Q) Q 8 ∧
      (columnSum s P) 7 = 16 + 2 * backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ∧
      (columnSum m N) 7 = 13 + 4 * backCarry (columnSum w Q) Q 8 + 2 * backCarry (columnSum v R) Q 8 + backCarry (columnSum s P) Q 8 ∧
      backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ≤ 1 ∧ 13 ≤ (columnSum m N) 7 ∧ (columnSum m N) 7 ≤ 18)) ∧
    (((columnSum m N) 6 = 8 ∧ (columnSum x T) 6 = 12 ∧ (columnSum w Q) 6 = 2 ∧ (columnSum v R) 6 = 6 ∧ (columnSum s P) 6 = 13 ∧
      (columnSum w Q) 7 = 9 ∧ (columnSum v R) 7 = 9 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 0 ∧ (columnSum k K) 7 = 8 ∧
      (columnSum x T) 7 = 6 + 9 * backCarry (columnSum x T) T 7 ∧
      carry (columnSum x T) 8 = backCarry (columnSum x T) T 7 ∧
      carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧ backCarry (columnSum s P) Q 8 = 1 ∧
      backCarry (columnSum m N) Q 6 = 0 ∧ carry (columnSum m N) 7 = 0 ∧
      backCarry (columnSum m N) Q 7 = 0 ∧ carry (columnSum m N) 8 = 0) ∨
     ((columnSum m N) 6 = 17 ∧ (columnSum x T) 6 = 9 ∧ (columnSum w Q) 6 = 9 ∧ (columnSum v R) 6 = 9 ∧ (columnSum s P) 6 = 18 ∧
      backCarry (columnSum x T) T 7 = 1 ∧ carry (columnSum x T) 7 = 0 ∧
      carry (columnSum w Q) 7 = 1 ∧ carry (columnSum v R) 7 = 0 ∧ carry (columnSum s P) 7 = 1 ∧
      backCarry (columnSum w Q) Q 7 = 0 ∧ backCarry (columnSum v R) Q 7 = 0 ∧ backCarry (columnSum s P) Q 7 = 0 ∧
      backCarry (columnSum m N) Q 6 = 1 ∧ carry (columnSum m N) 7 = 1 ∧
      carry (columnSum x T) 8 = 1 ∧ carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧
      (((columnSum x T) 7 = 10 ∧ (columnSum w Q) 7 = 0 ∧ (columnSum v R) 7 = 2 ∧ (columnSum s P) 7 = 4 ∧
        backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 0 ∧ carry (columnSum s P) 8 = 0 ∧
        (((columnSum m N) 7 = 9 ∧ backCarry (columnSum s P) Q 8 = 0) ∨
         ((columnSum m N) 7 = 10 ∧ backCarry (columnSum s P) Q 8 = 1))) ∨
       ((columnSum x T) 7 = 11 ∧ (columnSum w Q) 7 = 1 ∧ (columnSum v R) 7 = 4 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 9 ∧
        backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧
        backCarry (columnSum s P) Q 8 = 0 ∧ carry (columnSum s P) 8 = 1)) ∧
      ((columnSum m N) 7 = 9 → (columnSum k K) 7 = 7 + backCarry (columnSum m N) Q 8) ∧
      ((columnSum m N) 7 = 10 → (columnSum k K) 7 = 9 ∧ backCarry (columnSum k K) (Q+1) 8 = 0)))))))) ∧
    (r = 6 → columnSum d L 5 = 14 →
      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →
      columnSum a V 5 = 14 ∧ columnSum e W 5 = 9 ∧
      ∃ (j k : Nat → Nat) (J K : Nat),
        (Canonical (orbit 196 (t-6)) j J ∧
        Canonical (orbit 196 (t-7)) k K ∧
        J = C ∧ K = J ∧
        wordPrefix (columnSum j J) 5 = [2,7,1,8,4] ∧
        wordPrefix (columnSum k K) 5 = [1,3,10,13,11] ∧
        carry (columnSum j J) J = 0 ∧ carry (columnSum k K) K = 0 ∧
        columnSum k K 5 = 12 ∧
        carry (columnSum k K) 6 = 1 ∧ carry (columnSum j J) 6 = 0 ∧
        carry (columnSum c C) 6 = 1 ∧ carry (columnSum b B) 6 = 0 ∧
        backCarry (columnSum j J) J 6 = 1 ∧
        ((columnSum f U 5 = 6 ∧ columnSum j J 5 = 5 ∧
          columnSum c C 5 = 11 ∧ columnSum b B 5 = 2 ∧
          backCarry (columnSum k K) K 6 = 0 ∧
          backCarry (columnSum c C) C 6 = 0 ∧
          backCarry (columnSum b B) B 6 = 1) ∨
         (columnSum f U 5 = 15 ∧ columnSum j J 5 = 6 ∧
          columnSum c C 5 = 13 ∧ columnSum b B 5 = 7 ∧
          backCarry (columnSum k K) K 6 = 1 ∧
          backCarry (columnSum c C) C 6 = 1 ∧
          backCarry (columnSum b B) B 6 = 0))) ∧
        ∃ (m : Nat → Nat) (N : Nat),
          (Canonical (orbit 196 (t-8)) m N ∧
          K = N+1 ∧ L = N+4 ∧ 13 ≤ N ∧ 17 ≤ L ∧
          wordPrefix (columnSum m N) 5 ∈ [[10,2,8,5,6],[10,2,8,5,15],[10,2,8,14,6],[10,2,8,14,15],[10,2,17,5,6],[10,2,17,5,15],[10,2,17,14,6],[10,2,17,14,15],[10,11,8,5,6],[10,11,8,5,15],[10,11,8,14,6],[10,11,8,14,15],[10,11,17,5,6],[10,11,17,5,15],[10,11,17,14,6],[10,11,17,14,15]] ∧
          carry (columnSum m N) N = 1 ∧
          (∀ i, i < K → nextColumns (columnSum m N) N i = columnSum k K i) ∧
          carry (columnSum m N) 5 = backCarry (columnSum m N) N 4 ∧
          columnSum m N 5 = 6 + 9 * backCarry (columnSum m N) N 5 ∧
          carry (columnSum m N) 6 = backCarry (columnSum m N) N 5 ∧
          ((columnSum m N 5 = 6 ∧ carry (columnSum m N) 6 = 0 ∧
            backCarry (columnSum m N) N 5 = 0) ∨
           (columnSum m N 5 = 15 ∧ carry (columnSum m N) 6 = 1 ∧
            backCarry (columnSum m N) N 5 = 1))) ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,6] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,15] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,11,17,14,15] ∧
          (columnSum m N 2 = 17 → columnSum m N 3 = 14 →
            wordPrefix (columnSum m N) 5 = [10,11,17,14,6]) ∧
          ∃ (s : Nat → Nat) (P : Nat),
            ((Canonical (orbit 196 (t-9)) s P ∧ 12 ≤ P ∧
            (∀ i, i < N → nextColumns (columnSum s P) P i = columnSum m N i) ∧
            wordPrefix (columnSum s P) 6 ∈
              SevenColumn.prefixPredecessors (wordPrefix (columnSum m N) 6) ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,6] ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,15] ∧
            ((columnSum s P 0 = 5 ∧ carry (columnSum s P) P = 0 ∧ P = N ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 0) ∨
             (columnSum s P 0 = 9 ∧ carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 1 ∧
              columnSum m N 1 = 2 ∧ columnSum m N 2 = 8 ∧
              ((columnSum m N 3 = 5 ∧ columnSum m N 4 = 6) ∨
               (columnSum m N 3 = 14 ∧ columnSum m N 4 = 15))))) ∧
            (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6) ∈ [([10,2,8,14,15,15],[9,12,5,9,6,9]),([10,2,8,14,15,15],[9,12,5,9,6,18]),([10,11,8,5,6,6],[5,5,14,2,3,3]),([10,11,8,5,6,15],[5,5,14,2,3,7]),([10,11,8,5,15,6],[5,5,14,2,7,13]),([10,11,8,5,15,15],[5,5,14,2,7,17])] ∧
            ((columnSum m N 1 = 2 ∧
              carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              columnSum m N 5 = 15 ∧
              (columnSum s P 5 = 9 ∨ columnSum s P 5 = 18)) ∨
             (columnSum m N 1 = 11 ∧
              carry (columnSum s P) P = 0 ∧ P = N))) ∧
            ∃ (v : Nat → Nat) (R : Nat),
              (Canonical (orbit 196 (t-10)) v R ∧ 11 ≤ R ∧ R ≤ P ∧
              (∀ i, i < P → nextColumns (columnSum v R) R i = columnSum s P i) ∧
              columnSum s P 5 ≠ 9 ∧
              (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                wordPrefix (columnSum v R) 6) ∈ [([10,2,8,14,15,15],[9,12,5,9,6,18],[18,12,11,16,9,8]),([10,11,8,5,6,6],[5,5,14,2,3,3],[2,12,16,10,11,1]),([10,11,8,5,6,15],[5,5,14,2,3,7],[2,12,16,10,11,3]),([10,11,8,5,15,6],[5,5,14,2,7,13],[2,12,16,10,13,6]),([10,11,8,5,15,15],[5,5,14,2,7,17],[2,12,16,10,13,8])] ∧
              ((columnSum m N 1 = 2 ∧ columnSum s P 5 = 18 ∧
                carry (columnSum v R) R = 1 ∧ P = R+1 ∧ N = R+2) ∨
               (columnSum m N 1 = 11 ∧
                carry (columnSum v R) R = 0 ∧ P = R ∧ N = R))) ∧
              ∃ (w : Nat → Nat) (Q : Nat),
                (Canonical (orbit 196 (t-11)) w Q ∧ Q = R ∧
                (∀ i, i < R → nextColumns (columnSum w Q) Q i = columnSum v R i) ∧
                carry (columnSum w Q) Q = 0 ∧
                (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                  wordPrefix (columnSum v R) 6, wordPrefix (columnSum w Q) 6) ∈
                  [([10,2,8,14,15,15],[9,12,5,9,6,18],[18,12,11,16,9,8],[9,6,5,18,4,4]),([10,11,8,5,6,6],[5,5,14,2,3,3],[2,12,16,10,11,1],[1,6,8,5,5,10]),([10,11,8,5,6,15],[5,5,14,2,3,7],[2,12,16,10,11,3],[1,6,8,5,5,11]),([10,11,8,5,15,6],[5,5,14,2,7,13],[2,12,16,10,13,6],[1,6,8,5,6,13]),([10,11,8,5,15,15],[5,5,14,2,7,17],[2,12,16,10,13,8],[1,6,8,5,6,14])]) ∧
                (columnSum m N 1 = 11 →
                ∃ (x : Nat → Nat) (T : Nat),
                  Canonical (orbit 196 (t-12)) x T ∧ 12 ≤ T ∧
                  (∀ i, i < Q → nextColumns (columnSum x T) T i = columnSum w Q i) ∧
                  wordPrefix (columnSum x T) 6 ∈
                    SevenColumn.prefixPredecessors (wordPrefix (columnSum w Q) 6) ∧
                  wordPrefix (columnSum x T) 6 ∉
                    [[10,5,3,2,3,7],[10,5,3,2,3,16],[10,5,3,2,12,7],[10,5,3,11,12,7],[10,5,3,11,12,16],[10,5,12,2,3,7],[10,5,12,2,3,16],[10,5,12,2,12,7],[10,5,12,2,12,16],[10,14,3,2,12,16],[10,14,3,11,3,7],[10,14,3,11,3,16],[10,14,3,11,12,16],[10,14,12,2,3,7],[10,14,12,2,3,16],[10,14,12,2,12,7],[10,14,12,2,12,16],[10,14,12,11,3,7],[10,14,12,11,3,16],[10,14,12,11,12,7],[10,14,12,11,12,16],[10,5,3,2,3,8],[10,5,3,2,3,17],[10,5,3,2,12,8],[10,5,3,2,12,17],[10,5,3,11,12,8],[10,5,3,11,12,17],[10,5,12,2,3,8],[10,5,12,2,12,8],[10,5,12,2,12,17],[10,14,3,2,12,17],[10,14,3,11,3,8],[10,14,3,11,3,17],[10,14,3,11,12,17],[10,14,12,2,3,8],[10,14,12,2,3,17],[10,14,12,2,12,8],[10,14,12,2,12,17],[10,14,12,11,3,8],[10,14,12,11,3,17],[10,14,12,11,12,8],[10,14,12,11,12,17],[10,5,3,2,4,9],[10,5,3,2,4,18],[10,5,3,11,4,18],[10,5,12,2,13,18],[10,14,3,2,4,18],[10,14,3,11,4,9],[10,14,3,11,4,18],[10,14,12,2,4,9],[10,14,12,2,4,18],[10,14,12,2,13,18],[10,14,12,11,4,9],[10,14,12,11,4,18],[10,14,12,11,13,18]] ∧
                  wordPrefix (columnSum x T) 5 ∉
                    [[10,14,3,2,3],[10,14,3,2,12],[10,14,3,2,4],[10,14,3,2,13]] ∧
                  (wordPrefix (columnSum w Q) 6, wordPrefix (columnSum x T) 6) ∈
                    [([1,6,8,5,5,10],[10,5,3,2,12,16]),([1,6,8,5,5,10],[10,5,3,11,3,7]),([1,6,8,5,5,10],[10,5,3,11,3,16]),([1,6,8,5,5,10],[10,5,12,11,3,7]),([1,6,8,5,5,10],[10,5,12,11,3,16]),([1,6,8,5,5,10],[10,5,12,11,12,7]),([1,6,8,5,5,10],[10,5,12,11,12,16]),([1,6,8,5,5,10],[10,14,3,11,12,7]),([1,6,8,5,5,11],[10,5,3,11,3,8]),([1,6,8,5,5,11],[10,5,3,11,3,17]),([1,6,8,5,5,11],[10,5,12,2,3,17]),([1,6,8,5,5,11],[10,5,12,11,3,8]),([1,6,8,5,5,11],[10,5,12,11,3,17]),([1,6,8,5,5,11],[10,5,12,11,12,8]),([1,6,8,5,5,11],[10,5,12,11,12,17]),([1,6,8,5,5,11],[10,14,3,11,12,8]),([1,6,8,5,6,13],[10,5,3,2,13,18]),([1,6,8,5,6,13],[10,5,3,11,4,9]),([1,6,8,5,6,13],[10,5,3,11,13,18]),([1,6,8,5,6,13],[10,5,12,2,4,9]),([1,6,8,5,6,13],[10,5,12,2,4,18]),([1,6,8,5,6,13],[10,5,12,11,4,9]),([1,6,8,5,6,13],[10,5,12,11,4,18]),([1,6,8,5,6,13],[10,5,12,11,13,18]),([1,6,8,5,6,13],[10,14,3,11,13,18]),([1,6,8,5,6,14],[10,5,3,11,4,9]),([1,6,8,5,6,14],[10,5,12,2,4,9]),([1,6,8,5,6,14],[10,5,12,11,4,9])] ∧
                  carry (columnSum x T) T = 1 ∧ Q = T+1 ∧
                  [carry (columnSum x T) T, carry (columnSum w Q) Q,
                    carry (columnSum v R) R, carry (columnSum s P) P,
                    carry (columnSum m N) N] = [1,0,0,0,1] ∧
                  N = T+1 ∧ L = T+5 ∧
                  wordPrefix (columnSum w Q) 6 ≠ [1,6,8,5,6,13] ∧
                  (wordPrefix (columnSum w Q) 6, wordPrefix (columnSum x T) 6) ∈
                    [([1,6,8,5,5,10],[10,5,3,2,12,16]),([1,6,8,5,5,10],[10,5,3,11,3,7]),([1,6,8,5,5,10],[10,5,3,11,3,16]),([1,6,8,5,5,10],[10,5,12,11,3,7]),([1,6,8,5,5,10],[10,5,12,11,3,16]),([1,6,8,5,5,10],[10,5,12,11,12,7]),([1,6,8,5,5,10],[10,5,12,11,12,16]),([1,6,8,5,5,10],[10,14,3,11,12,7]),([1,6,8,5,5,11],[10,5,3,11,3,8]),([1,6,8,5,5,11],[10,5,3,11,3,17]),([1,6,8,5,5,11],[10,5,12,2,3,17]),([1,6,8,5,5,11],[10,5,12,11,3,8]),([1,6,8,5,5,11],[10,5,12,11,3,17]),([1,6,8,5,5,11],[10,5,12,11,12,8]),([1,6,8,5,5,11],[10,5,12,11,12,17]),([1,6,8,5,5,11],[10,14,3,11,12,8]),([1,6,8,5,6,14],[10,5,3,11,4,9]),([1,6,8,5,6,14],[10,5,12,2,4,9]),([1,6,8,5,6,14],[10,5,12,11,4,9])] ∧
                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →
                    ((columnSum x T) 6 = 9 ∨ (columnSum x T) 6 = 11 ∨ (columnSum x T) 6 = 12 ∨ (columnSum x T) 6 = 13 ∨ (columnSum x T) 6 = 14) ∧
    ((columnSum w Q) 6 = 1 ∨ (columnSum w Q) 6 = 2 ∨ (columnSum w Q) 6 = 3 ∨ (columnSum w Q) 6 = 4 ∨ (columnSum w Q) 6 = 9) ∧
    (columnSum m N) 6 ≠ 9 ∧
    ((columnSum m N) 6 = 0 →
      (columnSum x T) 6 = 11 ∧ (columnSum w Q) 6 = 1 ∧ (columnSum v R) 6 = 4 ∧ (columnSum s P) 6 = 9 ∧
      (columnSum w Q) 7 = 9 ∧ (columnSum v R) 7 = 9 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 0 ∧
      (columnSum x T) 7 = 7 + 9 * backCarry (columnSum x T) T 7 ∧
      carry (columnSum x T) 8 = backCarry (columnSum x T) T 7 ∧
      carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧ backCarry (columnSum s P) Q 8 = 1) ∧
    ((columnSum x T) 6 = 14 →
      (columnSum m N) 6 = 18 ∧ (columnSum x T) 7 = 9 ∧ (columnSum w Q) 7 = 4 ∧
      backCarry (columnSum x T) T 7 = 0 ∧ backCarry (columnSum x T) T 8 = 0 ∧
      carry (columnSum x T) 8 = 1 ∧ carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      (columnSum v R) 7 = 8 + backCarry (columnSum w Q) Q 8 ∧
      (columnSum s P) 7 = 16 + 2 * backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ∧
      (columnSum m N) 7 = 13 + 4 * backCarry (columnSum w Q) Q 8 + 2 * backCarry (columnSum v R) Q 8 + backCarry (columnSum s P) Q 8 ∧
      backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ≤ 1 ∧ 13 ≤ (columnSum m N) 7 ∧ (columnSum m N) 7 ≤ 18)) ∧
                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →
                    columnSum f U 5 = 15 →
                    (((columnSum k K) 6=14 ∧ (columnSum j J) 6=9 ∧ (columnSum c C) 6=9 ∧ nextColumns (columnSum c C) (N+1) 6=0 ∧
    backCarry (columnSum k K) (N+1) 7=0 ∧
    backCarry (columnSum j J) (N+1) 7=1 ∧
    backCarry (columnSum c C) (N+1) 7=1 ∧
    (((columnSum m N) 6=8 ∧ backCarry (columnSum m N) N 6=0 ∧ carry (columnSum m N) 7=0) ∨
     ((columnSum m N) 6=17 ∧ backCarry (columnSum m N) N 6=1 ∧ carry (columnSum m N) 7=1))) ∧
                    ((((columnSum x T) 6 = 9 ∨ (columnSum x T) 6 = 11 ∨ (columnSum x T) 6 = 12 ∨ (columnSum x T) 6 = 13 ∨ (columnSum x T) 6 = 14) ∧
    ((columnSum w Q) 6 = 1 ∨ (columnSum w Q) 6 = 2 ∨ (columnSum w Q) 6 = 3 ∨ (columnSum w Q) 6 = 4 ∨ (columnSum w Q) 6 = 9) ∧
    (columnSum m N) 6 ≠ 9 ∧
    ((columnSum m N) 6 = 0 →
      (columnSum x T) 6 = 11 ∧ (columnSum w Q) 6 = 1 ∧ (columnSum v R) 6 = 4 ∧ (columnSum s P) 6 = 9 ∧
      (columnSum w Q) 7 = 9 ∧ (columnSum v R) 7 = 9 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 0 ∧
      (columnSum x T) 7 = 7 + 9 * backCarry (columnSum x T) T 7 ∧
      carry (columnSum x T) 8 = backCarry (columnSum x T) T 7 ∧
      carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧ backCarry (columnSum s P) Q 8 = 1) ∧
    ((columnSum x T) 6 = 14 →
      (columnSum m N) 6 = 18 ∧ (columnSum x T) 7 = 9 ∧ (columnSum w Q) 7 = 4 ∧
      backCarry (columnSum x T) T 7 = 0 ∧ backCarry (columnSum x T) T 8 = 0 ∧
      carry (columnSum x T) 8 = 1 ∧ carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      (columnSum v R) 7 = 8 + backCarry (columnSum w Q) Q 8 ∧
      (columnSum s P) 7 = 16 + 2 * backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ∧
      (columnSum m N) 7 = 13 + 4 * backCarry (columnSum w Q) Q 8 + 2 * backCarry (columnSum v R) Q 8 + backCarry (columnSum s P) Q 8 ∧
      backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ≤ 1 ∧ 13 ≤ (columnSum m N) 7 ∧ (columnSum m N) 7 ≤ 18)) ∧
    (((columnSum m N) 6 = 8 ∧ (columnSum x T) 6 = 12 ∧ (columnSum w Q) 6 = 2 ∧ (columnSum v R) 6 = 6 ∧ (columnSum s P) 6 = 13 ∧
      (columnSum w Q) 7 = 9 ∧ (columnSum v R) 7 = 9 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 0 ∧ (columnSum k K) 7 = 8 ∧
      (columnSum x T) 7 = 6 + 9 * backCarry (columnSum x T) T 7 ∧
      carry (columnSum x T) 8 = backCarry (columnSum x T) T 7 ∧
      carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧ backCarry (columnSum s P) Q 8 = 1 ∧
      backCarry (columnSum m N) Q 6 = 0 ∧ carry (columnSum m N) 7 = 0 ∧
      backCarry (columnSum m N) Q 7 = 0 ∧ carry (columnSum m N) 8 = 0) ∨
     ((columnSum m N) 6 = 17 ∧ (columnSum x T) 6 = 9 ∧ (columnSum w Q) 6 = 9 ∧ (columnSum v R) 6 = 9 ∧ (columnSum s P) 6 = 18 ∧
      backCarry (columnSum x T) T 7 = 1 ∧ carry (columnSum x T) 7 = 0 ∧
      carry (columnSum w Q) 7 = 1 ∧ carry (columnSum v R) 7 = 0 ∧ carry (columnSum s P) 7 = 1 ∧
      backCarry (columnSum w Q) Q 7 = 0 ∧ backCarry (columnSum v R) Q 7 = 0 ∧ backCarry (columnSum s P) Q 7 = 0 ∧
      backCarry (columnSum m N) Q 6 = 1 ∧ carry (columnSum m N) 7 = 1 ∧
      carry (columnSum x T) 8 = 1 ∧ carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧
      (((columnSum x T) 7 = 10 ∧ (columnSum w Q) 7 = 0 ∧ (columnSum v R) 7 = 2 ∧ (columnSum s P) 7 = 4 ∧
        backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 0 ∧ carry (columnSum s P) 8 = 0 ∧
        (((columnSum m N) 7 = 9 ∧ backCarry (columnSum s P) Q 8 = 0) ∨
         ((columnSum m N) 7 = 10 ∧ backCarry (columnSum s P) Q 8 = 1))) ∨
       ((columnSum x T) 7 = 11 ∧ (columnSum w Q) 7 = 1 ∧ (columnSum v R) 7 = 4 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 9 ∧
        backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧
        backCarry (columnSum s P) Q 8 = 0 ∧ carry (columnSum s P) 8 = 1)) ∧
      ((columnSum m N) 7 = 9 → (columnSum k K) 7 = 7 + backCarry (columnSum m N) Q 8) ∧
      ((columnSum m N) 7 = 10 → (columnSum k K) 7 = 9 ∧ backCarry (columnSum k K) (Q+1) 8 = 0))))) ∧
                    ((columnSum m N) 6 = 8 →
                    (columnSum m N) 8 ≤ 4 ∧
                    ∃ phaseCount : Nat, 8+2*phaseCount < T ∧
                      ((columnSum w Q) (8+2*phaseCount) = 14 ∧ (columnSum v R) (8+2*phaseCount) = 9 ∧ (columnSum s P) (8+2*phaseCount) = 9 ∧ (columnSum m N) (8+2*phaseCount) = 0 ∧
    (columnSum x T) (8+2*phaseCount) = 8 + 9 * backCarry (columnSum x T) T (8+2*phaseCount) ∧
    carry (columnSum x T) ((8+2*phaseCount)+1) = backCarry (columnSum x T) T (8+2*phaseCount) ∧
    carry (columnSum w Q) ((8+2*phaseCount)+1) = 1 ∧ carry (columnSum v R) ((8+2*phaseCount)+1) = 0 ∧ carry (columnSum s P) ((8+2*phaseCount)+1) = 1 ∧
    backCarry (columnSum w Q) Q ((8+2*phaseCount)+1) = 1 ∧ backCarry (columnSum v R) Q ((8+2*phaseCount)+1) = 1 ∧
    backCarry (columnSum s P) Q ((8+2*phaseCount)+1) = 1) ∧
                      ∀ phaseIndex : Nat, phaseIndex < phaseCount →
                        (((columnSum w Q) (8+2*phaseIndex) = 9 ∧ (columnSum v R) (8+2*phaseIndex) = 9 ∧ (columnSum s P) (8+2*phaseIndex) = 9 ∧ (columnSum m N) (8+2*phaseIndex) = 0 ∧
  (columnSum x T) (8+2*phaseIndex) = 3 + 9 * backCarry (columnSum x T) T (8+2*phaseIndex) ∧
  carry (columnSum x T) ((8+2*phaseIndex)+1) = backCarry (columnSum x T) T (8+2*phaseIndex) ∧
  carry (columnSum w Q) ((8+2*phaseIndex)+1) = 0 ∧ carry (columnSum v R) ((8+2*phaseIndex)+1) = 0 ∧ carry (columnSum s P) ((8+2*phaseIndex)+1) = 1 ∧
  backCarry (columnSum w Q) Q ((8+2*phaseIndex)+1) = 1 ∧ backCarry (columnSum v R) Q ((8+2*phaseIndex)+1) = 1 ∧
  backCarry (columnSum s P) Q ((8+2*phaseIndex)+1) = 1) ∧
                    ((columnSum w Q) (8+2*phaseIndex+1) = 9 ∧ (columnSum v R) (8+2*phaseIndex+1) = 9 ∧ (columnSum s P) (8+2*phaseIndex+1) = 9 ∧ (columnSum m N) (8+2*phaseIndex+1) = 0 ∧
  (columnSum x T) (8+2*phaseIndex+1) = 6 + 9 * backCarry (columnSum x T) T (8+2*phaseIndex+1) ∧
  carry (columnSum x T) ((8+2*phaseIndex+1)+1) = backCarry (columnSum x T) T (8+2*phaseIndex+1) ∧
  carry (columnSum w Q) ((8+2*phaseIndex+1)+1) = 0 ∧ carry (columnSum v R) ((8+2*phaseIndex+1)+1) = 0 ∧ carry (columnSum s P) ((8+2*phaseIndex+1)+1) = 1 ∧
  backCarry (columnSum w Q) Q ((8+2*phaseIndex+1)+1) = 1 ∧ backCarry (columnSum v R) Q ((8+2*phaseIndex+1)+1) = 1 ∧
  backCarry (columnSum s P) Q ((8+2*phaseIndex+1)+1) = 1))))))) ∧
    (r = 6 → columnSum d L 5 = 14 →
      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →
      columnSum a V 5 = 14 ∧ columnSum e W 5 = 9 ∧
      ∃ (j k : Nat → Nat) (J K : Nat),
        (Canonical (orbit 196 (t-6)) j J ∧
        Canonical (orbit 196 (t-7)) k K ∧
        J = C ∧ K = J ∧
        wordPrefix (columnSum j J) 5 = [2,7,1,8,4] ∧
        wordPrefix (columnSum k K) 5 = [1,3,10,13,11] ∧
        carry (columnSum j J) J = 0 ∧ carry (columnSum k K) K = 0 ∧
        columnSum k K 5 = 12 ∧
        carry (columnSum k K) 6 = 1 ∧ carry (columnSum j J) 6 = 0 ∧
        carry (columnSum c C) 6 = 1 ∧ carry (columnSum b B) 6 = 0 ∧
        backCarry (columnSum j J) J 6 = 1 ∧
        ((columnSum f U 5 = 6 ∧ columnSum j J 5 = 5 ∧
          columnSum c C 5 = 11 ∧ columnSum b B 5 = 2 ∧
          backCarry (columnSum k K) K 6 = 0 ∧
          backCarry (columnSum c C) C 6 = 0 ∧
          backCarry (columnSum b B) B 6 = 1) ∨
         (columnSum f U 5 = 15 ∧ columnSum j J 5 = 6 ∧
          columnSum c C 5 = 13 ∧ columnSum b B 5 = 7 ∧
          backCarry (columnSum k K) K 6 = 1 ∧
          backCarry (columnSum c C) C 6 = 1 ∧
          backCarry (columnSum b B) B 6 = 0))) ∧
        ∃ (m : Nat → Nat) (N : Nat),
          (Canonical (orbit 196 (t-8)) m N ∧
          K = N+1 ∧ L = N+4 ∧ 13 ≤ N ∧ 17 ≤ L ∧
          wordPrefix (columnSum m N) 5 ∈ [[10,2,8,5,6],[10,2,8,5,15],[10,2,8,14,6],[10,2,8,14,15],[10,2,17,5,6],[10,2,17,5,15],[10,2,17,14,6],[10,2,17,14,15],[10,11,8,5,6],[10,11,8,5,15],[10,11,8,14,6],[10,11,8,14,15],[10,11,17,5,6],[10,11,17,5,15],[10,11,17,14,6],[10,11,17,14,15]] ∧
          carry (columnSum m N) N = 1 ∧
          (∀ i, i < K → nextColumns (columnSum m N) N i = columnSum k K i) ∧
          carry (columnSum m N) 5 = backCarry (columnSum m N) N 4 ∧
          columnSum m N 5 = 6 + 9 * backCarry (columnSum m N) N 5 ∧
          carry (columnSum m N) 6 = backCarry (columnSum m N) N 5 ∧
          ((columnSum m N 5 = 6 ∧ carry (columnSum m N) 6 = 0 ∧
            backCarry (columnSum m N) N 5 = 0) ∨
           (columnSum m N 5 = 15 ∧ carry (columnSum m N) 6 = 1 ∧
            backCarry (columnSum m N) N 5 = 1))) ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,6] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,15] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,11,17,14,15] ∧
          (columnSum m N 2 = 17 → columnSum m N 3 = 14 →
            wordPrefix (columnSum m N) 5 = [10,11,17,14,6]) ∧
          ∃ (s : Nat → Nat) (P : Nat),
            ((Canonical (orbit 196 (t-9)) s P ∧ 12 ≤ P ∧
            (∀ i, i < N → nextColumns (columnSum s P) P i = columnSum m N i) ∧
            wordPrefix (columnSum s P) 6 ∈
              SevenColumn.prefixPredecessors (wordPrefix (columnSum m N) 6) ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,6] ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,15] ∧
            ((columnSum s P 0 = 5 ∧ carry (columnSum s P) P = 0 ∧ P = N ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 0) ∨
             (columnSum s P 0 = 9 ∧ carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 1 ∧
              columnSum m N 1 = 2 ∧ columnSum m N 2 = 8 ∧
              ((columnSum m N 3 = 5 ∧ columnSum m N 4 = 6) ∨
               (columnSum m N 3 = 14 ∧ columnSum m N 4 = 15))))) ∧
            (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6) ∈ [([10,2,8,14,15,15],[9,12,5,9,6,9]),([10,2,8,14,15,15],[9,12,5,9,6,18]),([10,11,8,5,6,6],[5,5,14,2,3,3]),([10,11,8,5,6,15],[5,5,14,2,3,7]),([10,11,8,5,15,6],[5,5,14,2,7,13]),([10,11,8,5,15,15],[5,5,14,2,7,17])] ∧
            ((columnSum m N 1 = 2 ∧
              carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              columnSum m N 5 = 15 ∧
              (columnSum s P 5 = 9 ∨ columnSum s P 5 = 18)) ∨
             (columnSum m N 1 = 11 ∧
              carry (columnSum s P) P = 0 ∧ P = N))) ∧
            ∃ (v : Nat → Nat) (R : Nat),
              (Canonical (orbit 196 (t-10)) v R ∧ 11 ≤ R ∧ R ≤ P ∧
              (∀ i, i < P → nextColumns (columnSum v R) R i = columnSum s P i) ∧
              columnSum s P 5 ≠ 9 ∧
              (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                wordPrefix (columnSum v R) 6) ∈ [([10,2,8,14,15,15],[9,12,5,9,6,18],[18,12,11,16,9,8]),([10,11,8,5,6,6],[5,5,14,2,3,3],[2,12,16,10,11,1]),([10,11,8,5,6,15],[5,5,14,2,3,7],[2,12,16,10,11,3]),([10,11,8,5,15,6],[5,5,14,2,7,13],[2,12,16,10,13,6]),([10,11,8,5,15,15],[5,5,14,2,7,17],[2,12,16,10,13,8])] ∧
              ((columnSum m N 1 = 2 ∧ columnSum s P 5 = 18 ∧
                carry (columnSum v R) R = 1 ∧ P = R+1 ∧ N = R+2) ∨
               (columnSum m N 1 = 11 ∧
                carry (columnSum v R) R = 0 ∧ P = R ∧ N = R))) ∧
              ∃ (w : Nat → Nat) (Q : Nat),
                (Canonical (orbit 196 (t-11)) w Q ∧ Q = R ∧
                (∀ i, i < R → nextColumns (columnSum w Q) Q i = columnSum v R i) ∧
                carry (columnSum w Q) Q = 0 ∧
                (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                  wordPrefix (columnSum v R) 6, wordPrefix (columnSum w Q) 6) ∈
                  [([10,2,8,14,15,15],[9,12,5,9,6,18],[18,12,11,16,9,8],[9,6,5,18,4,4]),([10,11,8,5,6,6],[5,5,14,2,3,3],[2,12,16,10,11,1],[1,6,8,5,5,10]),([10,11,8,5,6,15],[5,5,14,2,3,7],[2,12,16,10,11,3],[1,6,8,5,5,11]),([10,11,8,5,15,6],[5,5,14,2,7,13],[2,12,16,10,13,6],[1,6,8,5,6,13]),([10,11,8,5,15,15],[5,5,14,2,7,17],[2,12,16,10,13,8],[1,6,8,5,6,14])]) ∧
                (columnSum m N 1 = 11 →
                ∃ (x : Nat → Nat) (T : Nat),
                  Canonical (orbit 196 (t-12)) x T ∧ 12 ≤ T ∧
                  (∀ i, i < Q → nextColumns (columnSum x T) T i = columnSum w Q i) ∧
                  wordPrefix (columnSum x T) 6 ∈
                    SevenColumn.prefixPredecessors (wordPrefix (columnSum w Q) 6) ∧
                  wordPrefix (columnSum x T) 6 ∉
                    [[10,5,3,2,3,7],[10,5,3,2,3,16],[10,5,3,2,12,7],[10,5,3,11,12,7],[10,5,3,11,12,16],[10,5,12,2,3,7],[10,5,12,2,3,16],[10,5,12,2,12,7],[10,5,12,2,12,16],[10,14,3,2,12,16],[10,14,3,11,3,7],[10,14,3,11,3,16],[10,14,3,11,12,16],[10,14,12,2,3,7],[10,14,12,2,3,16],[10,14,12,2,12,7],[10,14,12,2,12,16],[10,14,12,11,3,7],[10,14,12,11,3,16],[10,14,12,11,12,7],[10,14,12,11,12,16],[10,5,3,2,3,8],[10,5,3,2,3,17],[10,5,3,2,12,8],[10,5,3,2,12,17],[10,5,3,11,12,8],[10,5,3,11,12,17],[10,5,12,2,3,8],[10,5,12,2,12,8],[10,5,12,2,12,17],[10,14,3,2,12,17],[10,14,3,11,3,8],[10,14,3,11,3,17],[10,14,3,11,12,17],[10,14,12,2,3,8],[10,14,12,2,3,17],[10,14,12,2,12,8],[10,14,12,2,12,17],[10,14,12,11,3,8],[10,14,12,11,3,17],[10,14,12,11,12,8],[10,14,12,11,12,17],[10,5,3,2,4,9],[10,5,3,2,4,18],[10,5,3,11,4,18],[10,5,12,2,13,18],[10,14,3,2,4,18],[10,14,3,11,4,9],[10,14,3,11,4,18],[10,14,12,2,4,9],[10,14,12,2,4,18],[10,14,12,2,13,18],[10,14,12,11,4,9],[10,14,12,11,4,18],[10,14,12,11,13,18]] ∧
                  wordPrefix (columnSum x T) 5 ∉
                    [[10,14,3,2,3],[10,14,3,2,12],[10,14,3,2,4],[10,14,3,2,13]] ∧
                  (wordPrefix (columnSum w Q) 6, wordPrefix (columnSum x T) 6) ∈
                    [([1,6,8,5,5,10],[10,5,3,2,12,16]),([1,6,8,5,5,10],[10,5,3,11,3,7]),([1,6,8,5,5,10],[10,5,3,11,3,16]),([1,6,8,5,5,10],[10,5,12,11,3,7]),([1,6,8,5,5,10],[10,5,12,11,3,16]),([1,6,8,5,5,10],[10,5,12,11,12,7]),([1,6,8,5,5,10],[10,5,12,11,12,16]),([1,6,8,5,5,10],[10,14,3,11,12,7]),([1,6,8,5,5,11],[10,5,3,11,3,8]),([1,6,8,5,5,11],[10,5,3,11,3,17]),([1,6,8,5,5,11],[10,5,12,2,3,17]),([1,6,8,5,5,11],[10,5,12,11,3,8]),([1,6,8,5,5,11],[10,5,12,11,3,17]),([1,6,8,5,5,11],[10,5,12,11,12,8]),([1,6,8,5,5,11],[10,5,12,11,12,17]),([1,6,8,5,5,11],[10,14,3,11,12,8]),([1,6,8,5,6,13],[10,5,3,2,13,18]),([1,6,8,5,6,13],[10,5,3,11,4,9]),([1,6,8,5,6,13],[10,5,3,11,13,18]),([1,6,8,5,6,13],[10,5,12,2,4,9]),([1,6,8,5,6,13],[10,5,12,2,4,18]),([1,6,8,5,6,13],[10,5,12,11,4,9]),([1,6,8,5,6,13],[10,5,12,11,4,18]),([1,6,8,5,6,13],[10,5,12,11,13,18]),([1,6,8,5,6,13],[10,14,3,11,13,18]),([1,6,8,5,6,14],[10,5,3,11,4,9]),([1,6,8,5,6,14],[10,5,12,2,4,9]),([1,6,8,5,6,14],[10,5,12,11,4,9])] ∧
                  carry (columnSum x T) T = 1 ∧ Q = T+1 ∧
                  [carry (columnSum x T) T, carry (columnSum w Q) Q,
                    carry (columnSum v R) R, carry (columnSum s P) P,
                    carry (columnSum m N) N] = [1,0,0,0,1] ∧
                  N = T+1 ∧ L = T+5 ∧
                  wordPrefix (columnSum w Q) 6 ≠ [1,6,8,5,6,13] ∧
                  (wordPrefix (columnSum w Q) 6, wordPrefix (columnSum x T) 6) ∈
                    [([1,6,8,5,5,10],[10,5,3,2,12,16]),([1,6,8,5,5,10],[10,5,3,11,3,7]),([1,6,8,5,5,10],[10,5,3,11,3,16]),([1,6,8,5,5,10],[10,5,12,11,3,7]),([1,6,8,5,5,10],[10,5,12,11,3,16]),([1,6,8,5,5,10],[10,5,12,11,12,7]),([1,6,8,5,5,10],[10,5,12,11,12,16]),([1,6,8,5,5,10],[10,14,3,11,12,7]),([1,6,8,5,5,11],[10,5,3,11,3,8]),([1,6,8,5,5,11],[10,5,3,11,3,17]),([1,6,8,5,5,11],[10,5,12,2,3,17]),([1,6,8,5,5,11],[10,5,12,11,3,8]),([1,6,8,5,5,11],[10,5,12,11,3,17]),([1,6,8,5,5,11],[10,5,12,11,12,8]),([1,6,8,5,5,11],[10,5,12,11,12,17]),([1,6,8,5,5,11],[10,14,3,11,12,8]),([1,6,8,5,6,14],[10,5,3,11,4,9]),([1,6,8,5,6,14],[10,5,12,2,4,9]),([1,6,8,5,6,14],[10,5,12,11,4,9])] ∧
                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →
                    ((columnSum x T) 6 = 9 ∨ (columnSum x T) 6 = 11 ∨ (columnSum x T) 6 = 12 ∨ (columnSum x T) 6 = 13 ∨ (columnSum x T) 6 = 14) ∧
    ((columnSum w Q) 6 = 1 ∨ (columnSum w Q) 6 = 2 ∨ (columnSum w Q) 6 = 3 ∨ (columnSum w Q) 6 = 4 ∨ (columnSum w Q) 6 = 9) ∧
    (columnSum m N) 6 ≠ 9 ∧
    ((columnSum m N) 6 = 0 →
      (columnSum x T) 6 = 11 ∧ (columnSum w Q) 6 = 1 ∧ (columnSum v R) 6 = 4 ∧ (columnSum s P) 6 = 9 ∧
      (columnSum w Q) 7 = 9 ∧ (columnSum v R) 7 = 9 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 0 ∧
      (columnSum x T) 7 = 7 + 9 * backCarry (columnSum x T) T 7 ∧
      carry (columnSum x T) 8 = backCarry (columnSum x T) T 7 ∧
      carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧ backCarry (columnSum s P) Q 8 = 1) ∧
    ((columnSum x T) 6 = 14 →
      (columnSum m N) 6 = 18 ∧ (columnSum x T) 7 = 9 ∧ (columnSum w Q) 7 = 4 ∧
      backCarry (columnSum x T) T 7 = 0 ∧ backCarry (columnSum x T) T 8 = 0 ∧
      carry (columnSum x T) 8 = 1 ∧ carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      (columnSum v R) 7 = 8 + backCarry (columnSum w Q) Q 8 ∧
      (columnSum s P) 7 = 16 + 2 * backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ∧
      (columnSum m N) 7 = 13 + 4 * backCarry (columnSum w Q) Q 8 + 2 * backCarry (columnSum v R) Q 8 + backCarry (columnSum s P) Q 8 ∧
      backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ≤ 1 ∧ 13 ≤ (columnSum m N) 7 ∧ (columnSum m N) 7 ≤ 18)) ∧
                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →
                    columnSum f U 5 = 15 →
                    (((columnSum k K) 6=14 ∧ (columnSum j J) 6=9 ∧ (columnSum c C) 6=9 ∧ nextColumns (columnSum c C) (N+1) 6=0 ∧
    backCarry (columnSum k K) (N+1) 7=0 ∧
    backCarry (columnSum j J) (N+1) 7=1 ∧
    backCarry (columnSum c C) (N+1) 7=1 ∧
    (((columnSum m N) 6=8 ∧ backCarry (columnSum m N) N 6=0 ∧ carry (columnSum m N) 7=0) ∨
     ((columnSum m N) 6=17 ∧ backCarry (columnSum m N) N 6=1 ∧ carry (columnSum m N) 7=1))) ∧
                    ((((columnSum x T) 6 = 9 ∨ (columnSum x T) 6 = 11 ∨ (columnSum x T) 6 = 12 ∨ (columnSum x T) 6 = 13 ∨ (columnSum x T) 6 = 14) ∧
    ((columnSum w Q) 6 = 1 ∨ (columnSum w Q) 6 = 2 ∨ (columnSum w Q) 6 = 3 ∨ (columnSum w Q) 6 = 4 ∨ (columnSum w Q) 6 = 9) ∧
    (columnSum m N) 6 ≠ 9 ∧
    ((columnSum m N) 6 = 0 →
      (columnSum x T) 6 = 11 ∧ (columnSum w Q) 6 = 1 ∧ (columnSum v R) 6 = 4 ∧ (columnSum s P) 6 = 9 ∧
      (columnSum w Q) 7 = 9 ∧ (columnSum v R) 7 = 9 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 0 ∧
      (columnSum x T) 7 = 7 + 9 * backCarry (columnSum x T) T 7 ∧
      carry (columnSum x T) 8 = backCarry (columnSum x T) T 7 ∧
      carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧ backCarry (columnSum s P) Q 8 = 1) ∧
    ((columnSum x T) 6 = 14 →
      (columnSum m N) 6 = 18 ∧ (columnSum x T) 7 = 9 ∧ (columnSum w Q) 7 = 4 ∧
      backCarry (columnSum x T) T 7 = 0 ∧ backCarry (columnSum x T) T 8 = 0 ∧
      carry (columnSum x T) 8 = 1 ∧ carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      (columnSum v R) 7 = 8 + backCarry (columnSum w Q) Q 8 ∧
      (columnSum s P) 7 = 16 + 2 * backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ∧
      (columnSum m N) 7 = 13 + 4 * backCarry (columnSum w Q) Q 8 + 2 * backCarry (columnSum v R) Q 8 + backCarry (columnSum s P) Q 8 ∧
      backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ≤ 1 ∧ 13 ≤ (columnSum m N) 7 ∧ (columnSum m N) 7 ≤ 18)) ∧
    (((columnSum m N) 6 = 8 ∧ (columnSum x T) 6 = 12 ∧ (columnSum w Q) 6 = 2 ∧ (columnSum v R) 6 = 6 ∧ (columnSum s P) 6 = 13 ∧
      (columnSum w Q) 7 = 9 ∧ (columnSum v R) 7 = 9 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 0 ∧ (columnSum k K) 7 = 8 ∧
      (columnSum x T) 7 = 6 + 9 * backCarry (columnSum x T) T 7 ∧
      carry (columnSum x T) 8 = backCarry (columnSum x T) T 7 ∧
      carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧ backCarry (columnSum s P) Q 8 = 1 ∧
      backCarry (columnSum m N) Q 6 = 0 ∧ carry (columnSum m N) 7 = 0 ∧
      backCarry (columnSum m N) Q 7 = 0 ∧ carry (columnSum m N) 8 = 0) ∨
     ((columnSum m N) 6 = 17 ∧ (columnSum x T) 6 = 9 ∧ (columnSum w Q) 6 = 9 ∧ (columnSum v R) 6 = 9 ∧ (columnSum s P) 6 = 18 ∧
      backCarry (columnSum x T) T 7 = 1 ∧ carry (columnSum x T) 7 = 0 ∧
      carry (columnSum w Q) 7 = 1 ∧ carry (columnSum v R) 7 = 0 ∧ carry (columnSum s P) 7 = 1 ∧
      backCarry (columnSum w Q) Q 7 = 0 ∧ backCarry (columnSum v R) Q 7 = 0 ∧ backCarry (columnSum s P) Q 7 = 0 ∧
      backCarry (columnSum m N) Q 6 = 1 ∧ carry (columnSum m N) 7 = 1 ∧
      carry (columnSum x T) 8 = 1 ∧ carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧
      (((columnSum x T) 7 = 10 ∧ (columnSum w Q) 7 = 0 ∧ (columnSum v R) 7 = 2 ∧ (columnSum s P) 7 = 4 ∧
        backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 0 ∧ carry (columnSum s P) 8 = 0 ∧
        (((columnSum m N) 7 = 9 ∧ backCarry (columnSum s P) Q 8 = 0) ∨
         ((columnSum m N) 7 = 10 ∧ backCarry (columnSum s P) Q 8 = 1))) ∨
       ((columnSum x T) 7 = 11 ∧ (columnSum w Q) 7 = 1 ∧ (columnSum v R) 7 = 4 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 9 ∧
        backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧
        backCarry (columnSum s P) Q 8 = 0 ∧ carry (columnSum s P) 8 = 1)) ∧
      ((columnSum m N) 7 = 9 → (columnSum k K) 7 = 7 + backCarry (columnSum m N) Q 8) ∧
      ((columnSum m N) 7 = 10 → (columnSum k K) 7 = 9 ∧ backCarry (columnSum k K) (Q+1) 8 = 0))))) ∧
                    ((columnSum m N) 6 = 8 →
                    (columnSum m N) 8 ≤ 4 ∧
                    ∃ phaseCount : Nat, 8+2*phaseCount < T ∧
                      ((columnSum w Q) (8+2*phaseCount) = 14 ∧ (columnSum v R) (8+2*phaseCount) = 9 ∧ (columnSum s P) (8+2*phaseCount) = 9 ∧ (columnSum m N) (8+2*phaseCount) = 0 ∧
    (columnSum x T) (8+2*phaseCount) = 8 + 9 * backCarry (columnSum x T) T (8+2*phaseCount) ∧
    carry (columnSum x T) ((8+2*phaseCount)+1) = backCarry (columnSum x T) T (8+2*phaseCount) ∧
    carry (columnSum w Q) ((8+2*phaseCount)+1) = 1 ∧ carry (columnSum v R) ((8+2*phaseCount)+1) = 0 ∧ carry (columnSum s P) ((8+2*phaseCount)+1) = 1 ∧
    backCarry (columnSum w Q) Q ((8+2*phaseCount)+1) = 1 ∧ backCarry (columnSum v R) Q ((8+2*phaseCount)+1) = 1 ∧
    backCarry (columnSum s P) Q ((8+2*phaseCount)+1) = 1) ∧
                      ∀ phaseIndex : Nat, phaseIndex < phaseCount →
                        (((columnSum w Q) (8+2*phaseIndex) = 9 ∧ (columnSum v R) (8+2*phaseIndex) = 9 ∧ (columnSum s P) (8+2*phaseIndex) = 9 ∧ (columnSum m N) (8+2*phaseIndex) = 0 ∧
  (columnSum x T) (8+2*phaseIndex) = 3 + 9 * backCarry (columnSum x T) T (8+2*phaseIndex) ∧
  carry (columnSum x T) ((8+2*phaseIndex)+1) = backCarry (columnSum x T) T (8+2*phaseIndex) ∧
  carry (columnSum w Q) ((8+2*phaseIndex)+1) = 0 ∧ carry (columnSum v R) ((8+2*phaseIndex)+1) = 0 ∧ carry (columnSum s P) ((8+2*phaseIndex)+1) = 1 ∧
  backCarry (columnSum w Q) Q ((8+2*phaseIndex)+1) = 1 ∧ backCarry (columnSum v R) Q ((8+2*phaseIndex)+1) = 1 ∧
  backCarry (columnSum s P) Q ((8+2*phaseIndex)+1) = 1) ∧
                    ((columnSum w Q) (8+2*phaseIndex+1) = 9 ∧ (columnSum v R) (8+2*phaseIndex+1) = 9 ∧ (columnSum s P) (8+2*phaseIndex+1) = 9 ∧ (columnSum m N) (8+2*phaseIndex+1) = 0 ∧
  (columnSum x T) (8+2*phaseIndex+1) = 6 + 9 * backCarry (columnSum x T) T (8+2*phaseIndex+1) ∧
  carry (columnSum x T) ((8+2*phaseIndex+1)+1) = backCarry (columnSum x T) T (8+2*phaseIndex+1) ∧
  carry (columnSum w Q) ((8+2*phaseIndex+1)+1) = 0 ∧ carry (columnSum v R) ((8+2*phaseIndex+1)+1) = 0 ∧ carry (columnSum s P) ((8+2*phaseIndex+1)+1) = 1 ∧
  backCarry (columnSum w Q) Q ((8+2*phaseIndex+1)+1) = 1 ∧ backCarry (columnSum v R) Q ((8+2*phaseIndex+1)+1) = 1 ∧
  backCarry (columnSum s P) Q ((8+2*phaseIndex+1)+1) = 1)))) ∧
                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →
                    (columnSum f U 5 = 6 →
                      columnSum m N 6 = 3 ∨ columnSum m N 6 = 12) ∧
                    (((columnSum e W) 6=11 ∨ (columnSum e W) 6=12) ∧
    ((columnSum d L) 6=1 ∨ (columnSum d L) 6=2) ∧
    (columnSum e W) 6=(columnSum d L) 6+10 ∧
    carry (columnSum e W) 6=0 ∧ carry (columnSum e W) 7=1 ∧
    backCarry (columnSum e W) (U+2) 5=1 ∧ backCarry (columnSum e W) (U+2) 6=1 ∧
    (((columnSum f U) 5=15 ∧ (columnSum b B) 6=0 ∧ (columnSum f U) 6=backCarry (columnSum b B) U 7 ∧
       (columnSum f U) 6≤1 ∧ (columnSum a V) 6=(columnSum f U) 6+6 ∧ (columnSum e W) 6=(columnSum f U) 6+11) ∨
     ((columnSum f U) 5=6 ∧ (columnSum b B) 6=9 ∧ backCarry (columnSum b B) U 6=1 ∧
       (columnSum f U) 6=9 ∧ (columnSum a V) 6=15+backCarry (columnSum f U) U 6 ∧
       (columnSum e W) 6=11+backCarry (columnSum f U) U 6))))))) ∧
    (r = 6 → columnSum d L 5 = 14 →
      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →
      columnSum a V 5 = 14 ∧ columnSum e W 5 = 9 ∧
      ∃ (j k : Nat → Nat) (J K : Nat),
        (Canonical (orbit 196 (t-6)) j J ∧
        Canonical (orbit 196 (t-7)) k K ∧
        J = C ∧ K = J ∧
        wordPrefix (columnSum j J) 5 = [2,7,1,8,4] ∧
        wordPrefix (columnSum k K) 5 = [1,3,10,13,11] ∧
        carry (columnSum j J) J = 0 ∧ carry (columnSum k K) K = 0 ∧
        columnSum k K 5 = 12 ∧
        carry (columnSum k K) 6 = 1 ∧ carry (columnSum j J) 6 = 0 ∧
        carry (columnSum c C) 6 = 1 ∧ carry (columnSum b B) 6 = 0 ∧
        backCarry (columnSum j J) J 6 = 1 ∧
        ((columnSum f U 5 = 6 ∧ columnSum j J 5 = 5 ∧
          columnSum c C 5 = 11 ∧ columnSum b B 5 = 2 ∧
          backCarry (columnSum k K) K 6 = 0 ∧
          backCarry (columnSum c C) C 6 = 0 ∧
          backCarry (columnSum b B) B 6 = 1) ∨
         (columnSum f U 5 = 15 ∧ columnSum j J 5 = 6 ∧
          columnSum c C 5 = 13 ∧ columnSum b B 5 = 7 ∧
          backCarry (columnSum k K) K 6 = 1 ∧
          backCarry (columnSum c C) C 6 = 1 ∧
          backCarry (columnSum b B) B 6 = 0))) ∧
        ∃ (m : Nat → Nat) (N : Nat),
          (Canonical (orbit 196 (t-8)) m N ∧
          K = N+1 ∧ L = N+4 ∧ 13 ≤ N ∧ 17 ≤ L ∧
          wordPrefix (columnSum m N) 5 ∈ [[10,2,8,5,6],[10,2,8,5,15],[10,2,8,14,6],[10,2,8,14,15],[10,2,17,5,6],[10,2,17,5,15],[10,2,17,14,6],[10,2,17,14,15],[10,11,8,5,6],[10,11,8,5,15],[10,11,8,14,6],[10,11,8,14,15],[10,11,17,5,6],[10,11,17,5,15],[10,11,17,14,6],[10,11,17,14,15]] ∧
          carry (columnSum m N) N = 1 ∧
          (∀ i, i < K → nextColumns (columnSum m N) N i = columnSum k K i) ∧
          carry (columnSum m N) 5 = backCarry (columnSum m N) N 4 ∧
          columnSum m N 5 = 6 + 9 * backCarry (columnSum m N) N 5 ∧
          carry (columnSum m N) 6 = backCarry (columnSum m N) N 5 ∧
          ((columnSum m N 5 = 6 ∧ carry (columnSum m N) 6 = 0 ∧
            backCarry (columnSum m N) N 5 = 0) ∨
           (columnSum m N 5 = 15 ∧ carry (columnSum m N) 6 = 1 ∧
            backCarry (columnSum m N) N 5 = 1))) ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,6] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,15] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,11,17,14,15] ∧
          (columnSum m N 2 = 17 → columnSum m N 3 = 14 →
            wordPrefix (columnSum m N) 5 = [10,11,17,14,6]) ∧
          ∃ (s : Nat → Nat) (P : Nat),
            ((Canonical (orbit 196 (t-9)) s P ∧ 12 ≤ P ∧
            (∀ i, i < N → nextColumns (columnSum s P) P i = columnSum m N i) ∧
            wordPrefix (columnSum s P) 6 ∈
              SevenColumn.prefixPredecessors (wordPrefix (columnSum m N) 6) ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,6] ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,15] ∧
            ((columnSum s P 0 = 5 ∧ carry (columnSum s P) P = 0 ∧ P = N ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 0) ∨
             (columnSum s P 0 = 9 ∧ carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 1 ∧
              columnSum m N 1 = 2 ∧ columnSum m N 2 = 8 ∧
              ((columnSum m N 3 = 5 ∧ columnSum m N 4 = 6) ∨
               (columnSum m N 3 = 14 ∧ columnSum m N 4 = 15))))) ∧
            (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6) ∈ [([10,2,8,14,15,15],[9,12,5,9,6,9]),([10,2,8,14,15,15],[9,12,5,9,6,18]),([10,11,8,5,6,6],[5,5,14,2,3,3]),([10,11,8,5,6,15],[5,5,14,2,3,7]),([10,11,8,5,15,6],[5,5,14,2,7,13]),([10,11,8,5,15,15],[5,5,14,2,7,17])] ∧
            ((columnSum m N 1 = 2 ∧
              carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              columnSum m N 5 = 15 ∧
              (columnSum s P 5 = 9 ∨ columnSum s P 5 = 18)) ∨
             (columnSum m N 1 = 11 ∧
              carry (columnSum s P) P = 0 ∧ P = N))) ∧
            ∃ (v : Nat → Nat) (R : Nat),
              (Canonical (orbit 196 (t-10)) v R ∧ 11 ≤ R ∧ R ≤ P ∧
              (∀ i, i < P → nextColumns (columnSum v R) R i = columnSum s P i) ∧
              columnSum s P 5 ≠ 9 ∧
              (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                wordPrefix (columnSum v R) 6) ∈ [([10,2,8,14,15,15],[9,12,5,9,6,18],[18,12,11,16,9,8]),([10,11,8,5,6,6],[5,5,14,2,3,3],[2,12,16,10,11,1]),([10,11,8,5,6,15],[5,5,14,2,3,7],[2,12,16,10,11,3]),([10,11,8,5,15,6],[5,5,14,2,7,13],[2,12,16,10,13,6]),([10,11,8,5,15,15],[5,5,14,2,7,17],[2,12,16,10,13,8])] ∧
              ((columnSum m N 1 = 2 ∧ columnSum s P 5 = 18 ∧
                carry (columnSum v R) R = 1 ∧ P = R+1 ∧ N = R+2) ∨
               (columnSum m N 1 = 11 ∧
                carry (columnSum v R) R = 0 ∧ P = R ∧ N = R))) ∧
              ∃ (w : Nat → Nat) (Q : Nat),
                (Canonical (orbit 196 (t-11)) w Q ∧ Q = R ∧
                (∀ i, i < R → nextColumns (columnSum w Q) Q i = columnSum v R i) ∧
                carry (columnSum w Q) Q = 0 ∧
                (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                  wordPrefix (columnSum v R) 6, wordPrefix (columnSum w Q) 6) ∈
                  [([10,2,8,14,15,15],[9,12,5,9,6,18],[18,12,11,16,9,8],[9,6,5,18,4,4]),([10,11,8,5,6,6],[5,5,14,2,3,3],[2,12,16,10,11,1],[1,6,8,5,5,10]),([10,11,8,5,6,15],[5,5,14,2,3,7],[2,12,16,10,11,3],[1,6,8,5,5,11]),([10,11,8,5,15,6],[5,5,14,2,7,13],[2,12,16,10,13,6],[1,6,8,5,6,13]),([10,11,8,5,15,15],[5,5,14,2,7,17],[2,12,16,10,13,8],[1,6,8,5,6,14])]) ∧
                (columnSum m N 1 = 11 →
                ∃ (x : Nat → Nat) (T : Nat),
                  Canonical (orbit 196 (t-12)) x T ∧ 12 ≤ T ∧
                  (∀ i, i < Q → nextColumns (columnSum x T) T i = columnSum w Q i) ∧
                  wordPrefix (columnSum x T) 6 ∈
                    SevenColumn.prefixPredecessors (wordPrefix (columnSum w Q) 6) ∧
                  wordPrefix (columnSum x T) 6 ∉
                    [[10,5,3,2,3,7],[10,5,3,2,3,16],[10,5,3,2,12,7],[10,5,3,11,12,7],[10,5,3,11,12,16],[10,5,12,2,3,7],[10,5,12,2,3,16],[10,5,12,2,12,7],[10,5,12,2,12,16],[10,14,3,2,12,16],[10,14,3,11,3,7],[10,14,3,11,3,16],[10,14,3,11,12,16],[10,14,12,2,3,7],[10,14,12,2,3,16],[10,14,12,2,12,7],[10,14,12,2,12,16],[10,14,12,11,3,7],[10,14,12,11,3,16],[10,14,12,11,12,7],[10,14,12,11,12,16],[10,5,3,2,3,8],[10,5,3,2,3,17],[10,5,3,2,12,8],[10,5,3,2,12,17],[10,5,3,11,12,8],[10,5,3,11,12,17],[10,5,12,2,3,8],[10,5,12,2,12,8],[10,5,12,2,12,17],[10,14,3,2,12,17],[10,14,3,11,3,8],[10,14,3,11,3,17],[10,14,3,11,12,17],[10,14,12,2,3,8],[10,14,12,2,3,17],[10,14,12,2,12,8],[10,14,12,2,12,17],[10,14,12,11,3,8],[10,14,12,11,3,17],[10,14,12,11,12,8],[10,14,12,11,12,17],[10,5,3,2,4,9],[10,5,3,2,4,18],[10,5,3,11,4,18],[10,5,12,2,13,18],[10,14,3,2,4,18],[10,14,3,11,4,9],[10,14,3,11,4,18],[10,14,12,2,4,9],[10,14,12,2,4,18],[10,14,12,2,13,18],[10,14,12,11,4,9],[10,14,12,11,4,18],[10,14,12,11,13,18]] ∧
                  wordPrefix (columnSum x T) 5 ∉
                    [[10,14,3,2,3],[10,14,3,2,12],[10,14,3,2,4],[10,14,3,2,13]] ∧
                  (wordPrefix (columnSum w Q) 6, wordPrefix (columnSum x T) 6) ∈
                    [([1,6,8,5,5,10],[10,5,3,2,12,16]),([1,6,8,5,5,10],[10,5,3,11,3,7]),([1,6,8,5,5,10],[10,5,3,11,3,16]),([1,6,8,5,5,10],[10,5,12,11,3,7]),([1,6,8,5,5,10],[10,5,12,11,3,16]),([1,6,8,5,5,10],[10,5,12,11,12,7]),([1,6,8,5,5,10],[10,5,12,11,12,16]),([1,6,8,5,5,10],[10,14,3,11,12,7]),([1,6,8,5,5,11],[10,5,3,11,3,8]),([1,6,8,5,5,11],[10,5,3,11,3,17]),([1,6,8,5,5,11],[10,5,12,2,3,17]),([1,6,8,5,5,11],[10,5,12,11,3,8]),([1,6,8,5,5,11],[10,5,12,11,3,17]),([1,6,8,5,5,11],[10,5,12,11,12,8]),([1,6,8,5,5,11],[10,5,12,11,12,17]),([1,6,8,5,5,11],[10,14,3,11,12,8]),([1,6,8,5,6,13],[10,5,3,2,13,18]),([1,6,8,5,6,13],[10,5,3,11,4,9]),([1,6,8,5,6,13],[10,5,3,11,13,18]),([1,6,8,5,6,13],[10,5,12,2,4,9]),([1,6,8,5,6,13],[10,5,12,2,4,18]),([1,6,8,5,6,13],[10,5,12,11,4,9]),([1,6,8,5,6,13],[10,5,12,11,4,18]),([1,6,8,5,6,13],[10,5,12,11,13,18]),([1,6,8,5,6,13],[10,14,3,11,13,18]),([1,6,8,5,6,14],[10,5,3,11,4,9]),([1,6,8,5,6,14],[10,5,12,2,4,9]),([1,6,8,5,6,14],[10,5,12,11,4,9])] ∧
                  carry (columnSum x T) T = 1 ∧ Q = T+1 ∧
                  [carry (columnSum x T) T, carry (columnSum w Q) Q,
                    carry (columnSum v R) R, carry (columnSum s P) P,
                    carry (columnSum m N) N] = [1,0,0,0,1] ∧
                  N = T+1 ∧ L = T+5 ∧
                  wordPrefix (columnSum w Q) 6 ≠ [1,6,8,5,6,13] ∧
                  (wordPrefix (columnSum w Q) 6, wordPrefix (columnSum x T) 6) ∈
                    [([1,6,8,5,5,10],[10,5,3,2,12,16]),([1,6,8,5,5,10],[10,5,3,11,3,7]),([1,6,8,5,5,10],[10,5,3,11,3,16]),([1,6,8,5,5,10],[10,5,12,11,3,7]),([1,6,8,5,5,10],[10,5,12,11,3,16]),([1,6,8,5,5,10],[10,5,12,11,12,7]),([1,6,8,5,5,10],[10,5,12,11,12,16]),([1,6,8,5,5,10],[10,14,3,11,12,7]),([1,6,8,5,5,11],[10,5,3,11,3,8]),([1,6,8,5,5,11],[10,5,3,11,3,17]),([1,6,8,5,5,11],[10,5,12,2,3,17]),([1,6,8,5,5,11],[10,5,12,11,3,8]),([1,6,8,5,5,11],[10,5,12,11,3,17]),([1,6,8,5,5,11],[10,5,12,11,12,8]),([1,6,8,5,5,11],[10,5,12,11,12,17]),([1,6,8,5,5,11],[10,14,3,11,12,8]),([1,6,8,5,6,14],[10,5,3,11,4,9]),([1,6,8,5,6,14],[10,5,12,2,4,9]),([1,6,8,5,6,14],[10,5,12,11,4,9])] ∧
                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →
                    ((columnSum x T) 6 = 9 ∨ (columnSum x T) 6 = 11 ∨ (columnSum x T) 6 = 12 ∨ (columnSum x T) 6 = 13 ∨ (columnSum x T) 6 = 14) ∧
    ((columnSum w Q) 6 = 1 ∨ (columnSum w Q) 6 = 2 ∨ (columnSum w Q) 6 = 3 ∨ (columnSum w Q) 6 = 4 ∨ (columnSum w Q) 6 = 9) ∧
    (columnSum m N) 6 ≠ 9 ∧
    ((columnSum m N) 6 = 0 →
      (columnSum x T) 6 = 11 ∧ (columnSum w Q) 6 = 1 ∧ (columnSum v R) 6 = 4 ∧ (columnSum s P) 6 = 9 ∧
      (columnSum w Q) 7 = 9 ∧ (columnSum v R) 7 = 9 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 0 ∧
      (columnSum x T) 7 = 7 + 9 * backCarry (columnSum x T) T 7 ∧
      carry (columnSum x T) 8 = backCarry (columnSum x T) T 7 ∧
      carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧ backCarry (columnSum s P) Q 8 = 1) ∧
    ((columnSum x T) 6 = 14 →
      (columnSum m N) 6 = 18 ∧ (columnSum x T) 7 = 9 ∧ (columnSum w Q) 7 = 4 ∧
      backCarry (columnSum x T) T 7 = 0 ∧ backCarry (columnSum x T) T 8 = 0 ∧
      carry (columnSum x T) 8 = 1 ∧ carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      (columnSum v R) 7 = 8 + backCarry (columnSum w Q) Q 8 ∧
      (columnSum s P) 7 = 16 + 2 * backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ∧
      (columnSum m N) 7 = 13 + 4 * backCarry (columnSum w Q) Q 8 + 2 * backCarry (columnSum v R) Q 8 + backCarry (columnSum s P) Q 8 ∧
      backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ≤ 1 ∧ 13 ≤ (columnSum m N) 7 ∧ (columnSum m N) 7 ≤ 18)) ∧
                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →
                    columnSum f U 5 = 15 →
                    (((columnSum k K) 6=14 ∧ (columnSum j J) 6=9 ∧ (columnSum c C) 6=9 ∧ nextColumns (columnSum c C) (N+1) 6=0 ∧
    backCarry (columnSum k K) (N+1) 7=0 ∧
    backCarry (columnSum j J) (N+1) 7=1 ∧
    backCarry (columnSum c C) (N+1) 7=1 ∧
    (((columnSum m N) 6=8 ∧ backCarry (columnSum m N) N 6=0 ∧ carry (columnSum m N) 7=0) ∨
     ((columnSum m N) 6=17 ∧ backCarry (columnSum m N) N 6=1 ∧ carry (columnSum m N) 7=1))) ∧
                    ((((columnSum x T) 6 = 9 ∨ (columnSum x T) 6 = 11 ∨ (columnSum x T) 6 = 12 ∨ (columnSum x T) 6 = 13 ∨ (columnSum x T) 6 = 14) ∧
    ((columnSum w Q) 6 = 1 ∨ (columnSum w Q) 6 = 2 ∨ (columnSum w Q) 6 = 3 ∨ (columnSum w Q) 6 = 4 ∨ (columnSum w Q) 6 = 9) ∧
    (columnSum m N) 6 ≠ 9 ∧
    ((columnSum m N) 6 = 0 →
      (columnSum x T) 6 = 11 ∧ (columnSum w Q) 6 = 1 ∧ (columnSum v R) 6 = 4 ∧ (columnSum s P) 6 = 9 ∧
      (columnSum w Q) 7 = 9 ∧ (columnSum v R) 7 = 9 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 0 ∧
      (columnSum x T) 7 = 7 + 9 * backCarry (columnSum x T) T 7 ∧
      carry (columnSum x T) 8 = backCarry (columnSum x T) T 7 ∧
      carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧ backCarry (columnSum s P) Q 8 = 1) ∧
    ((columnSum x T) 6 = 14 →
      (columnSum m N) 6 = 18 ∧ (columnSum x T) 7 = 9 ∧ (columnSum w Q) 7 = 4 ∧
      backCarry (columnSum x T) T 7 = 0 ∧ backCarry (columnSum x T) T 8 = 0 ∧
      carry (columnSum x T) 8 = 1 ∧ carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      (columnSum v R) 7 = 8 + backCarry (columnSum w Q) Q 8 ∧
      (columnSum s P) 7 = 16 + 2 * backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ∧
      (columnSum m N) 7 = 13 + 4 * backCarry (columnSum w Q) Q 8 + 2 * backCarry (columnSum v R) Q 8 + backCarry (columnSum s P) Q 8 ∧
      backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ≤ 1 ∧ 13 ≤ (columnSum m N) 7 ∧ (columnSum m N) 7 ≤ 18)) ∧
    (((columnSum m N) 6 = 8 ∧ (columnSum x T) 6 = 12 ∧ (columnSum w Q) 6 = 2 ∧ (columnSum v R) 6 = 6 ∧ (columnSum s P) 6 = 13 ∧
      (columnSum w Q) 7 = 9 ∧ (columnSum v R) 7 = 9 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 0 ∧ (columnSum k K) 7 = 8 ∧
      (columnSum x T) 7 = 6 + 9 * backCarry (columnSum x T) T 7 ∧
      carry (columnSum x T) 8 = backCarry (columnSum x T) T 7 ∧
      carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧ backCarry (columnSum s P) Q 8 = 1 ∧
      backCarry (columnSum m N) Q 6 = 0 ∧ carry (columnSum m N) 7 = 0 ∧
      backCarry (columnSum m N) Q 7 = 0 ∧ carry (columnSum m N) 8 = 0) ∨
     ((columnSum m N) 6 = 17 ∧ (columnSum x T) 6 = 9 ∧ (columnSum w Q) 6 = 9 ∧ (columnSum v R) 6 = 9 ∧ (columnSum s P) 6 = 18 ∧
      backCarry (columnSum x T) T 7 = 1 ∧ carry (columnSum x T) 7 = 0 ∧
      carry (columnSum w Q) 7 = 1 ∧ carry (columnSum v R) 7 = 0 ∧ carry (columnSum s P) 7 = 1 ∧
      backCarry (columnSum w Q) Q 7 = 0 ∧ backCarry (columnSum v R) Q 7 = 0 ∧ backCarry (columnSum s P) Q 7 = 0 ∧
      backCarry (columnSum m N) Q 6 = 1 ∧ carry (columnSum m N) 7 = 1 ∧
      carry (columnSum x T) 8 = 1 ∧ carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧
      (((columnSum x T) 7 = 10 ∧ (columnSum w Q) 7 = 0 ∧ (columnSum v R) 7 = 2 ∧ (columnSum s P) 7 = 4 ∧
        backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 0 ∧ carry (columnSum s P) 8 = 0 ∧
        (((columnSum m N) 7 = 9 ∧ backCarry (columnSum s P) Q 8 = 0) ∨
         ((columnSum m N) 7 = 10 ∧ backCarry (columnSum s P) Q 8 = 1))) ∨
       ((columnSum x T) 7 = 11 ∧ (columnSum w Q) 7 = 1 ∧ (columnSum v R) 7 = 4 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 9 ∧
        backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧
        backCarry (columnSum s P) Q 8 = 0 ∧ carry (columnSum s P) 8 = 1)) ∧
      ((columnSum m N) 7 = 9 → (columnSum k K) 7 = 7 + backCarry (columnSum m N) Q 8) ∧
      ((columnSum m N) 7 = 10 → (columnSum k K) 7 = 9 ∧ backCarry (columnSum k K) (Q+1) 8 = 0))))) ∧
                    ((columnSum m N) 6 = 8 →
                    (columnSum m N) 8 ≤ 4 ∧
                    ∃ phaseCount : Nat, 8+2*phaseCount < T ∧
                      ((columnSum w Q) (8+2*phaseCount) = 14 ∧ (columnSum v R) (8+2*phaseCount) = 9 ∧ (columnSum s P) (8+2*phaseCount) = 9 ∧ (columnSum m N) (8+2*phaseCount) = 0 ∧
    (columnSum x T) (8+2*phaseCount) = 8 + 9 * backCarry (columnSum x T) T (8+2*phaseCount) ∧
    carry (columnSum x T) ((8+2*phaseCount)+1) = backCarry (columnSum x T) T (8+2*phaseCount) ∧
    carry (columnSum w Q) ((8+2*phaseCount)+1) = 1 ∧ carry (columnSum v R) ((8+2*phaseCount)+1) = 0 ∧ carry (columnSum s P) ((8+2*phaseCount)+1) = 1 ∧
    backCarry (columnSum w Q) Q ((8+2*phaseCount)+1) = 1 ∧ backCarry (columnSum v R) Q ((8+2*phaseCount)+1) = 1 ∧
    backCarry (columnSum s P) Q ((8+2*phaseCount)+1) = 1) ∧
                      ∀ phaseIndex : Nat, phaseIndex < phaseCount →
                        (((columnSum w Q) (8+2*phaseIndex) = 9 ∧ (columnSum v R) (8+2*phaseIndex) = 9 ∧ (columnSum s P) (8+2*phaseIndex) = 9 ∧ (columnSum m N) (8+2*phaseIndex) = 0 ∧
  (columnSum x T) (8+2*phaseIndex) = 3 + 9 * backCarry (columnSum x T) T (8+2*phaseIndex) ∧
  carry (columnSum x T) ((8+2*phaseIndex)+1) = backCarry (columnSum x T) T (8+2*phaseIndex) ∧
  carry (columnSum w Q) ((8+2*phaseIndex)+1) = 0 ∧ carry (columnSum v R) ((8+2*phaseIndex)+1) = 0 ∧ carry (columnSum s P) ((8+2*phaseIndex)+1) = 1 ∧
  backCarry (columnSum w Q) Q ((8+2*phaseIndex)+1) = 1 ∧ backCarry (columnSum v R) Q ((8+2*phaseIndex)+1) = 1 ∧
  backCarry (columnSum s P) Q ((8+2*phaseIndex)+1) = 1) ∧
                    ((columnSum w Q) (8+2*phaseIndex+1) = 9 ∧ (columnSum v R) (8+2*phaseIndex+1) = 9 ∧ (columnSum s P) (8+2*phaseIndex+1) = 9 ∧ (columnSum m N) (8+2*phaseIndex+1) = 0 ∧
  (columnSum x T) (8+2*phaseIndex+1) = 6 + 9 * backCarry (columnSum x T) T (8+2*phaseIndex+1) ∧
  carry (columnSum x T) ((8+2*phaseIndex+1)+1) = backCarry (columnSum x T) T (8+2*phaseIndex+1) ∧
  carry (columnSum w Q) ((8+2*phaseIndex+1)+1) = 0 ∧ carry (columnSum v R) ((8+2*phaseIndex+1)+1) = 0 ∧ carry (columnSum s P) ((8+2*phaseIndex+1)+1) = 1 ∧
  backCarry (columnSum w Q) Q ((8+2*phaseIndex+1)+1) = 1 ∧ backCarry (columnSum v R) Q ((8+2*phaseIndex+1)+1) = 1 ∧
  backCarry (columnSum s P) Q ((8+2*phaseIndex+1)+1) = 1)))) ∧
                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →
                    (columnSum f U 5 = 6 →
                      columnSum m N 6 = 3 ∨ columnSum m N 6 = 12) ∧
                    (((columnSum e W) 6=11 ∨ (columnSum e W) 6=12) ∧
    ((columnSum d L) 6=1 ∨ (columnSum d L) 6=2) ∧
    (columnSum e W) 6=(columnSum d L) 6+10 ∧
    carry (columnSum e W) 6=0 ∧ carry (columnSum e W) 7=1 ∧
    backCarry (columnSum e W) (U+2) 5=1 ∧ backCarry (columnSum e W) (U+2) 6=1 ∧
    (((columnSum f U) 5=15 ∧ (columnSum b B) 6=0 ∧ (columnSum f U) 6=backCarry (columnSum b B) U 7 ∧
       (columnSum f U) 6≤1 ∧ (columnSum a V) 6=(columnSum f U) 6+6 ∧ (columnSum e W) 6=(columnSum f U) 6+11) ∨
     ((columnSum f U) 5=6 ∧ (columnSum b B) 6=9 ∧ backCarry (columnSum b B) U 6=1 ∧
       (columnSum f U) 6=9 ∧ (columnSum a V) 6=15+backCarry (columnSum f U) U 6 ∧
       (columnSum e W) 6=11+backCarry (columnSum f U) U 6)))) ∧
                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →
                    columnSum f U 5 = 6 →
                    (∃ matchedStop, 7≤matchedStop ∧ matchedStop≤N-5 ∧ (columnSum k K) matchedStop≠9 ∧
      (∀ matchedColumn, 7≤matchedColumn → matchedColumn<matchedStop → (columnSum k K) matchedColumn=9) ∧
      (∀ matchedCount, 7+matchedCount≤matchedStop →
        (P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase.phaseBase matchedCount=3 ∨ P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase.phaseBase matchedCount=6) ∧
        (columnSum m N) (6+matchedCount)=P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase.phaseBase matchedCount+9*carry (columnSum m N) (7+matchedCount) ∧
        backCarry (columnSum m N) N (6+matchedCount)=carry (columnSum m N) (7+matchedCount)) ∧
      (∀ matchedHalf, N=2*matchedHalf → matchedStop≤matchedHalf)))))) ∧
    ((r = 6 → columnSum d L 5 = 14 →
      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →
      columnSum a V 5 = 14 ∧ columnSum e W 5 = 9 ∧
      ∃ (j k : Nat → Nat) (J K : Nat),
        (Canonical (orbit 196 (t-6)) j J ∧
        Canonical (orbit 196 (t-7)) k K ∧
        J = C ∧ K = J ∧
        wordPrefix (columnSum j J) 5 = [2,7,1,8,4] ∧
        wordPrefix (columnSum k K) 5 = [1,3,10,13,11] ∧
        carry (columnSum j J) J = 0 ∧ carry (columnSum k K) K = 0 ∧
        columnSum k K 5 = 12 ∧
        carry (columnSum k K) 6 = 1 ∧ carry (columnSum j J) 6 = 0 ∧
        carry (columnSum c C) 6 = 1 ∧ carry (columnSum b B) 6 = 0 ∧
        backCarry (columnSum j J) J 6 = 1 ∧
        ((columnSum f U 5 = 6 ∧ columnSum j J 5 = 5 ∧
          columnSum c C 5 = 11 ∧ columnSum b B 5 = 2 ∧
          backCarry (columnSum k K) K 6 = 0 ∧
          backCarry (columnSum c C) C 6 = 0 ∧
          backCarry (columnSum b B) B 6 = 1) ∨
         (columnSum f U 5 = 15 ∧ columnSum j J 5 = 6 ∧
          columnSum c C 5 = 13 ∧ columnSum b B 5 = 7 ∧
          backCarry (columnSum k K) K 6 = 1 ∧
          backCarry (columnSum c C) C 6 = 1 ∧
          backCarry (columnSum b B) B 6 = 0))) ∧
        ∃ (m : Nat → Nat) (N : Nat),
          (Canonical (orbit 196 (t-8)) m N ∧
          K = N+1 ∧ L = N+4 ∧ 13 ≤ N ∧ 17 ≤ L ∧
          wordPrefix (columnSum m N) 5 ∈ [[10,2,8,5,6],[10,2,8,5,15],[10,2,8,14,6],[10,2,8,14,15],[10,2,17,5,6],[10,2,17,5,15],[10,2,17,14,6],[10,2,17,14,15],[10,11,8,5,6],[10,11,8,5,15],[10,11,8,14,6],[10,11,8,14,15],[10,11,17,5,6],[10,11,17,5,15],[10,11,17,14,6],[10,11,17,14,15]] ∧
          carry (columnSum m N) N = 1 ∧
          (∀ i, i < K → nextColumns (columnSum m N) N i = columnSum k K i) ∧
          carry (columnSum m N) 5 = backCarry (columnSum m N) N 4 ∧
          columnSum m N 5 = 6 + 9 * backCarry (columnSum m N) N 5 ∧
          carry (columnSum m N) 6 = backCarry (columnSum m N) N 5 ∧
          ((columnSum m N 5 = 6 ∧ carry (columnSum m N) 6 = 0 ∧
            backCarry (columnSum m N) N 5 = 0) ∨
           (columnSum m N 5 = 15 ∧ carry (columnSum m N) 6 = 1 ∧
            backCarry (columnSum m N) N 5 = 1))) ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,6] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,15] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,11,17,14,15] ∧
          (columnSum m N 2 = 17 → columnSum m N 3 = 14 →
            wordPrefix (columnSum m N) 5 = [10,11,17,14,6]) ∧
          ∃ (s : Nat → Nat) (P : Nat),
            ((Canonical (orbit 196 (t-9)) s P ∧ 12 ≤ P ∧
            (∀ i, i < N → nextColumns (columnSum s P) P i = columnSum m N i) ∧
            wordPrefix (columnSum s P) 6 ∈
              SevenColumn.prefixPredecessors (wordPrefix (columnSum m N) 6) ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,6] ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,15] ∧
            ((columnSum s P 0 = 5 ∧ carry (columnSum s P) P = 0 ∧ P = N ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 0) ∨
             (columnSum s P 0 = 9 ∧ carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 1 ∧
              columnSum m N 1 = 2 ∧ columnSum m N 2 = 8 ∧
              ((columnSum m N 3 = 5 ∧ columnSum m N 4 = 6) ∨
               (columnSum m N 3 = 14 ∧ columnSum m N 4 = 15))))) ∧
            (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6) ∈ [([10,2,8,14,15,15],[9,12,5,9,6,9]),([10,2,8,14,15,15],[9,12,5,9,6,18]),([10,11,8,5,6,6],[5,5,14,2,3,3]),([10,11,8,5,6,15],[5,5,14,2,3,7]),([10,11,8,5,15,6],[5,5,14,2,7,13]),([10,11,8,5,15,15],[5,5,14,2,7,17])] ∧
            ((columnSum m N 1 = 2 ∧
              carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              columnSum m N 5 = 15 ∧
              (columnSum s P 5 = 9 ∨ columnSum s P 5 = 18)) ∨
             (columnSum m N 1 = 11 ∧
              carry (columnSum s P) P = 0 ∧ P = N))) ∧
            ∃ (v : Nat → Nat) (R : Nat),
              (Canonical (orbit 196 (t-10)) v R ∧ 11 ≤ R ∧ R ≤ P ∧
              (∀ i, i < P → nextColumns (columnSum v R) R i = columnSum s P i) ∧
              columnSum s P 5 ≠ 9 ∧
              (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                wordPrefix (columnSum v R) 6) ∈ [([10,2,8,14,15,15],[9,12,5,9,6,18],[18,12,11,16,9,8]),([10,11,8,5,6,6],[5,5,14,2,3,3],[2,12,16,10,11,1]),([10,11,8,5,6,15],[5,5,14,2,3,7],[2,12,16,10,11,3]),([10,11,8,5,15,6],[5,5,14,2,7,13],[2,12,16,10,13,6]),([10,11,8,5,15,15],[5,5,14,2,7,17],[2,12,16,10,13,8])] ∧
              ((columnSum m N 1 = 2 ∧ columnSum s P 5 = 18 ∧
                carry (columnSum v R) R = 1 ∧ P = R+1 ∧ N = R+2) ∨
               (columnSum m N 1 = 11 ∧
                carry (columnSum v R) R = 0 ∧ P = R ∧ N = R))) ∧
              ∃ (w : Nat → Nat) (Q : Nat),
                (Canonical (orbit 196 (t-11)) w Q ∧ Q = R ∧
                (∀ i, i < R → nextColumns (columnSum w Q) Q i = columnSum v R i) ∧
                carry (columnSum w Q) Q = 0 ∧
                (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                  wordPrefix (columnSum v R) 6, wordPrefix (columnSum w Q) 6) ∈
                  [([10,2,8,14,15,15],[9,12,5,9,6,18],[18,12,11,16,9,8],[9,6,5,18,4,4]),([10,11,8,5,6,6],[5,5,14,2,3,3],[2,12,16,10,11,1],[1,6,8,5,5,10]),([10,11,8,5,6,15],[5,5,14,2,3,7],[2,12,16,10,11,3],[1,6,8,5,5,11]),([10,11,8,5,15,6],[5,5,14,2,7,13],[2,12,16,10,13,6],[1,6,8,5,6,13]),([10,11,8,5,15,15],[5,5,14,2,7,17],[2,12,16,10,13,8],[1,6,8,5,6,14])]) ∧
                (columnSum m N 1 = 11 →
                ∃ (x : Nat → Nat) (T : Nat),
                  Canonical (orbit 196 (t-12)) x T ∧ 12 ≤ T ∧
                  (∀ i, i < Q → nextColumns (columnSum x T) T i = columnSum w Q i) ∧
                  wordPrefix (columnSum x T) 6 ∈
                    SevenColumn.prefixPredecessors (wordPrefix (columnSum w Q) 6) ∧
                  wordPrefix (columnSum x T) 6 ∉
                    [[10,5,3,2,3,7],[10,5,3,2,3,16],[10,5,3,2,12,7],[10,5,3,11,12,7],[10,5,3,11,12,16],[10,5,12,2,3,7],[10,5,12,2,3,16],[10,5,12,2,12,7],[10,5,12,2,12,16],[10,14,3,2,12,16],[10,14,3,11,3,7],[10,14,3,11,3,16],[10,14,3,11,12,16],[10,14,12,2,3,7],[10,14,12,2,3,16],[10,14,12,2,12,7],[10,14,12,2,12,16],[10,14,12,11,3,7],[10,14,12,11,3,16],[10,14,12,11,12,7],[10,14,12,11,12,16],[10,5,3,2,3,8],[10,5,3,2,3,17],[10,5,3,2,12,8],[10,5,3,2,12,17],[10,5,3,11,12,8],[10,5,3,11,12,17],[10,5,12,2,3,8],[10,5,12,2,12,8],[10,5,12,2,12,17],[10,14,3,2,12,17],[10,14,3,11,3,8],[10,14,3,11,3,17],[10,14,3,11,12,17],[10,14,12,2,3,8],[10,14,12,2,3,17],[10,14,12,2,12,8],[10,14,12,2,12,17],[10,14,12,11,3,8],[10,14,12,11,3,17],[10,14,12,11,12,8],[10,14,12,11,12,17],[10,5,3,2,4,9],[10,5,3,2,4,18],[10,5,3,11,4,18],[10,5,12,2,13,18],[10,14,3,2,4,18],[10,14,3,11,4,9],[10,14,3,11,4,18],[10,14,12,2,4,9],[10,14,12,2,4,18],[10,14,12,2,13,18],[10,14,12,11,4,9],[10,14,12,11,4,18],[10,14,12,11,13,18]] ∧
                  wordPrefix (columnSum x T) 5 ∉
                    [[10,14,3,2,3],[10,14,3,2,12],[10,14,3,2,4],[10,14,3,2,13]] ∧
                  (wordPrefix (columnSum w Q) 6, wordPrefix (columnSum x T) 6) ∈
                    [([1,6,8,5,5,10],[10,5,3,2,12,16]),([1,6,8,5,5,10],[10,5,3,11,3,7]),([1,6,8,5,5,10],[10,5,3,11,3,16]),([1,6,8,5,5,10],[10,5,12,11,3,7]),([1,6,8,5,5,10],[10,5,12,11,3,16]),([1,6,8,5,5,10],[10,5,12,11,12,7]),([1,6,8,5,5,10],[10,5,12,11,12,16]),([1,6,8,5,5,10],[10,14,3,11,12,7]),([1,6,8,5,5,11],[10,5,3,11,3,8]),([1,6,8,5,5,11],[10,5,3,11,3,17]),([1,6,8,5,5,11],[10,5,12,2,3,17]),([1,6,8,5,5,11],[10,5,12,11,3,8]),([1,6,8,5,5,11],[10,5,12,11,3,17]),([1,6,8,5,5,11],[10,5,12,11,12,8]),([1,6,8,5,5,11],[10,5,12,11,12,17]),([1,6,8,5,5,11],[10,14,3,11,12,8]),([1,6,8,5,6,13],[10,5,3,2,13,18]),([1,6,8,5,6,13],[10,5,3,11,4,9]),([1,6,8,5,6,13],[10,5,3,11,13,18]),([1,6,8,5,6,13],[10,5,12,2,4,9]),([1,6,8,5,6,13],[10,5,12,2,4,18]),([1,6,8,5,6,13],[10,5,12,11,4,9]),([1,6,8,5,6,13],[10,5,12,11,4,18]),([1,6,8,5,6,13],[10,5,12,11,13,18]),([1,6,8,5,6,13],[10,14,3,11,13,18]),([1,6,8,5,6,14],[10,5,3,11,4,9]),([1,6,8,5,6,14],[10,5,12,2,4,9]),([1,6,8,5,6,14],[10,5,12,11,4,9])] ∧
                  carry (columnSum x T) T = 1 ∧ Q = T+1 ∧
                  [carry (columnSum x T) T, carry (columnSum w Q) Q,
                    carry (columnSum v R) R, carry (columnSum s P) P,
                    carry (columnSum m N) N] = [1,0,0,0,1] ∧
                  N = T+1 ∧ L = T+5 ∧
                  wordPrefix (columnSum w Q) 6 ≠ [1,6,8,5,6,13] ∧
                  (wordPrefix (columnSum w Q) 6, wordPrefix (columnSum x T) 6) ∈
                    [([1,6,8,5,5,10],[10,5,3,2,12,16]),([1,6,8,5,5,10],[10,5,3,11,3,7]),([1,6,8,5,5,10],[10,5,3,11,3,16]),([1,6,8,5,5,10],[10,5,12,11,3,7]),([1,6,8,5,5,10],[10,5,12,11,3,16]),([1,6,8,5,5,10],[10,5,12,11,12,7]),([1,6,8,5,5,10],[10,5,12,11,12,16]),([1,6,8,5,5,10],[10,14,3,11,12,7]),([1,6,8,5,5,11],[10,5,3,11,3,8]),([1,6,8,5,5,11],[10,5,3,11,3,17]),([1,6,8,5,5,11],[10,5,12,2,3,17]),([1,6,8,5,5,11],[10,5,12,11,3,8]),([1,6,8,5,5,11],[10,5,12,11,3,17]),([1,6,8,5,5,11],[10,5,12,11,12,8]),([1,6,8,5,5,11],[10,5,12,11,12,17]),([1,6,8,5,5,11],[10,14,3,11,12,8]),([1,6,8,5,6,14],[10,5,3,11,4,9]),([1,6,8,5,6,14],[10,5,12,2,4,9]),([1,6,8,5,6,14],[10,5,12,11,4,9])] ∧
                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →
                    ((columnSum x T) 6 = 9 ∨ (columnSum x T) 6 = 11 ∨ (columnSum x T) 6 = 12 ∨ (columnSum x T) 6 = 13 ∨ (columnSum x T) 6 = 14) ∧
    ((columnSum w Q) 6 = 1 ∨ (columnSum w Q) 6 = 2 ∨ (columnSum w Q) 6 = 3 ∨ (columnSum w Q) 6 = 4 ∨ (columnSum w Q) 6 = 9) ∧
    (columnSum m N) 6 ≠ 9 ∧
    ((columnSum m N) 6 = 0 →
      (columnSum x T) 6 = 11 ∧ (columnSum w Q) 6 = 1 ∧ (columnSum v R) 6 = 4 ∧ (columnSum s P) 6 = 9 ∧
      (columnSum w Q) 7 = 9 ∧ (columnSum v R) 7 = 9 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 0 ∧
      (columnSum x T) 7 = 7 + 9 * backCarry (columnSum x T) T 7 ∧
      carry (columnSum x T) 8 = backCarry (columnSum x T) T 7 ∧
      carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧ backCarry (columnSum s P) Q 8 = 1) ∧
    ((columnSum x T) 6 = 14 →
      (columnSum m N) 6 = 18 ∧ (columnSum x T) 7 = 9 ∧ (columnSum w Q) 7 = 4 ∧
      backCarry (columnSum x T) T 7 = 0 ∧ backCarry (columnSum x T) T 8 = 0 ∧
      carry (columnSum x T) 8 = 1 ∧ carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      (columnSum v R) 7 = 8 + backCarry (columnSum w Q) Q 8 ∧
      (columnSum s P) 7 = 16 + 2 * backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ∧
      (columnSum m N) 7 = 13 + 4 * backCarry (columnSum w Q) Q 8 + 2 * backCarry (columnSum v R) Q 8 + backCarry (columnSum s P) Q 8 ∧
      backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ≤ 1 ∧ 13 ≤ (columnSum m N) 7 ∧ (columnSum m N) 7 ≤ 18)) ∧
                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →
                    columnSum f U 5 = 15 →
                    (((columnSum k K) 6=14 ∧ (columnSum j J) 6=9 ∧ (columnSum c C) 6=9 ∧ nextColumns (columnSum c C) (N+1) 6=0 ∧
    backCarry (columnSum k K) (N+1) 7=0 ∧
    backCarry (columnSum j J) (N+1) 7=1 ∧
    backCarry (columnSum c C) (N+1) 7=1 ∧
    (((columnSum m N) 6=8 ∧ backCarry (columnSum m N) N 6=0 ∧ carry (columnSum m N) 7=0) ∨
     ((columnSum m N) 6=17 ∧ backCarry (columnSum m N) N 6=1 ∧ carry (columnSum m N) 7=1))) ∧
                    ((((columnSum x T) 6 = 9 ∨ (columnSum x T) 6 = 11 ∨ (columnSum x T) 6 = 12 ∨ (columnSum x T) 6 = 13 ∨ (columnSum x T) 6 = 14) ∧
    ((columnSum w Q) 6 = 1 ∨ (columnSum w Q) 6 = 2 ∨ (columnSum w Q) 6 = 3 ∨ (columnSum w Q) 6 = 4 ∨ (columnSum w Q) 6 = 9) ∧
    (columnSum m N) 6 ≠ 9 ∧
    ((columnSum m N) 6 = 0 →
      (columnSum x T) 6 = 11 ∧ (columnSum w Q) 6 = 1 ∧ (columnSum v R) 6 = 4 ∧ (columnSum s P) 6 = 9 ∧
      (columnSum w Q) 7 = 9 ∧ (columnSum v R) 7 = 9 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 0 ∧
      (columnSum x T) 7 = 7 + 9 * backCarry (columnSum x T) T 7 ∧
      carry (columnSum x T) 8 = backCarry (columnSum x T) T 7 ∧
      carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧ backCarry (columnSum s P) Q 8 = 1) ∧
    ((columnSum x T) 6 = 14 →
      (columnSum m N) 6 = 18 ∧ (columnSum x T) 7 = 9 ∧ (columnSum w Q) 7 = 4 ∧
      backCarry (columnSum x T) T 7 = 0 ∧ backCarry (columnSum x T) T 8 = 0 ∧
      carry (columnSum x T) 8 = 1 ∧ carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      (columnSum v R) 7 = 8 + backCarry (columnSum w Q) Q 8 ∧
      (columnSum s P) 7 = 16 + 2 * backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ∧
      (columnSum m N) 7 = 13 + 4 * backCarry (columnSum w Q) Q 8 + 2 * backCarry (columnSum v R) Q 8 + backCarry (columnSum s P) Q 8 ∧
      backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ≤ 1 ∧ 13 ≤ (columnSum m N) 7 ∧ (columnSum m N) 7 ≤ 18)) ∧
    (((columnSum m N) 6 = 8 ∧ (columnSum x T) 6 = 12 ∧ (columnSum w Q) 6 = 2 ∧ (columnSum v R) 6 = 6 ∧ (columnSum s P) 6 = 13 ∧
      (columnSum w Q) 7 = 9 ∧ (columnSum v R) 7 = 9 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 0 ∧ (columnSum k K) 7 = 8 ∧
      (columnSum x T) 7 = 6 + 9 * backCarry (columnSum x T) T 7 ∧
      carry (columnSum x T) 8 = backCarry (columnSum x T) T 7 ∧
      carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧ backCarry (columnSum s P) Q 8 = 1 ∧
      backCarry (columnSum m N) Q 6 = 0 ∧ carry (columnSum m N) 7 = 0 ∧
      backCarry (columnSum m N) Q 7 = 0 ∧ carry (columnSum m N) 8 = 0) ∨
     ((columnSum m N) 6 = 17 ∧ (columnSum x T) 6 = 9 ∧ (columnSum w Q) 6 = 9 ∧ (columnSum v R) 6 = 9 ∧ (columnSum s P) 6 = 18 ∧
      backCarry (columnSum x T) T 7 = 1 ∧ carry (columnSum x T) 7 = 0 ∧
      carry (columnSum w Q) 7 = 1 ∧ carry (columnSum v R) 7 = 0 ∧ carry (columnSum s P) 7 = 1 ∧
      backCarry (columnSum w Q) Q 7 = 0 ∧ backCarry (columnSum v R) Q 7 = 0 ∧ backCarry (columnSum s P) Q 7 = 0 ∧
      backCarry (columnSum m N) Q 6 = 1 ∧ carry (columnSum m N) 7 = 1 ∧
      carry (columnSum x T) 8 = 1 ∧ carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧
      (((columnSum x T) 7 = 10 ∧ (columnSum w Q) 7 = 0 ∧ (columnSum v R) 7 = 2 ∧ (columnSum s P) 7 = 4 ∧
        backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 0 ∧ carry (columnSum s P) 8 = 0 ∧
        (((columnSum m N) 7 = 9 ∧ backCarry (columnSum s P) Q 8 = 0) ∨
         ((columnSum m N) 7 = 10 ∧ backCarry (columnSum s P) Q 8 = 1))) ∨
       ((columnSum x T) 7 = 11 ∧ (columnSum w Q) 7 = 1 ∧ (columnSum v R) 7 = 4 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 9 ∧
        backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧
        backCarry (columnSum s P) Q 8 = 0 ∧ carry (columnSum s P) 8 = 1)) ∧
      ((columnSum m N) 7 = 9 → (columnSum k K) 7 = 7 + backCarry (columnSum m N) Q 8) ∧
      ((columnSum m N) 7 = 10 → (columnSum k K) 7 = 9 ∧ backCarry (columnSum k K) (Q+1) 8 = 0))))) ∧
                    ((columnSum m N) 6 = 8 →
                    (columnSum m N) 8 ≤ 4 ∧
                    ∃ phaseCount : Nat, 8+2*phaseCount < T ∧
                      ((columnSum w Q) (8+2*phaseCount) = 14 ∧ (columnSum v R) (8+2*phaseCount) = 9 ∧ (columnSum s P) (8+2*phaseCount) = 9 ∧ (columnSum m N) (8+2*phaseCount) = 0 ∧
    (columnSum x T) (8+2*phaseCount) = 8 + 9 * backCarry (columnSum x T) T (8+2*phaseCount) ∧
    carry (columnSum x T) ((8+2*phaseCount)+1) = backCarry (columnSum x T) T (8+2*phaseCount) ∧
    carry (columnSum w Q) ((8+2*phaseCount)+1) = 1 ∧ carry (columnSum v R) ((8+2*phaseCount)+1) = 0 ∧ carry (columnSum s P) ((8+2*phaseCount)+1) = 1 ∧
    backCarry (columnSum w Q) Q ((8+2*phaseCount)+1) = 1 ∧ backCarry (columnSum v R) Q ((8+2*phaseCount)+1) = 1 ∧
    backCarry (columnSum s P) Q ((8+2*phaseCount)+1) = 1) ∧
                      ∀ phaseIndex : Nat, phaseIndex < phaseCount →
                        (((columnSum w Q) (8+2*phaseIndex) = 9 ∧ (columnSum v R) (8+2*phaseIndex) = 9 ∧ (columnSum s P) (8+2*phaseIndex) = 9 ∧ (columnSum m N) (8+2*phaseIndex) = 0 ∧
  (columnSum x T) (8+2*phaseIndex) = 3 + 9 * backCarry (columnSum x T) T (8+2*phaseIndex) ∧
  carry (columnSum x T) ((8+2*phaseIndex)+1) = backCarry (columnSum x T) T (8+2*phaseIndex) ∧
  carry (columnSum w Q) ((8+2*phaseIndex)+1) = 0 ∧ carry (columnSum v R) ((8+2*phaseIndex)+1) = 0 ∧ carry (columnSum s P) ((8+2*phaseIndex)+1) = 1 ∧
  backCarry (columnSum w Q) Q ((8+2*phaseIndex)+1) = 1 ∧ backCarry (columnSum v R) Q ((8+2*phaseIndex)+1) = 1 ∧
  backCarry (columnSum s P) Q ((8+2*phaseIndex)+1) = 1) ∧
                    ((columnSum w Q) (8+2*phaseIndex+1) = 9 ∧ (columnSum v R) (8+2*phaseIndex+1) = 9 ∧ (columnSum s P) (8+2*phaseIndex+1) = 9 ∧ (columnSum m N) (8+2*phaseIndex+1) = 0 ∧
  (columnSum x T) (8+2*phaseIndex+1) = 6 + 9 * backCarry (columnSum x T) T (8+2*phaseIndex+1) ∧
  carry (columnSum x T) ((8+2*phaseIndex+1)+1) = backCarry (columnSum x T) T (8+2*phaseIndex+1) ∧
  carry (columnSum w Q) ((8+2*phaseIndex+1)+1) = 0 ∧ carry (columnSum v R) ((8+2*phaseIndex+1)+1) = 0 ∧ carry (columnSum s P) ((8+2*phaseIndex+1)+1) = 1 ∧
  backCarry (columnSum w Q) Q ((8+2*phaseIndex+1)+1) = 1 ∧ backCarry (columnSum v R) Q ((8+2*phaseIndex+1)+1) = 1 ∧
  backCarry (columnSum s P) Q ((8+2*phaseIndex+1)+1) = 1)))) ∧
                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →
                    (columnSum f U 5 = 6 →
                      columnSum m N 6 = 3 ∨ columnSum m N 6 = 12) ∧
                    (((columnSum e W) 6=11 ∨ (columnSum e W) 6=12) ∧
    ((columnSum d L) 6=1 ∨ (columnSum d L) 6=2) ∧
    (columnSum e W) 6=(columnSum d L) 6+10 ∧
    carry (columnSum e W) 6=0 ∧ carry (columnSum e W) 7=1 ∧
    backCarry (columnSum e W) (U+2) 5=1 ∧ backCarry (columnSum e W) (U+2) 6=1 ∧
    (((columnSum f U) 5=15 ∧ (columnSum b B) 6=0 ∧ (columnSum f U) 6=backCarry (columnSum b B) U 7 ∧
       (columnSum f U) 6≤1 ∧ (columnSum a V) 6=(columnSum f U) 6+6 ∧ (columnSum e W) 6=(columnSum f U) 6+11) ∨
     ((columnSum f U) 5=6 ∧ (columnSum b B) 6=9 ∧ backCarry (columnSum b B) U 6=1 ∧
       (columnSum f U) 6=9 ∧ (columnSum a V) 6=15+backCarry (columnSum f U) U 6 ∧
       (columnSum e W) 6=11+backCarry (columnSum f U) U 6)))) ∧
                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →
                    columnSum f U 5 = 6 →
                    (((columnSum k K) 6=9 ∧ (columnSum j J) 6=9 ∧ (columnSum c C) 6=9 ∧ (columnSum b B) 6=9 ∧ (columnSum f U) 6=9 ∧
      carry (columnSum k K) 7=1 ∧ carry (columnSum j J) 7=0 ∧ carry (columnSum c C) 7=1 ∧ carry (columnSum b B) 7=0 ∧
      backCarry (columnSum k K) (N+1) 7=0 ∧ backCarry (columnSum j J) (N+1) 7=1 ∧
      backCarry (columnSum c C) (N+1) 7=0 ∧ backCarry (columnSum b B) (N+1) 7=1) ∧
    carry (columnSum m N) 8=backCarry (columnSum m N) N 7 ∧
    (((columnSum m N) 7=1+9*carry (columnSum m N) 8 ∧ (columnSum k K) 7=4) ∨
     ((columnSum m N) 7=2+9*carry (columnSum m N) 8 ∧ (columnSum k K) 7=5) ∨
     ((columnSum m N) 7=3+9*carry (columnSum m N) 8 ∧ (columnSum k K) 7=6) ∨
     ((columnSum m N) 7=6+9*carry (columnSum m N) 8 ∧ (columnSum k K) 7=9)) ∧
    (columnSum m N) 7 ≠ 0 ∧ (columnSum m N) 7 ≠ 9 ∧
    ((columnSum k K) 7=9 →
      (columnSum m N) 7=6+9*carry (columnSum m N) 8 ∧ (columnSum j J) 7=9 ∧ (columnSum c C) 7=9 ∧ (columnSum b B) 7=9 ∧ (columnSum f U) 7=9 ∧
      carry (columnSum k K) 8=1 ∧ carry (columnSum j J) 8=0 ∧ carry (columnSum c C) 8=1 ∧ carry (columnSum b B) 8=0 ∧
      backCarry (columnSum k K) (N+1) 8=0 ∧ backCarry (columnSum j J) (N+1) 8=1 ∧
      backCarry (columnSum c C) (N+1) 8=0 ∧ backCarry (columnSum b B) (N+1) 8=1) ∧
                    (∃ matchedStop, 7≤matchedStop ∧ matchedStop≤N-5 ∧ (columnSum k K) matchedStop≠9 ∧
      (∀ matchedColumn, 7≤matchedColumn → matchedColumn<matchedStop → (columnSum k K) matchedColumn=9) ∧
      (∀ matchedCount, 7+matchedCount≤matchedStop →
        (P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase.phaseBase matchedCount=3 ∨ P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase.phaseBase matchedCount=6) ∧
        (columnSum m N) (6+matchedCount)=P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase.phaseBase matchedCount+9*carry (columnSum m N) (7+matchedCount) ∧
        backCarry (columnSum m N) N (6+matchedCount)=carry (columnSum m N) (7+matchedCount)) ∧
      (∀ matchedHalf, N=2*matchedHalf → matchedStop≤matchedHalf)) ∧
                    (∃ matchedStop, ((7≤matchedStop ∧ matchedStop≤N-5 ∧ (columnSum k K) matchedStop≠9 ∧
      (∀ matchedColumn, 7≤matchedColumn → matchedColumn<matchedStop → (columnSum k K) matchedColumn=9) ∧
      (∀ matchedCount, 7+matchedCount≤matchedStop →
        (P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase.phaseBase matchedCount=3 ∨ P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase.phaseBase matchedCount=6) ∧
        (columnSum m N) (6+matchedCount)=P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase.phaseBase matchedCount+9*carry (columnSum m N) (7+matchedCount) ∧
        backCarry (columnSum m N) N (6+matchedCount)=carry (columnSum m N) (7+matchedCount)) ∧
      (∀ matchedHalf, N=2*matchedHalf → matchedStop≤matchedHalf)) ∧
      matchedStop<N-5 ∧
      (∀ matchedColumn, 7≤matchedColumn → matchedColumn≤matchedStop →
        carry (columnSum k K) matchedColumn=1 ∧ carry (columnSum j J) matchedColumn=0 ∧ carry (columnSum c C) matchedColumn=1 ∧ carry (columnSum b B) matchedColumn=0 ∧
  backCarry (columnSum k K) (N+1) matchedColumn=0 ∧ backCarry (columnSum j J) (N+1) matchedColumn=1 ∧
  backCarry (columnSum c C) (N+1) matchedColumn=0 ∧ backCarry (columnSum b B) (N+1) matchedColumn=1) ∧
      (∀ matchedColumn, 7≤matchedColumn → matchedColumn<matchedStop →
        (columnSum k K) matchedColumn=9 ∧ (columnSum j J) matchedColumn=9 ∧ (columnSum c C) matchedColumn=9 ∧ (columnSum b B) matchedColumn=9 ∧ (columnSum f U) matchedColumn=9) ∧
      ((columnSum k K) matchedStop=4 ∨ (columnSum k K) matchedStop=5 ∨ (columnSum k K) matchedStop=6) ∧
      ((((columnSum k K) matchedStop)=4 ∧ ((columnSum j J) matchedStop)=9 ∧ ((columnSum c C) matchedStop)=9 ∧ ((columnSum b B) matchedStop)=9 ∧ ((columnSum f U) matchedStop)=9 ∧
    (carry (columnSum k K) (matchedStop+1))=0 ∧ (carry (columnSum j J) (matchedStop+1))=0 ∧ (carry (columnSum c C) (matchedStop+1))=1 ∧ (carry (columnSum b B) (matchedStop+1))=0 ∧
    (backCarry (columnSum k K) (N+1) (matchedStop+1))=0 ∧ (backCarry (columnSum j J) (N+1) (matchedStop+1))=1 ∧ (backCarry (columnSum c C) (N+1) (matchedStop+1))=0 ∧ (backCarry (columnSum b B) (N+1) (matchedStop+1))=1) ∨
        (((columnSum k K) matchedStop)=5 ∧ ((columnSum j J) matchedStop)=12 ∧ ((columnSum c C) matchedStop)=4 ∧ ((columnSum b B) matchedStop)=9 ∧ ((columnSum f U) matchedStop)=9 ∧
    (carry (columnSum k K) (matchedStop+1))=0 ∧ (carry (columnSum j J) (matchedStop+1))=1 ∧ (carry (columnSum c C) (matchedStop+1))=0 ∧ (carry (columnSum b B) (matchedStop+1))=0 ∧
    (backCarry (columnSum k K) (N+1) (matchedStop+1))=1 ∧ (backCarry (columnSum j J) (N+1) (matchedStop+1))=0 ∧ (backCarry (columnSum c C) (N+1) (matchedStop+1))=0 ∧ (backCarry (columnSum b B) (N+1) (matchedStop+1))=1) ∨
        (((columnSum k K) matchedStop)=5 ∧ ((columnSum j J) matchedStop)=12 ∧ ((columnSum c C) matchedStop)=4 ∧ ((columnSum b B) matchedStop)=10 ∧ ((columnSum f U) matchedStop)=(backCarry (columnSum b B) (N+1) (matchedStop+1)) ∧
    (carry (columnSum k K) (matchedStop+1))=0 ∧ (carry (columnSum j J) (matchedStop+1))=1 ∧ (carry (columnSum c C) (matchedStop+1))=0 ∧ (carry (columnSum b B) (matchedStop+1))=1 ∧
    (backCarry (columnSum k K) (N+1) (matchedStop+1))=1 ∧ (backCarry (columnSum j J) (N+1) (matchedStop+1))=0 ∧ (backCarry (columnSum c C) (N+1) (matchedStop+1))=1) ∨
        (((columnSum k K) matchedStop)=5 ∧ ((columnSum j J) matchedStop)=12 ∧ ((columnSum c C) matchedStop)=5 ∧ ((columnSum b B) matchedStop)=11+(backCarry (columnSum c C) (N+1) (matchedStop+1)) ∧ ((columnSum f U) matchedStop)=2+2*(backCarry (columnSum c C) (N+1) (matchedStop+1))+(backCarry (columnSum b B) (N+1) (matchedStop+1)) ∧
    (carry (columnSum k K) (matchedStop+1))=0 ∧ (carry (columnSum j J) (matchedStop+1))=1 ∧ (carry (columnSum c C) (matchedStop+1))=0 ∧ (carry (columnSum b B) (matchedStop+1))=1 ∧
    (backCarry (columnSum k K) (N+1) (matchedStop+1))=1 ∧ (backCarry (columnSum j J) (N+1) (matchedStop+1))=1) ∨
        (((columnSum k K) matchedStop)=6 ∧ ((columnSum j J) matchedStop)=13 ∧ ((columnSum c C) matchedStop)=6 ∧ ((columnSum b B) matchedStop)=13+(backCarry (columnSum c C) (N+1) (matchedStop+1)) ∧ ((columnSum f U) matchedStop)=6+2*(backCarry (columnSum c C) (N+1) (matchedStop+1))+(backCarry (columnSum b B) (N+1) (matchedStop+1)) ∧
    (carry (columnSum k K) (matchedStop+1))=0 ∧ (carry (columnSum j J) (matchedStop+1))=1 ∧ (carry (columnSum c C) (matchedStop+1))=0 ∧ (carry (columnSum b B) (matchedStop+1))=1 ∧
    (backCarry (columnSum k K) (N+1) (matchedStop+1))=0 ∧ (backCarry (columnSum j J) (N+1) (matchedStop+1))=0) ∨
        (((columnSum k K) matchedStop)=6 ∧ ((columnSum j J) matchedStop)=13 ∧ ((columnSum c C) matchedStop)=7 ∧ ((columnSum b B) matchedStop)=15+(backCarry (columnSum c C) (N+1) (matchedStop+1)) ∧ ((columnSum f U) matchedStop)=10+2*(backCarry (columnSum c C) (N+1) (matchedStop+1))+(backCarry (columnSum b B) (N+1) (matchedStop+1)) ∧
    (carry (columnSum k K) (matchedStop+1))=0 ∧ (carry (columnSum j J) (matchedStop+1))=1 ∧ (carry (columnSum c C) (matchedStop+1))=0 ∧ (carry (columnSum b B) (matchedStop+1))=1 ∧
    (backCarry (columnSum k K) (N+1) (matchedStop+1))=0 ∧ (backCarry (columnSum j J) (N+1) (matchedStop+1))=1) ∨
        (((columnSum k K) matchedStop)=6 ∧ ((columnSum j J) matchedStop)=14 ∧ ((columnSum c C) matchedStop)=8 ∧ ((columnSum b B) matchedStop)=17+(backCarry (columnSum c C) (N+1) (matchedStop+1)) ∧ ((columnSum f U) matchedStop)=14+2*(backCarry (columnSum c C) (N+1) (matchedStop+1))+(backCarry (columnSum b B) (N+1) (matchedStop+1)) ∧
    (carry (columnSum k K) (matchedStop+1))=0 ∧ (carry (columnSum j J) (matchedStop+1))=1 ∧ (carry (columnSum c C) (matchedStop+1))=0 ∧ (carry (columnSum b B) (matchedStop+1))=1 ∧
    (backCarry (columnSum k K) (N+1) (matchedStop+1))=1 ∧ (backCarry (columnSum j J) (N+1) (matchedStop+1))=0) ∨
        (((columnSum k K) matchedStop)=6 ∧ ((columnSum j J) matchedStop)=14 ∧ ((columnSum c C) matchedStop)=9 ∧ ((columnSum b B) matchedStop)=9 ∧ ((columnSum f U) matchedStop)=9 ∧
    (carry (columnSum k K) (matchedStop+1))=0 ∧ (carry (columnSum j J) (matchedStop+1))=1 ∧ (carry (columnSum c C) (matchedStop+1))=1 ∧ (carry (columnSum b B) (matchedStop+1))=0 ∧
    (backCarry (columnSum k K) (N+1) (matchedStop+1))=1 ∧ (backCarry (columnSum j J) (N+1) (matchedStop+1))=1 ∧ (backCarry (columnSum c C) (N+1) (matchedStop+1))=0 ∧ (backCarry (columnSum b B) (N+1) (matchedStop+1))=1)) ∧
      (P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase.phaseBase (matchedStop-7)=3 →
        (((columnSum m N) matchedStop=1+9*carry (columnSum m N) (matchedStop+1) ∧ (columnSum k K) matchedStop=4) ∨
     ((columnSum m N) matchedStop=2+9*carry (columnSum m N) (matchedStop+1) ∧ (columnSum k K) matchedStop=5) ∨
     ((columnSum m N) matchedStop=3+9*carry (columnSum m N) (matchedStop+1) ∧ (columnSum k K) matchedStop=6)) ∧
    carry (columnSum m N) (matchedStop+1)=backCarry (columnSum m N) N matchedStop) ∧
      (P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase.phaseBase (matchedStop-7)=6 →
        ((columnSum m N) matchedStop=0 ∧ (columnSum k K) matchedStop=6 ∧ backCarry (columnSum m N) N matchedStop=0 ∧ carry (columnSum m N) (matchedStop+1)=0) ∨
    ((columnSum m N) matchedStop=9 ∧ carry (columnSum m N) matchedStop=1 ∧ carry (columnSum m N) (matchedStop+1)=1 ∧
      ((backCarry (columnSum m N) N matchedStop=0 ∧ (columnSum k K) matchedStop=5 ∧ backCarry (columnSum m N) N (matchedStop+1)=0) ∨
       (backCarry (columnSum m N) N matchedStop=1 ∧ (columnSum k K) matchedStop=6 ∧ backCarry (columnSum m N) N (matchedStop+1)=1))))) ∧ 2*matchedStop≤N))))))) ∧
    (r=6 → columnSum d L 5=14 →
    wordPrefix (columnSum c C) 5=[4,14,2,16,8] →
    ∃ (j k m w : Nat → Nat) (J K N Q : Nat),
      Canonical (orbit 196 (t-6)) j J ∧
      Canonical (orbit 196 (t-7)) k K ∧
      Canonical (orbit 196 (t-8)) m N ∧
      Canonical (orbit 196 (t-11)) w Q ∧
      J=N+1 ∧ K=N+1 ∧ C=N+1 ∧ B=N+1 ∧ U=N+1 ∧ L=N+4 ∧
      wordPrefix (columnSum f U) 5=[18,16,13,5,17] ∧
      (columnSum m N 1=11 →
        wordPrefix (columnSum w Q) 6=[1,6,8,5,6,14] →
        columnSum f U 5=6 →
        ∃ matchedStop, ((7≤matchedStop ∧ matchedStop≤N-5 ∧ (columnSum k K) matchedStop≠9 ∧
      (∀ i, 7≤i → i<matchedStop → (columnSum k K) i=9) ∧
      (∀ n, 7+n≤matchedStop →
        (P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase.phaseBase n=3 ∨ P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase.phaseBase n=6) ∧
        (columnSum m N) (6+n)=P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase.phaseBase n+9*carry (columnSum m N) (7+n) ∧
        backCarry (columnSum m N) N (6+n)=carry (columnSum m N) (7+n)) ∧
      (∀ h, N=2*h → matchedStop≤h)) ∧
      matchedStop<N-5 ∧
      (∀ i, 7≤i → i≤matchedStop →
        carry (columnSum k K) i=1 ∧ carry (columnSum j J) i=0 ∧ carry (columnSum c C) i=1 ∧ carry (columnSum b B) i=0 ∧
  backCarry (columnSum k K) (N+1) i=0 ∧ backCarry (columnSum j J) (N+1) i=1 ∧
  backCarry (columnSum c C) (N+1) i=0 ∧ backCarry (columnSum b B) (N+1) i=1) ∧
      (∀ i, 7≤i → i<matchedStop →
        (columnSum k K) i=9 ∧ (columnSum j J) i=9 ∧ (columnSum c C) i=9 ∧ (columnSum b B) i=9 ∧ (columnSum f U) i=9) ∧
      ((columnSum k K) matchedStop=4 ∨ (columnSum k K) matchedStop=5 ∨ (columnSum k K) matchedStop=6) ∧
      ((((columnSum k K) matchedStop)=4 ∧ ((columnSum j J) matchedStop)=9 ∧ ((columnSum c C) matchedStop)=9 ∧ ((columnSum b B) matchedStop)=9 ∧ ((columnSum f U) matchedStop)=9 ∧
    (carry (columnSum k K) (matchedStop+1))=0 ∧ (carry (columnSum j J) (matchedStop+1))=0 ∧ (carry (columnSum c C) (matchedStop+1))=1 ∧ (carry (columnSum b B) (matchedStop+1))=0 ∧
    (backCarry (columnSum k K) (N+1) (matchedStop+1))=0 ∧ (backCarry (columnSum j J) (N+1) (matchedStop+1))=1 ∧ (backCarry (columnSum c C) (N+1) (matchedStop+1))=0 ∧ (backCarry (columnSum b B) (N+1) (matchedStop+1))=1) ∨
        (((columnSum k K) matchedStop)=5 ∧ ((columnSum j J) matchedStop)=12 ∧ ((columnSum c C) matchedStop)=4 ∧ ((columnSum b B) matchedStop)=9 ∧ ((columnSum f U) matchedStop)=9 ∧
    (carry (columnSum k K) (matchedStop+1))=0 ∧ (carry (columnSum j J) (matchedStop+1))=1 ∧ (carry (columnSum c C) (matchedStop+1))=0 ∧ (carry (columnSum b B) (matchedStop+1))=0 ∧
    (backCarry (columnSum k K) (N+1) (matchedStop+1))=1 ∧ (backCarry (columnSum j J) (N+1) (matchedStop+1))=0 ∧ (backCarry (columnSum c C) (N+1) (matchedStop+1))=0 ∧ (backCarry (columnSum b B) (N+1) (matchedStop+1))=1) ∨
        (((columnSum k K) matchedStop)=5 ∧ ((columnSum j J) matchedStop)=12 ∧ ((columnSum c C) matchedStop)=4 ∧ ((columnSum b B) matchedStop)=10 ∧ ((columnSum f U) matchedStop)=(backCarry (columnSum b B) (N+1) (matchedStop+1)) ∧
    (carry (columnSum k K) (matchedStop+1))=0 ∧ (carry (columnSum j J) (matchedStop+1))=1 ∧ (carry (columnSum c C) (matchedStop+1))=0 ∧ (carry (columnSum b B) (matchedStop+1))=1 ∧
    (backCarry (columnSum k K) (N+1) (matchedStop+1))=1 ∧ (backCarry (columnSum j J) (N+1) (matchedStop+1))=0 ∧ (backCarry (columnSum c C) (N+1) (matchedStop+1))=1) ∨
        (((columnSum k K) matchedStop)=5 ∧ ((columnSum j J) matchedStop)=12 ∧ ((columnSum c C) matchedStop)=5 ∧ ((columnSum b B) matchedStop)=11+(backCarry (columnSum c C) (N+1) (matchedStop+1)) ∧ ((columnSum f U) matchedStop)=2+2*(backCarry (columnSum c C) (N+1) (matchedStop+1))+(backCarry (columnSum b B) (N+1) (matchedStop+1)) ∧
    (carry (columnSum k K) (matchedStop+1))=0 ∧ (carry (columnSum j J) (matchedStop+1))=1 ∧ (carry (columnSum c C) (matchedStop+1))=0 ∧ (carry (columnSum b B) (matchedStop+1))=1 ∧
    (backCarry (columnSum k K) (N+1) (matchedStop+1))=1 ∧ (backCarry (columnSum j J) (N+1) (matchedStop+1))=1) ∨
        (((columnSum k K) matchedStop)=6 ∧ ((columnSum j J) matchedStop)=13 ∧ ((columnSum c C) matchedStop)=6 ∧ ((columnSum b B) matchedStop)=13+(backCarry (columnSum c C) (N+1) (matchedStop+1)) ∧ ((columnSum f U) matchedStop)=6+2*(backCarry (columnSum c C) (N+1) (matchedStop+1))+(backCarry (columnSum b B) (N+1) (matchedStop+1)) ∧
    (carry (columnSum k K) (matchedStop+1))=0 ∧ (carry (columnSum j J) (matchedStop+1))=1 ∧ (carry (columnSum c C) (matchedStop+1))=0 ∧ (carry (columnSum b B) (matchedStop+1))=1 ∧
    (backCarry (columnSum k K) (N+1) (matchedStop+1))=0 ∧ (backCarry (columnSum j J) (N+1) (matchedStop+1))=0) ∨
        (((columnSum k K) matchedStop)=6 ∧ ((columnSum j J) matchedStop)=13 ∧ ((columnSum c C) matchedStop)=7 ∧ ((columnSum b B) matchedStop)=15+(backCarry (columnSum c C) (N+1) (matchedStop+1)) ∧ ((columnSum f U) matchedStop)=10+2*(backCarry (columnSum c C) (N+1) (matchedStop+1))+(backCarry (columnSum b B) (N+1) (matchedStop+1)) ∧
    (carry (columnSum k K) (matchedStop+1))=0 ∧ (carry (columnSum j J) (matchedStop+1))=1 ∧ (carry (columnSum c C) (matchedStop+1))=0 ∧ (carry (columnSum b B) (matchedStop+1))=1 ∧
    (backCarry (columnSum k K) (N+1) (matchedStop+1))=0 ∧ (backCarry (columnSum j J) (N+1) (matchedStop+1))=1) ∨
        (((columnSum k K) matchedStop)=6 ∧ ((columnSum j J) matchedStop)=14 ∧ ((columnSum c C) matchedStop)=8 ∧ ((columnSum b B) matchedStop)=17+(backCarry (columnSum c C) (N+1) (matchedStop+1)) ∧ ((columnSum f U) matchedStop)=14+2*(backCarry (columnSum c C) (N+1) (matchedStop+1))+(backCarry (columnSum b B) (N+1) (matchedStop+1)) ∧
    (carry (columnSum k K) (matchedStop+1))=0 ∧ (carry (columnSum j J) (matchedStop+1))=1 ∧ (carry (columnSum c C) (matchedStop+1))=0 ∧ (carry (columnSum b B) (matchedStop+1))=1 ∧
    (backCarry (columnSum k K) (N+1) (matchedStop+1))=1 ∧ (backCarry (columnSum j J) (N+1) (matchedStop+1))=0) ∨
        (((columnSum k K) matchedStop)=6 ∧ ((columnSum j J) matchedStop)=14 ∧ ((columnSum c C) matchedStop)=9 ∧ ((columnSum b B) matchedStop)=9 ∧ ((columnSum f U) matchedStop)=9 ∧
    (carry (columnSum k K) (matchedStop+1))=0 ∧ (carry (columnSum j J) (matchedStop+1))=1 ∧ (carry (columnSum c C) (matchedStop+1))=1 ∧ (carry (columnSum b B) (matchedStop+1))=0 ∧
    (backCarry (columnSum k K) (N+1) (matchedStop+1))=1 ∧ (backCarry (columnSum j J) (N+1) (matchedStop+1))=1 ∧ (backCarry (columnSum c C) (N+1) (matchedStop+1))=0 ∧ (backCarry (columnSum b B) (N+1) (matchedStop+1))=1)) ∧
      (P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase.phaseBase (matchedStop-7)=3 →
        (((columnSum m N) matchedStop=1+9*carry (columnSum m N) (matchedStop+1) ∧ (columnSum k K) matchedStop=4) ∨
     ((columnSum m N) matchedStop=2+9*carry (columnSum m N) (matchedStop+1) ∧ (columnSum k K) matchedStop=5) ∨
     ((columnSum m N) matchedStop=3+9*carry (columnSum m N) (matchedStop+1) ∧ (columnSum k K) matchedStop=6)) ∧
    carry (columnSum m N) (matchedStop+1)=backCarry (columnSum m N) N matchedStop) ∧
      (P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase.phaseBase (matchedStop-7)=6 →
        ((columnSum m N) matchedStop=0 ∧ (columnSum k K) matchedStop=6 ∧ backCarry (columnSum m N) N matchedStop=0 ∧ carry (columnSum m N) (matchedStop+1)=0) ∨
    ((columnSum m N) matchedStop=9 ∧ carry (columnSum m N) matchedStop=1 ∧ carry (columnSum m N) (matchedStop+1)=1 ∧
      ((backCarry (columnSum m N) N matchedStop=0 ∧ (columnSum k K) matchedStop=5 ∧ backCarry (columnSum m N) N (matchedStop+1)=0) ∨
       (backCarry (columnSum m N) N matchedStop=1 ∧ (columnSum k K) matchedStop=6 ∧ backCarry (columnSum m N) N (matchedStop+1)=1))))) ∧ 2*matchedStop≤N ∧
          Admissible U (columnSum f U) ∧
          [columnSum f U 0,columnSum f U 1,columnSum f U 2,
            columnSum f U 3,columnSum f U 4,columnSum f U 5]=[18,16,13,5,17,6] ∧
          (∀ i, 6≤i → i<matchedStop → columnSum f U i=9) ∧
          2*matchedStop<U ∧
          ((13≤matchedStop → ∀ (runWidth : Nat) (terminal start : Nat → Nat),
            FullProfiledRun (t+6) runWidth 3 terminal start →
            columnSum f U matchedStop<15 ∧ (((columnSum k K matchedStop)=4 ∧ (columnSum j J matchedStop)=9 ∧ (columnSum c C matchedStop)=9 ∧ (columnSum b B matchedStop)=9 ∧ (columnSum f U matchedStop)=9 ∧
    (carry (columnSum k K) (matchedStop+1))=0 ∧ (carry (columnSum j J) (matchedStop+1))=0 ∧ (carry (columnSum c C) (matchedStop+1))=1 ∧ (carry (columnSum b B) (matchedStop+1))=0 ∧
    (backCarry (columnSum k K) (N+1) (matchedStop+1))=0 ∧ (backCarry (columnSum j J) (N+1) (matchedStop+1))=1 ∧ (backCarry (columnSum c C) (N+1) (matchedStop+1))=0 ∧ (backCarry (columnSum b B) (N+1) (matchedStop+1))=1) ∨
  ((columnSum k K matchedStop)=5 ∧ (columnSum j J matchedStop)=12 ∧ (columnSum c C matchedStop)=4 ∧ (columnSum b B matchedStop)=9 ∧ (columnSum f U matchedStop)=9 ∧
    (carry (columnSum k K) (matchedStop+1))=0 ∧ (carry (columnSum j J) (matchedStop+1))=1 ∧ (carry (columnSum c C) (matchedStop+1))=0 ∧ (carry (columnSum b B) (matchedStop+1))=0 ∧
    (backCarry (columnSum k K) (N+1) (matchedStop+1))=1 ∧ (backCarry (columnSum j J) (N+1) (matchedStop+1))=0 ∧ (backCarry (columnSum c C) (N+1) (matchedStop+1))=0 ∧ (backCarry (columnSum b B) (N+1) (matchedStop+1))=1) ∨
  ((columnSum k K matchedStop)=5 ∧ (columnSum j J matchedStop)=12 ∧ (columnSum c C matchedStop)=4 ∧ (columnSum b B matchedStop)=10 ∧ (columnSum f U matchedStop)=(backCarry (columnSum b B) (N+1) (matchedStop+1)) ∧
    (carry (columnSum k K) (matchedStop+1))=0 ∧ (carry (columnSum j J) (matchedStop+1))=1 ∧ (carry (columnSum c C) (matchedStop+1))=0 ∧ (carry (columnSum b B) (matchedStop+1))=1 ∧
    (backCarry (columnSum k K) (N+1) (matchedStop+1))=1 ∧ (backCarry (columnSum j J) (N+1) (matchedStop+1))=0 ∧ (backCarry (columnSum c C) (N+1) (matchedStop+1))=1) ∨
  ((columnSum k K matchedStop)=5 ∧ (columnSum j J matchedStop)=12 ∧ (columnSum c C matchedStop)=5 ∧ (columnSum b B matchedStop)=11+(backCarry (columnSum c C) (N+1) (matchedStop+1)) ∧ (columnSum f U matchedStop)=2+2*(backCarry (columnSum c C) (N+1) (matchedStop+1))+(backCarry (columnSum b B) (N+1) (matchedStop+1)) ∧
    (carry (columnSum k K) (matchedStop+1))=0 ∧ (carry (columnSum j J) (matchedStop+1))=1 ∧ (carry (columnSum c C) (matchedStop+1))=0 ∧ (carry (columnSum b B) (matchedStop+1))=1 ∧
    (backCarry (columnSum k K) (N+1) (matchedStop+1))=1 ∧ (backCarry (columnSum j J) (N+1) (matchedStop+1))=1) ∨
  ((columnSum k K matchedStop)=6 ∧ (columnSum j J matchedStop)=13 ∧ (columnSum c C matchedStop)=6 ∧ (columnSum b B matchedStop)=13+(backCarry (columnSum c C) (N+1) (matchedStop+1)) ∧ (columnSum f U matchedStop)=6+2*(backCarry (columnSum c C) (N+1) (matchedStop+1))+(backCarry (columnSum b B) (N+1) (matchedStop+1)) ∧
    (carry (columnSum k K) (matchedStop+1))=0 ∧ (carry (columnSum j J) (matchedStop+1))=1 ∧ (carry (columnSum c C) (matchedStop+1))=0 ∧ (carry (columnSum b B) (matchedStop+1))=1 ∧
    (backCarry (columnSum k K) (N+1) (matchedStop+1))=0 ∧ (backCarry (columnSum j J) (N+1) (matchedStop+1))=0) ∨
  ((columnSum k K matchedStop)=6 ∧ (columnSum j J matchedStop)=13 ∧ (columnSum c C matchedStop)=7 ∧ (columnSum b B matchedStop)=15+(backCarry (columnSum c C) (N+1) (matchedStop+1)) ∧ (columnSum f U matchedStop)=10+2*(backCarry (columnSum c C) (N+1) (matchedStop+1))+(backCarry (columnSum b B) (N+1) (matchedStop+1)) ∧
    (carry (columnSum k K) (matchedStop+1))=0 ∧ (carry (columnSum j J) (matchedStop+1))=1 ∧ (carry (columnSum c C) (matchedStop+1))=0 ∧ (carry (columnSum b B) (matchedStop+1))=1 ∧
    (backCarry (columnSum k K) (N+1) (matchedStop+1))=0 ∧ (backCarry (columnSum j J) (N+1) (matchedStop+1))=1) ∨
  ((columnSum k K matchedStop)=6 ∧ (columnSum j J matchedStop)=14 ∧ (columnSum c C matchedStop)=8 ∧ (columnSum b B matchedStop)=17 ∧ (columnSum f U matchedStop)=14 ∧
    (carry (columnSum k K) (matchedStop+1))=0 ∧ (carry (columnSum j J) (matchedStop+1))=1 ∧ (carry (columnSum c C) (matchedStop+1))=0 ∧ (carry (columnSum b B) (matchedStop+1))=1 ∧
    (backCarry (columnSum k K) (N+1) (matchedStop+1))=1 ∧ (backCarry (columnSum j J) (N+1) (matchedStop+1))=0 ∧ (backCarry (columnSum c C) (N+1) (matchedStop+1))=0 ∧ (backCarry (columnSum b B) (N+1) (matchedStop+1))=0) ∨
  ((columnSum k K matchedStop)=6 ∧ (columnSum j J matchedStop)=14 ∧ (columnSum c C matchedStop)=9 ∧ (columnSum b B matchedStop)=9 ∧ (columnSum f U matchedStop)=9 ∧
    (carry (columnSum k K) (matchedStop+1))=0 ∧ (carry (columnSum j J) (matchedStop+1))=1 ∧ (carry (columnSum c C) (matchedStop+1))=1 ∧ (carry (columnSum b B) (matchedStop+1))=0 ∧
    (backCarry (columnSum k K) (N+1) (matchedStop+1))=1 ∧ (backCarry (columnSum j J) (N+1) (matchedStop+1))=1 ∧ (backCarry (columnSum c C) (N+1) (matchedStop+1))=0 ∧ (backCarry (columnSum b B) (N+1) (matchedStop+1))=1))) ∧
          ((Palindrome (orbit 196 (t+7)) → ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((( ( ( (matchedStop < 9 ∧
          (matchedStop = 7 ∨ matchedStop = 8) ∧
          (matchedStop = 8 → 10 ≤ columnSum f U 8 ∧ columnSum f U 8 ≤ 12)) ∧
          (columnSum f U 7 = 1 ∨ columnSum f U 7 = 9 ∨
      columnSum f U 7 = 10 ∨ columnSum f U 7 = 11 ∨ 14 ≤ columnSum f U 7) ∧
    (columnSum f U 7 = 9 →
      10 ≤ U ∧ 10 ≤ columnSum f U 8 ∧ columnSum f U 8 ≤ 12 ∧
      columnSum f U 9 ≠ 3 ∧ columnSum f U 9 ≠ 12)) ∧
    (columnSum f U) 7≤17 ∧
    (((columnSum f U 7 = 1 ∨ columnSum f U 7 = 9 ∨
      columnSum f U 7 = 10 ∨ columnSum f U 7 = 11 ∨ 14 ≤ columnSum f U 7) ∧
    (columnSum f U 7 = 9 →
      10 ≤ U ∧ 10 ≤ columnSum f U 8 ∧ columnSum f U 8 ≤ 12 ∧
      columnSum f U 9 ≠ 3 ∧ columnSum f U 9 ≠ 12)) ∧
    (14 ≤ columnSum f U 7 ∧ columnSum f U 7 ≤ 17 →
      columnSum f U 8 ≠ 6 ∧ columnSum f U 8 ≠ 15) ∧
    (¬ ((columnSum f U 7 = 14 ∧
          (columnSum f U 8 = 8 ∨ columnSum f U 8 = 17)) ∨
        (columnSum f U 7 = 15 ∧
          (columnSum f U 8 = 5 ∨ columnSum f U 8 = 14)) ∨
        (columnSum f U 7 = 16 ∧
          (columnSum f U 8 = 5 ∨ columnSum f U 8 = 7 ∨
           columnSum f U 8 = 14 ∨ columnSum f U 8 = 16)))) ∧
    (columnSum f U 7 = 9 → columnSum f U 8 = 10 →
      columnSum f U 9 ≠ 1 ∧ columnSum f U 9 ≠ 3 ∧
      columnSum f U 9 ≠ 4 ∧ columnSum f U 9 ≠ 10 ∧
      columnSum f U 9 ≠ 12 ∧ columnSum f U 9 ≠ 13) ∧
    ((columnSum f U 7 = 10 ∨ columnSum f U 7 = 11) →
    let q := (iterPairs (columnSum f U) U 6).2
    let s := (iterPairs (columnSum f U) U 7).2
    let v := nextColumns s (U+4)
    (iterPairs (columnSum f U) U 6).1=U+3 ∧ Admissible (U+3) q ∧
    [q 0,q 1,q 2,q 3,q 4,q 5,q 6]=[11,2,7,16,17,15,5] ∧
    (iterPairs (columnSum f U) U 7).1=U+4 ∧ Admissible (U+4) s ∧
    carry s (U+4)=0 ∧ carry v (U+4)=0 ∧
    carry (nextColumns v (U+4)) (U+4)=0 ∧
    s 6=11 ∧ carry s 6=1 ∧
    (∀ i, i<U+4 →
      ((s i) % 5=0 ∨
        ((s i) % 5=1 ∧ 2*(carry s i+carry s (U+4-1-i))+(carry v i+carry v (U+4-1-i))≤5) ∨
        ((s i) % 5=2 ∧ (carry s i+carry s (U+4-1-i))=0 ∧ (carry v i+carry v (U+4-1-i))≤1) ∨
        ((s i) % 5=4 ∧ ((carry s i+carry s (U+4-1-i))=2 ∨ ((carry s i+carry s (U+4-1-i))=1 ∧ 1≤(carry v i+carry v (U+4-1-i))))))) ∧
    ((columnSum f U 7=10 ∧
        ((q 7=4 ∧ s 7=9) ∨ (q 7=5 ∧ s 7=10) ∨ (q 7=6 ∧ s 7=11))) ∨
      (columnSum f U 7=11 ∧
        ((q 7=13 ∧ s 7=9) ∨ (q 7=14 ∧ s 7=10) ∨ (q 7=15 ∧ s 7=11)))))) ∧
    ((((columnSum f U) 7=14 ∨ (columnSum f U) 7=16) → 1≤(columnSum f U) 8) ∧
    ((columnSum f U) 7=17 → (columnSum f U) 8≤16)) ∧
    (matchedStop=8 →
      ((columnSum k K) 8=6 ∧ (columnSum j J) 8=13 ∧ (columnSum c C) 8=7 ∧ (columnSum b B) 8=15+backCarry (columnSum c C) (N+1) 9 ∧
      (columnSum f U) 8=10+2*backCarry (columnSum c C) (N+1) 9+backCarry (columnSum b B) (N+1) 9 ∧
      carry (columnSum k K) 9=0 ∧ carry (columnSum j J) 9=1 ∧ carry (columnSum c C) 9=0 ∧ carry (columnSum b B) 9=1 ∧
      backCarry (columnSum k K) (N+1) 9=0 ∧ backCarry (columnSum j J) (N+1) 9=1) ∧
    (((columnSum m N) 8=0 ∧ backCarry (columnSum m N) N 8=0 ∧ carry (columnSum m N) 9=0) ∨
      ((columnSum m N) 8=9 ∧ carry (columnSum m N) 9=1 ∧ backCarry (columnSum m N) N 8=1 ∧ backCarry (columnSum m N) N 9=1)) ∧
    ((4≤(columnSum k K) 9 ∧ (columnSum k K) 9≤8 ∧ 9≤(columnSum j J) 9 ∧ (columnSum j J) 9≤16 ∧
    carry (columnSum k K) (9+1)=0 ∧ carry (columnSum j J) (9+1)=1 ∧
    ((backCarry (columnSum c C) (N+1) 9=0 ∧ backCarry (columnSum b B) (N+1) 9=0 ∧
      4≤(columnSum k K) 9 ∧ (columnSum k K) 9≤5 ∧ 9≤(columnSum j J) 9 ∧ (columnSum j J) 9≤11 ∧ (columnSum c C) 9≤4 ∧ (columnSum b B) 9≤9) ∨
     (backCarry (columnSum c C) (N+1) 9=0 ∧ backCarry (columnSum b B) (N+1) 9=1 ∧
      5≤(columnSum k K) 9 ∧ (columnSum k K) 9≤7 ∧ 11≤(columnSum j J) 9 ∧ (columnSum j J) 9≤14 ∧
      4≤(columnSum c C) 9 ∧ (columnSum c C) 9≤9 ∧ 9≤(columnSum b B) 9 ∧ (columnSum b B) 9≤18) ∨
     (backCarry (columnSum c C) (N+1) 9=1 ∧ backCarry (columnSum b B) (N+1) 9=0 ∧
      7≤(columnSum k K) 9 ∧ (columnSum k K) 9≤8 ∧ 14≤(columnSum j J) 9 ∧ (columnSum j J) 9≤16 ∧
      9≤(columnSum c C) 9 ∧ (columnSum c C) 9≤14 ∧ (columnSum b B) 9≤9))) ∧
    (columnSum k K) 9≠9 ∧
    (columnSum m N) 9=(columnSum k K) 9+9*carry (columnSum m N) 10 ∧ carry (columnSum m N) 10=backCarry (columnSum m N) N 9 ∧
    ((columnSum m N) 8=9 → carry (columnSum m N) 10=1) ∧
    (((columnSum f U) 8=10 ∧ ((columnSum k K) 9=4 ∨ (columnSum k K) 9=5) ∧
      ((columnSum m N) 9=4 ∨ (columnSum m N) 9=5 ∨ (columnSum m N) 9=13 ∨ (columnSum m N) 9=14)) ∨
     ((columnSum f U) 8=11 ∧ ((columnSum k K) 9=5 ∨ (columnSum k K) 9=6 ∨ (columnSum k K) 9=7) ∧
      ((columnSum m N) 9=5 ∨ (columnSum m N) 9=6 ∨ (columnSum m N) 9=7 ∨ (columnSum m N) 9=14 ∨ (columnSum m N) 9=15 ∨ (columnSum m N) 9=16)) ∨
     ((columnSum f U) 8=12 ∧ ((columnSum k K) 9=7 ∨ (columnSum k K) 9=8) ∧
      ((columnSum m N) 9=7 ∨ (columnSum m N) 9=8 ∨ (columnSum m N) 9=16 ∨ (columnSum m N) 9=17)))) ∧
    ((columnSum f U) 8=10 →
      (columnSum k K) 9=5 ∧ ((columnSum m N) 9=5 ∨ (columnSum m N) 9=14) ∧
        (columnSum m N) 9=5+9*backCarry (columnSum m N) N 9 ∧ ((columnSum m N) 8=9 → (columnSum m N) 9=14) ∧
      (2≤(columnSum b B) 9 ∧ (columnSum b B) 9≤8 ∧
    (columnSum f U) 9=2*(columnSum b B) 9+1+backCarry (columnSum b B) (N+1) (9+1) ∧
    6≤(columnSum f U) 9 ∧ (columnSum f U) 9≤18 ∧ carry (columnSum b B) (9+1)=0 ∧
    ((columnSum b B) 9=2 → backCarry (columnSum b B) (N+1) (9+1)=1) ∧
    4≤(columnSum k K) (9+1) ∧ (columnSum k K) (9+1)≤15 ∧
    (columnSum k K) (9+1)+backCarry (columnSum m N) N 9≤15 ∧
    ((columnSum f U) 9=18 → (columnSum m N) 9=5 ∧ backCarry (columnSum m N) N 9=0 ∧ (columnSum k K) (9+1)=15) ∧
    ((columnSum f U) 9≠10 ∧ (columnSum f U) 9≠12 ∧ (columnSum f U) 9≠13 →
      (columnSum f U) 9=6 ∨ (columnSum f U) 9=7 ∨ (columnSum f U) 9=8 ∨ (columnSum f U) 9=9 ∨ (columnSum f U) 9=11 ∨
      (columnSum f U) 9=14 ∨ (columnSum f U) 9=15 ∨ (columnSum f U) 9=16 ∨ (columnSum f U) 9=17 ∨ (columnSum f U) 9=18)) ∧
      ((columnSum f U) 9=6 ∨ (columnSum f U) 9=7 ∨ (columnSum f U) 9=8 ∨ (columnSum f U) 9=9 ∨ (columnSum f U) 9=11 ∨
        (columnSum f U) 9=14 ∨ (columnSum f U) 9=15 ∨ (columnSum f U) 9=16 ∨ (columnSum f U) 9=17 ∨ (columnSum f U) 9=18) ∧
      ((columnSum f U) 9=18 → (columnSum m N) 8=0)))) ∧
    (matchedStop=8 → columnSum f U 8=10 →
      columnSum f U 9≠18 ∧ columnSum f U 9≤17 ∧
      (columnSum f U 9=6 ∨ columnSum f U 9=7 ∨ columnSum f U 9=8 ∨
       columnSum f U 9=9 ∨ columnSum f U 9=11 ∨ columnSum f U 9=14 ∨
       columnSum f U 9=15 ∨ columnSum f U 9=16 ∨ columnSum f U 9=17))) ∧
    (matchedStop=8 → columnSum f U 8=10 →
    ((columnSum f U) 9≤8 →
      (columnSum k K) 10=4 ∧ (columnSum m N) 9=14 ∧ backCarry (columnSum m N) N 9=1 ∧
      (columnSum m N) 10=9 ∧ carry (columnSum m N) 10=1 ∧ carry (columnSum m N) 11=1 ∧
      backCarry (columnSum m N) N 10=0 ∧ backCarry (columnSum m N) N 11=0 ∧
      (columnSum m N) 10≠(columnSum k K) 10+9*backCarry (columnSum m N) N 10) ∧
    ((columnSum f U) 9=6 →
      (columnSum j J) 10=9 ∧ (columnSum c C) 10=9 ∧ (columnSum b B) 10=18 ∧
      (columnSum f U) 10=16+backCarry (columnSum b B) (N+1) 11 ∧
      ((columnSum f U) 10=16 ∨ (columnSum f U) 10=17) ∧
      carry (columnSum k K) 11=0 ∧ carry (columnSum j J) 11=1 ∧
      carry (columnSum c C) 11=0 ∧ carry (columnSum b B) 11=1 ∧
      backCarry (columnSum k K) (N+1) 11=1 ∧
      backCarry (columnSum j J) (N+1) 11=0 ∧ backCarry (columnSum c C) (N+1) 11=0))) ∧
    (14≤columnSum f U 7 →
      matchedStop=7 ∧
      ((((columnSum k K) 8 + backCarry (columnSum m N) N 7 ≤ 13 ∧
    1 ≤ (columnSum c C) 8 ∧ (columnSum c C) 8 ≤ 16 ∧
    ((columnSum f U) 7 = 14 → 8 ≤ (columnSum f U) 8) ∧
    ((columnSum f U) 7 = 15 → (columnSum f U) 8 = 0 ∨ (columnSum f U) 8 = 4 ∨ 6 ≤ (columnSum f U) 8) ∧
    ((columnSum f U) 7 = 16 → 1 ≤ (columnSum f U) 8) ∧
    ((columnSum f U) 7 = 17 →
      (columnSum f U) 8 = 0 ∨
      ((columnSum f U) 8 = 1 ∧ (columnSum m N) 7 = 3 ∧ (columnSum m N) 8 = 9 ∧ (columnSum m N) 9 = 9 ∧
       (columnSum k K) 8 = 13 ∧ (columnSum k K) 9 = 9 ∧ (columnSum j J) 8 = 7 ∧ (columnSum j J) 9 = 0 ∧
       (columnSum c C) 8 = 15 ∧ (columnSum c C) 9 ≤ 1 ∧ (columnSum b B) 8 = 10 ∧ (columnSum b B) 9 ≤ 4))) ∧
    ((columnSum f U) 7=17 →
      (columnSum f U) 8=0 ∨
      ((columnSum f U) 8=1 ∧ (columnSum m N) 9=9 ∧ (columnSum k K) 9=9 ∧ carry (columnSum m N) 9=0 ∧
       backCarry (columnSum m N) N 9=1 ∧ backCarry (columnSum k K) (N+1) 9=1))) ∧
    ((columnSum f U) 7=17 → (columnSum f U) 8=0)))) ∧
    (14≤columnSum f U 7 →
      columnSum m N 6=3 ∧
      (columnSum m N 7=3 → columnSum m N 8=9 → columnSum m N 9≤17))) ∧
    (columnSum f U 7=17 →
      columnSum f U 8=0 ∧
      columnSum k K 8=9 ∧ columnSum j J 8=9 ∧
      columnSum c C 8=9 ∧ columnSum b B 8=9 ∧
      (columnSum m N 8=6 ∨ columnSum m N 8=15) ∧
      carry (columnSum k K) 9=0 ∧ carry (columnSum j J) 9=1 ∧
      carry (columnSum c C) 9=0 ∧ carry (columnSum b B) 9=1 ∧
      backCarry (columnSum k K) (N+1) 9=1 ∧
      backCarry (columnSum j J) (N+1) 9=0 ∧
      backCarry (columnSum c C) (N+1) 9=1 ∧
      backCarry (columnSum b B) (N+1) 9=1)) ∧
    (matchedStop=8 → columnSum f U 8=10 →
      columnSum f U 9≠8 ∧
      (columnSum f U 9=7 → columnSum f U 10=0 ∨ columnSum f U 10=18))) ∧
    (columnSum f U 7=17 → columnSum m N 7=3)) ∧
    (matchedStop=8 → columnSum f U 8=10 → columnSum f U 9=7 →
      columnSum c C 10=9 ∧ columnSum b B 10=9 ∧ columnSum f U 10=18 ∧
      carry (columnSum c C) 11=0 ∧ carry (columnSum b B) 11=0 ∧
      backCarry (columnSum j J) (N+1) 11=0 ∧
      backCarry (columnSum c C) (N+1) 11=1 ∧
      backCarry (columnSum b B) (N+1) 11=0)) ∧
    (columnSum f U 7=17 →
    let forwardF := columnSum f U
    let forwardWidth := U+3
    let forwardA := nextColumns forwardF U
    let forwardE := nextColumns forwardA (U+1)
    let forwardD := nextColumns forwardE (U+2)
    let forwardU := nextColumns forwardD forwardWidth
    let forwardR := nextColumns forwardU forwardWidth
    let forwardQ := nextColumns forwardR forwardWidth
    let forwardS := nextColumns forwardQ forwardWidth
    let forwardT := nextColumns forwardS (forwardWidth+1)
    iterPairs forwardF U 7=(forwardWidth+1,forwardS) ∧ Admissible (forwardWidth+1) forwardS ∧
    carry forwardS (forwardWidth+1)=0 ∧ carry forwardT (forwardWidth+1)=0 ∧
    carry (nextColumns forwardT (forwardWidth+1)) (forwardWidth+1)=0 ∧
    forwardD 7=8 ∧ forwardD 8=11 ∧ forwardU 7=17 ∧ forwardR 7=14 ∧ forwardQ 7=9 ∧
    forwardS 7=14 ∧ carry forwardS 7=1 ∧ carry forwardS 8=1 ∧
    forwardS 8=1+4*backCarry forwardD forwardWidth 9+2*backCarry forwardU forwardWidth 9+backCarry forwardR forwardWidth 9 ∧
    ((backCarry forwardD forwardWidth 9=0 ∧ backCarry forwardU forwardWidth 9=1 ∧ backCarry forwardR forwardWidth 9=1 ∧ forwardS 8=4) ∨
     (backCarry forwardD forwardWidth 9=1 ∧ backCarry forwardU forwardWidth 9=0 ∧ backCarry forwardR forwardWidth 9=0 ∧ forwardS 8=5) ∨
     (backCarry forwardD forwardWidth 9=1 ∧ backCarry forwardU forwardWidth 9=0 ∧ backCarry forwardR forwardWidth 9=1 ∧ forwardS 8=6)))) ∧
    ((columnSum f U 7=10 ∨ columnSum f U 7=11) →
    matchedStop=7 ∧
    ((4≤(columnSum k K) 8 ∧ (columnSum k K) 8≤7 ∧
    (columnSum m N) 8=(columnSum k K) 8-3+9*backCarry (columnSum m N) N 8 ∧ carry (columnSum m N) 9=backCarry (columnSum m N) N 8 ∧
    (columnSum k K) 9≤14 ∧ (columnSum k K) 8≤(columnSum k K) 9+4 ∧
    ((columnSum f U) 7=10 →
      ((columnSum k K) 8=4 ∧ (columnSum j J) 8=9 ∧ (columnSum c C) 8=0 ∧ (columnSum b B) 8=0 ∧ (columnSum f U) 8=1 ∧
       (columnSum k K) 9=9 ∧ (columnSum j J) 9=9 ∧ (columnSum c C) 9=0 ∧ (columnSum b B) 9≤1 ∧ (columnSum f U) 9≤3) ∨
      ((columnSum k K) 8=5 ∧ 6≤(columnSum f U) 8 ∧ (columnSum f U) 8≤17)) ∧
    ((columnSum f U) 7=11 →
      ((columnSum k K) 8=6 ∧ 2≤(columnSum f U) 8 ∧ (columnSum f U) 8≤13) ∨
      ((columnSum k K) 8=7 ∧ (columnSum j J) 8=14 ∧ (columnSum c C) 8=9 ∧ (columnSum b B) 8=18 ∧ (columnSum f U) 8=18 ∧
       (columnSum k K) 9=4 ∧ (columnSum j J) 9=9 ∧ (columnSum c C) 9=9 ∧ (columnSum b B) 9=18 ∧
       ((columnSum f U) 9=17 ∨ (columnSum f U) 9=18) ∧ ((columnSum m N) 8=4 ∨ (columnSum m N) 8=13) ∧ ((columnSum m N) 9=0 ∨ (columnSum m N) 9=9))) ∧
    (backCarry (columnSum k K) (N+1) 9=1 → backCarry (columnSum j J) (N+1) 9=1 →
      (columnSum k K) 9=9 ∧ (columnSum j J) 9=9 ∧ (columnSum c C) 9=0 ∧ (columnSum b B) 9≤1 ∧
      backCarry (columnSum c C) (N+1) 9=0 ∧ backCarry (columnSum b B) (N+1) 9=0 ∧
      (((columnSum f U) 7=10 ∧ (columnSum k K) 8=4 ∧ (columnSum j J) 8=9 ∧ (columnSum c C) 8=0 ∧ (columnSum b B) 8=0 ∧ (columnSum f U) 8=1 ∧ (columnSum f U) 9≤3) ∨
       ((columnSum f U) 7=10 ∧ (columnSum k K) 8=5 ∧ (columnSum j J) 8=11 ∧ (columnSum c C) 8=4 ∧ (columnSum b B) 8=8 ∧ (columnSum f U) 8=17 ∧ (columnSum f U) 9≤3) ∨
       ((columnSum f U) 7=11 ∧ (columnSum k K) 8=6 ∧ (columnSum j J) 8=13 ∧ (columnSum c C) 8=8 ∧ (columnSum b B) 8=16 ∧ (columnSum f U) 8=13 ∧ (columnSum f U) 9≤4)))) ∧
    ((columnSum f U) 7=10 → (columnSum f U) 8=17 → (columnSum f U) 9≤3)) ∧
    (columnSum f U 7=10 → columnSum f U 8≤16))) ∧
    (columnSum f U 7=17 → columnSum f U 9=0 →
    (let doubleF := columnSum f U
    let doubleWidth := U+3
    let doubleA := nextColumns doubleF U
    let doubleE := nextColumns doubleA (U+1)
    let doubleD := nextColumns doubleE (U+2)
    let doubleU := nextColumns doubleD doubleWidth
    let doubleR := nextColumns doubleU doubleWidth
    let doubleQ := nextColumns doubleR doubleWidth
    let doubleS := nextColumns doubleQ doubleWidth
    let doubleT := nextColumns doubleS (doubleWidth+1)
    iterPairs doubleF U 7=(doubleWidth+1,doubleS) ∧ Admissible (doubleWidth+1) doubleS ∧
    carry doubleS (doubleWidth+1)=0 ∧ carry doubleT (doubleWidth+1)=0 ∧
    carry (nextColumns doubleT (doubleWidth+1)) (doubleWidth+1)=0 ∧
    (doubleF 10=9 ∨ doubleF 10=18) ∧ doubleD 10=9 ∧ doubleD 11≤1 ∧ doubleS 9=15 ∧ doubleS 10=16) ∧
    ((columnSum f U) 10=9 ∧ (columnSum b B) 9=9 ∧ (columnSum b B) 10=14 ∧ backCarry (columnSum b B) (N+1) 11=0 ∧
    (((columnSum k K) 9=13 ∧ (columnSum j J) 9=6 ∧ (columnSum c C) 9=14 ∧ ((columnSum m N) 9=7 ∨ (columnSum m N) 9=16) ∧
      (columnSum k K) 10=8 ∧ (columnSum j J) 10=18 ∧ (columnSum c C) 10=16 ∧
      ((columnSum m N) 10=1 ∨ (columnSum m N) 10=10) ∧
      carry (columnSum k K) 10=1 ∧ carry (columnSum j J) 10=0 ∧ carry (columnSum c C) 10=1 ∧ carry (columnSum b B) 10=1 ∧
      backCarry (columnSum k K) (N+1) 10=0 ∧ backCarry (columnSum j J) (N+1) 10=1 ∧
      backCarry (columnSum c C) (N+1) 10=1 ∧ backCarry (columnSum b B) (N+1) 10=1 ∧
      backCarry (columnSum k K) (N+1) 11=1 ∧ backCarry (columnSum j J) (N+1) 11=0 ∧
      backCarry (columnSum c C) (N+1) 11=1) ∨
     ((columnSum k K) 9=14 ∧ (columnSum j J) 9=9 ∧ (columnSum c C) 9=9 ∧ ((columnSum m N) 9=8 ∨ (columnSum m N) 9=17) ∧
      (columnSum k K) 10=13 ∧ (columnSum j J) 10=8 ∧ (columnSum c C) 10=17 ∧
      ((columnSum m N) 10=5 ∨ (columnSum m N) 10=14) ∧
      carry (columnSum k K) 10=1 ∧ carry (columnSum j J) 10=1 ∧ carry (columnSum c C) 10=0 ∧ carry (columnSum b B) 10=1 ∧
      backCarry (columnSum k K) (N+1) 10=1 ∧ backCarry (columnSum j J) (N+1) 10=0 ∧
      backCarry (columnSum c C) (N+1) 10=1 ∧ backCarry (columnSum b B) (N+1) 10=1 ∧
      backCarry (columnSum k K) (N+1) 11=1 ∧ backCarry (columnSum j J) (N+1) 11=0 ∧
      backCarry (columnSum c C) (N+1) 11=0))))) ∧
    (matchedStop=8 → columnSum f U 8=10 → columnSum f U 9=7 →
    ((((((2≤(columnSum b B) 9 ∧ (columnSum b B) 9≤8 ∧
    (columnSum f U) 9=2*(columnSum b B) 9+1+backCarry (columnSum b B) (N+1) (9+1) ∧
    6≤(columnSum f U) 9 ∧ (columnSum f U) 9≤18 ∧ carry (columnSum b B) (9+1)=0 ∧
    ((columnSum b B) 9=2 → backCarry (columnSum b B) (N+1) (9+1)=1) ∧
    4≤(columnSum k K) (9+1) ∧ (columnSum k K) (9+1)≤15 ∧
    (columnSum k K) (9+1)+backCarry (columnSum m N) N 9≤15 ∧
    ((columnSum f U) 9=18 → (columnSum m N) 9=5 ∧ backCarry (columnSum m N) N 9=0 ∧ (columnSum k K) (9+1)=15) ∧
    ((columnSum f U) 9≠10 ∧ (columnSum f U) 9≠12 ∧ (columnSum f U) 9≠13 →
      (columnSum f U) 9=6 ∨ (columnSum f U) 9=7 ∨ (columnSum f U) 9=8 ∨ (columnSum f U) 9=9 ∨ (columnSum f U) 9=11 ∨
      (columnSum f U) 9=14 ∨ (columnSum f U) 9=15 ∨ (columnSum f U) 9=16 ∨ (columnSum f U) 9=17 ∨ (columnSum f U) 9=18)) ∧ ((columnSum f U) 9≤8 →
      (columnSum k K) (9+1)=4 ∧ (columnSum m N) 9=14 ∧ backCarry (columnSum m N) N 9=1 ∧
      (columnSum m N) (9+1)=9 ∧ carry (columnSum m N) (9+1)=1 ∧ carry (columnSum m N) (9+2)=1 ∧
      backCarry (columnSum m N) N (9+1)=0 ∧ backCarry (columnSum m N) N (9+2)=0 ∧
      (columnSum m N) (9+1)≠(columnSum k K) (9+1)+9*backCarry (columnSum m N) N (9+1)) ∧
    ((columnSum f U) 9=6 →
      (columnSum j J) (9+1)=9 ∧ (columnSum c C) (9+1)=9 ∧ (columnSum b B) (9+1)=18 ∧
      (columnSum f U) (9+1)=16+backCarry (columnSum b B) (N+1) (9+2) ∧
      ((columnSum f U) (9+1)=16 ∨ (columnSum f U) (9+1)=17) ∧
      carry (columnSum k K) (9+2)=0 ∧ carry (columnSum j J) (9+2)=1 ∧
      carry (columnSum c C) (9+2)=0 ∧ carry (columnSum b B) (9+2)=1 ∧
      backCarry (columnSum k K) (N+1) (9+2)=1 ∧
      backCarry (columnSum j J) (N+1) (9+2)=0 ∧ backCarry (columnSum c C) (N+1) (9+2)=0)) ∧ ((columnSum f U) 9≤8 →
      (columnSum j J) (9+1)=9 ∧ carry (columnSum k K) (9+2)=0 ∧ carry (columnSum j J) (9+2)=1 ∧
      backCarry (columnSum k K) (N+1) (9+2)=1) ∧
    ((columnSum f U) 9=7 →
      ((columnSum c C) (9+1)=9 ∧ (columnSum b B) (9+1)=9 ∧ (columnSum f U) (9+1)=18 ∧
        carry (columnSum c C) (9+2)=0 ∧ carry (columnSum b B) (9+2)=0 ∧
        backCarry (columnSum j J) (N+1) (9+2)=0 ∧ backCarry (columnSum c C) (N+1) (9+2)=1 ∧
        backCarry (columnSum b B) (N+1) (9+2)=0) ∨
      ((columnSum c C) (9+1)=10 ∧ (columnSum b B) (9+1)=backCarry (columnSum c C) (N+1) (9+2) ∧
        (columnSum f U) (9+1)=2*backCarry (columnSum c C) (N+1) (9+2)+backCarry (columnSum b B) (N+1) (9+2) ∧
        (columnSum f U) (9+1)≤3 ∧ carry (columnSum c C) (9+2)=1 ∧ carry (columnSum b B) (9+2)=0 ∧
        backCarry (columnSum j J) (N+1) (9+2)=1)) ∧
    ((columnSum f U) 9=8 →
      (columnSum c C) (9+1)=9 ∧ (columnSum b B) (9+1)=9 ∧ (columnSum f U) (9+1)=9 ∧
      carry (columnSum c C) (9+2)=0 ∧ carry (columnSum b B) (9+2)=0 ∧
      backCarry (columnSum j J) (N+1) (9+2)=0 ∧ backCarry (columnSum c C) (N+1) (9+2)=1 ∧
      backCarry (columnSum b B) (N+1) (9+2)=1)) ∧
    ((columnSum f U) 9=7 →
      (columnSum c C) (9+1)=9 ∧ (columnSum b B) (9+1)=9 ∧ (columnSum f U) (9+1)=18 ∧
      carry (columnSum c C) (9+2)=0 ∧ carry (columnSum b B) (9+2)=0 ∧
      backCarry (columnSum j J) (N+1) (9+2)=0 ∧
      backCarry (columnSum c C) (N+1) (9+2)=1 ∧
      backCarry (columnSum b B) (N+1) (9+2)=0)) ∧
    ((columnSum f U) 9=7 →
      ((2≤(columnSum f U) (9+2) ∧ (columnSum f U) (9+2)≤5) ∨ (11≤(columnSum f U) (9+2) ∧ (columnSum f U) (9+2)≤14)) →
      ((columnSum m N) (9+2)=2 ∨ (columnSum m N) (9+2)=3) ∧ (columnSum k K) (9+2)=(columnSum m N) (9+2)+10 ∧
      4≤(columnSum j J) (9+2) ∧ (columnSum j J) (9+2)≤6 ∧ 10≤(columnSum c C) (9+2) ∧ (columnSum c C) (9+2)≤13 ∧ 1≤(columnSum b B) (9+2) ∧ (columnSum b B) (9+2)≤7 ∧
      carry (columnSum m N) ((9+2)+1)=0 ∧ carry (columnSum k K) ((9+2)+1)=1 ∧
      carry (columnSum j J) ((9+2)+1)=0 ∧ carry (columnSum c C) ((9+2)+1)=1 ∧ carry (columnSum b B) ((9+2)+1)=0 ∧
      (columnSum j J) (9+2)=2*(columnSum m N) (9+2)+backCarry (columnSum k K) (N+1) ((9+2)+1) ∧
      (columnSum c C) (9+2)=2*(columnSum j J) (9+2)+1+backCarry (columnSum j J) (N+1) ((9+2)+1) ∧
      (columnSum b B) (9+2)+20=2*(columnSum c C) (9+2)+backCarry (columnSum c C) (N+1) ((9+2)+1) ∧
      (columnSum f U) (9+2)=2*(columnSum b B) (9+2)+backCarry (columnSum b B) (N+1) ((9+2)+1) ∧
      ((columnSum m N) (9+2)=2 → (columnSum f U) (9+2)≤5 ∨ (columnSum f U) (9+2)=11) ∧
      ((columnSum m N) (9+2)=3 → 12≤(columnSum f U) (9+2) ∧ (columnSum f U) (9+2)≤14))) ∧
    ((columnSum f U) 9=7 → ((2≤(columnSum f U) (9+2) ∧ (columnSum f U) (9+2)≤5) ∨ (11≤(columnSum f U) (9+2) ∧ (columnSum f U) (9+2)≤14)) →
    ((columnSum m N) (9+2)=2 ∧ (columnSum f U) (9+2)≤5) ∨
    ((columnSum m N) (9+2)=3 ∧ (columnSum f U) (9+2)=14 ∧ (columnSum m N) ((9+2)+1)=0 ∧ carry (columnSum m N) ((9+2)+2)=0 ∧
      backCarry (columnSum m N) N ((9+2)+1)=0 ∧
      (columnSum k K) ((9+2)+1)=3 ∧ (columnSum j J) ((9+2)+1)=7 ∧ (columnSum c C) ((9+2)+1)=14 ∧ (columnSum b B) ((9+2)+1)=9 ∧ (columnSum f U) ((9+2)+1)=18 ∧
      backCarry (columnSum k K) (N+1) ((9+2)+2)=0 ∧ backCarry (columnSum j J) (N+1) ((9+2)+2)=0 ∧
      backCarry (columnSum c C) (N+1) ((9+2)+2)=0 ∧ backCarry (columnSum b B) (N+1) ((9+2)+2)=0))) ∧
    columnSum f U 10=18 ∧ columnSum m N 11=2 ∧
    (columnSum f U 11=3 ∨ columnSum f U 11=4))) ∧
    (columnSum f U 7=17 → columnSum f U 9=0 →
    (let nextF := columnSum f U
    let nextA := nextColumns nextF U
    let nextE := nextColumns nextA (U+1)
    let nextD := nextColumns nextE (U+2)
    13≤U ∧
    (nextF 11=0 ∨ nextF 11=1 ∨ nextF 11=9) ∧
    (nextF 11=0 →
      nextA 10=9 ∧ nextE 10=10 ∧ nextA 11=9 ∧ nextE 11=9 ∧
      nextD 11=backCarry nextE (U+2) 11 ∧
      backCarry nextF U 10=0 ∧ backCarry nextA (U+1) 10=1 ∧
      backCarry nextA (U+1) 11=1) ∧
    (nextF 11=1 →
      nextA 10=9 ∧ nextE 10=10 ∧ nextA 11=10 ∧ nextE 11=0 ∧ nextD 11=1 ∧
      backCarry nextF U 10=0 ∧ backCarry nextA (U+1) 10=1 ∧
      backCarry nextA (U+1) 11=1) ∧
    (nextF 11=9 →
      nextA 10=10 ∧ nextE 10=1 ∧ nextA 11=9 ∧ nextE 11=0 ∧ nextD 11=1 ∧
      backCarry nextF U 10=1 ∧ backCarry nextA (U+1) 10=1 ∧
      backCarry nextA (U+1) 11=0)) ∧
    ((columnSum f U) (9+1)=9 ∧ ((columnSum f U) (9+2)=1 ∨ (columnSum f U) (9+2)=9) ∧
    (((columnSum k K) 9=13 ∧ (columnSum f U) (9+2)=1 ∧
      (columnSum k K) (9+2)=9 ∧ (columnSum j J) (9+2)=9 ∧ (columnSum c C) (9+2)=9 ∧ (columnSum b B) (9+2)=0 ∧
      ((columnSum m N) (9+2)=8 ∨ (columnSum m N) (9+2)=17) ∧
      carry (columnSum k K) (9+2)=0 ∧ carry (columnSum j J) (9+2)=1 ∧ carry (columnSum c C) (9+2)=1 ∧ carry (columnSum b B) (9+2)=1 ∧
      backCarry (columnSum k K) (N+1) (9+3)=1 ∧ backCarry (columnSum j J) (N+1) (9+3)=0 ∧
      backCarry (columnSum c C) (N+1) (9+3)=1 ∧ backCarry (columnSum b B) (N+1) (9+3)=0) ∨
     ((columnSum k K) 9=14 ∧ (columnSum f U) (9+2)=9 ∧
      carry (columnSum k K) (9+2)=1 ∧ carry (columnSum j J) (9+2)=0 ∧ carry (columnSum c C) (9+2)=1 ∧ carry (columnSum b B) (9+2)=1 ∧
      (((columnSum k K) (9+2)=9 ∧ (columnSum j J) (9+2)=0 ∧ (columnSum c C) (9+2)=1 ∧ (columnSum b B) (9+2)=4 ∧
        ((columnSum m N) (9+2)=4 ∨ (columnSum m N) (9+2)=13) ∧
        backCarry (columnSum k K) (N+1) (9+3)=1 ∧ backCarry (columnSum j J) (N+1) (9+3)=1 ∧
        backCarry (columnSum c C) (N+1) (9+3)=1 ∧ backCarry (columnSum b B) (N+1) (9+3)=0) ∨
       ((columnSum k K) (9+2)=10 ∧ (columnSum j J) (9+2)=2 ∧ (columnSum c C) (9+2)=4 ∧ (columnSum b B) (9+2)=9 ∧
        ((columnSum m N) (9+2)=5 ∨ (columnSum m N) (9+2)=14) ∧
        backCarry (columnSum k K) (N+1) (9+3)=1 ∧ backCarry (columnSum j J) (N+1) (9+3)=0 ∧
        backCarry (columnSum c C) (N+1) (9+3)=0 ∧ backCarry (columnSum b B) (N+1) (9+3)=0) ∨
       ((columnSum k K) (9+2)=11 ∧ (columnSum j J) (9+2)=4 ∧ (columnSum c C) (9+2)=9 ∧ (columnSum b B) (9+2)=9 ∧
        ((columnSum m N) (9+2)=6 ∨ (columnSum m N) (9+2)=15) ∧
        backCarry (columnSum k K) (N+1) (9+3)=1 ∧ backCarry (columnSum j J) (N+1) (9+3)=1 ∧
        backCarry (columnSum c C) (N+1) (9+3)=0 ∧ backCarry (columnSum b B) (N+1) (9+3)=0))))))) ∧ (columnSum f U 7=11 → columnSum f U 8=18 →
    matchedStop=7 ∧ ((((columnSum m N) 9=0 ∧ carry (columnSum m N) 10=0 ∧ backCarry (columnSum m N) N 9=0) ∨
     ((columnSum m N) 9=9 ∧ carry (columnSum m N) 10=1 ∧ backCarry (columnSum m N) N 9=1)) ∧
    carry (columnSum k K) 10=0 ∧ carry (columnSum j J) 10=1 ∧ carry (columnSum c C) 10=0 ∧ carry (columnSum b B) 10=1 ∧
    backCarry (columnSum k K) (N+1) 10=1 ∧ backCarry (columnSum j J) (N+1) 10=0 ∧
    backCarry (columnSum c C) (N+1) 10=0 ∧
    (((columnSum k K) 10=9 ∧ (columnSum j J) 10=9 ∧ (columnSum c C) 10=9 ∧ (columnSum b B) 10=18 ∧
      (columnSum f U) 9=18 ∧ (columnSum f U) 10=17+backCarry (columnSum b B) (N+1) 11 ∧
      ((columnSum f U) 10=17 ∨ (columnSum f U) 10=18) ∧ ((columnSum m N) 10=9 ∨ (columnSum m N) 10=18) ∧
      carry (columnSum k K) 11=0 ∧ carry (columnSum j J) 11=1 ∧ carry (columnSum c C) 11=0 ∧ carry (columnSum b B) 11=1 ∧
      backCarry (columnSum k K) (N+1) 11=1 ∧ backCarry (columnSum j J) (N+1) 11=0 ∧
      backCarry (columnSum c C) (N+1) 11=0) ∨
     ((columnSum k K) 10=10 ∧ (columnSum j J) 10=0 ∧ ((columnSum c C) 10=1 ∨ (columnSum c C) 10=2) ∧
      2≤(columnSum b B) 10 ∧ (columnSum b B) 10≤5 ∧ (columnSum f U) 9=17 ∧
      (columnSum f U) 10=2*(columnSum b B) 10+1+backCarry (columnSum b B) (N+1) 11 ∧
      5≤(columnSum f U) 10 ∧ (columnSum f U) 10≤12 ∧ (columnSum m N) 9=0 ∧ (columnSum m N) 10=9 ∧
      carry (columnSum m N) 10=0 ∧ backCarry (columnSum m N) N 10=1 ∧ carry (columnSum m N) 11=0 ∧
      backCarry (columnSum m N) N 11=1 ∧ backCarry (columnSum k K) (N+1) 11=0))))) ∧ (columnSum f U 7=17 → columnSum f U 9=0 →
    (let futureF := columnSum f U
    let futureWidth := U+3
    let futureA := nextColumns futureF U
    let futureE := nextColumns futureA (U+1)
    let futureD := nextColumns futureE (U+2)
    let futureU := nextColumns futureD futureWidth
    let futureR := nextColumns futureU futureWidth
    let futureQ := nextColumns futureR futureWidth
    let futureS := nextColumns futureQ futureWidth
    let futureV := nextColumns futureS (futureWidth+1)
    13≤U ∧ iterPairs futureF U 7=(futureWidth+1,futureS) ∧ Admissible (futureWidth+1) futureS ∧
    carry futureS (futureWidth+1)=0 ∧ carry futureV (futureWidth+1)=0 ∧
    carry (nextColumns futureV (futureWidth+1)) (futureWidth+1)=0 ∧
    (futureD 10=9 ∧ futureD 11=1 ∧ futureS 9=15 ∧ futureS 10=16 ∧
    futureU 11=3 ∧ futureR 11=7 ∧ futureQ 11=15 ∧ futureS 11=14 ∧ futureV 11=9 ∧
    backCarry futureD futureWidth 12=0 ∧ backCarry futureU futureWidth 12=1 ∧ backCarry futureR futureWidth 12=0 ∧
    backCarry futureS (futureWidth+1) 12=0 ∧ backCarry futureV (futureWidth+1) 12=0 ∧
    backCarry futureS (futureWidth+1) 11=1 ∧ backCarry futureV (futureWidth+1) 11=0 ∧
    carry futureD 12=0 ∧ carry futureU 12=0 ∧ carry futureR 12=0 ∧
    carry futureQ 12=1 ∧ carry futureS 12=1 ∧ carry futureV 12=1) ∧
    (4≤futureD 12 ∧ futureD 12≤7 ∧ 9≤futureU 12 ∧ futureU 12≤14 ∧
    (futureD 12=4 → futureU 12=9 ∧ futureR 12=9 ∧
      backCarry futureD futureWidth 13=1 ∧ backCarry futureU futureWidth 13=1 ∧ backCarry futureR futureWidth 13=0) ∧
    (futureD 12=7 → futureU 12=14 ∧ backCarry futureD futureWidth 13=0)) ∧
    (3≤futureA 12 ∧ futureA 12≤6 ∧ futureA 12+1=futureD 12 ∧
    backCarry futureA (U+1) 12=0 ∧ carry futureA 13=0 ∧
    carry futureF 13=backCarry futureF U 12 ∧
    (futureF 11=1 →
      ((2≤futureF 12 ∧ futureF 12≤5) ∨ (11≤futureF 12 ∧ futureF 12≤14)) ∧
      futureF 12+2=futureD 12+9*backCarry futureF U 12 ∧
      futureE 12=futureD 12 ∧ backCarry futureE (U+2) 12=0 ∧ carry futureE 13=0) ∧
    (futureF 11=9 →
      13≤futureF 12 ∧ futureF 12≤16 ∧ futureF 12=futureD 12+9 ∧
      futureE 12=futureD 12+9 ∧ backCarry futureF U 12=1 ∧
      backCarry futureE (U+2) 12=1 ∧ carry futureE 13=1))))) ∧ (columnSum f U 7=17 → columnSum f U 9=0 →
    (let futureF := columnSum f U
    let futureWidth := U+3
    let futureA := nextColumns futureF U
    let futureE := nextColumns futureA (U+1)
    let futureD := nextColumns futureE (U+2)
    let futureU := nextColumns futureD futureWidth
    let futureR := nextColumns futureU futureWidth
    let futureQ := nextColumns futureR futureWidth
    let futureS := nextColumns futureQ futureWidth
    let futureV := nextColumns futureS (futureWidth+1)
    14≤U ∧ iterPairs futureF U 7=(futureWidth+1,futureS) ∧ Admissible (futureWidth+1) futureS ∧
    carry futureS (futureWidth+1)=0 ∧ carry futureV (futureWidth+1)=0 ∧
    carry (nextColumns futureV (futureWidth+1)) (futureWidth+1)=0 ∧
    ((futureD 10=9 ∧ futureD 11=1 ∧ futureS 9=15 ∧ futureS 10=16 ∧
     futureU 11=3 ∧ futureR 11=7 ∧ futureQ 11=15 ∧ futureS 11=14 ∧ futureV 11=9 ∧
    backCarry futureD futureWidth 12=0 ∧ backCarry futureU futureWidth 12=1 ∧ backCarry futureR futureWidth 12=0 ∧
    backCarry futureS (futureWidth+1) 12=0 ∧ backCarry futureV (futureWidth+1) 12=0 ∧
    backCarry futureS (futureWidth+1) 11=1 ∧ backCarry futureV (futureWidth+1) 11=0 ∧
    carry futureD 12=0 ∧ carry futureU 12=0 ∧ carry futureR 12=0 ∧
    carry futureQ 12=1 ∧ carry futureS 12=1 ∧ carry futureV 12=1) ∧
     (4≤futureD 12 ∧ futureD 12≤7 ∧ 9≤futureU 12 ∧ futureU 12≤14 ∧
    (futureD 12=4 → futureU 12=9 ∧ futureR 12=9 ∧
      backCarry futureD futureWidth 13=1 ∧ backCarry futureU futureWidth 13=1 ∧ backCarry futureR futureWidth 13=0) ∧
    (futureD 12=7 → futureU 12=14 ∧ backCarry futureD futureWidth 13=0)) ∧
     (3≤futureA 12 ∧ futureA 12≤6 ∧ futureA 12+1=futureD 12 ∧
    backCarry futureA (U+1) 12=0 ∧ carry futureA 13=0 ∧
    carry futureF 13=backCarry futureF U 12 ∧
    (futureF 11=1 →
      ((2≤futureF 12 ∧ futureF 12≤5) ∨ (11≤futureF 12 ∧ futureF 12≤14)) ∧
      futureF 12+2=futureD 12+9*backCarry futureF U 12 ∧
      futureE 12=futureD 12 ∧ backCarry futureE (U+2) 12=0 ∧ carry futureE 13=0) ∧
    (futureF 11=9 →
      13≤futureF 12 ∧ futureF 12≤16 ∧ futureF 12=futureD 12+9 ∧
      futureE 12=futureD 12+9 ∧ backCarry futureF U 12=1 ∧
      backCarry futureE (U+2) 12=1 ∧ carry futureE 13=1))) ∧
    (futureS 12=9 ∧ futureV 12=9 ∧
    backCarry futureS (futureWidth+1) 13=0 ∧ backCarry futureV (futureWidth+1) 13=0 ∧
    carry futureD 13=0 ∧ carry futureU 13=1 ∧ carry futureR 13=0 ∧
    carry futureS 13=1 ∧ carry futureV 13=1 ∧
    ((futureD 12=5 ∧ futureU 12=10 ∧ futureR 12=1 ∧ futureQ 12=3 ∧
      backCarry futureD futureWidth 13=0 ∧ backCarry futureU futureWidth 13=1 ∧ backCarry futureR futureWidth 13=1 ∧
      backCarry futureQ futureWidth 12=0 ∧ carry futureQ 13=0) ∨
     (futureD 12=6 ∧ futureU 12=13 ∧ futureR 12=6 ∧ futureQ 12=12 ∧
      backCarry futureD futureWidth 13=1 ∧ backCarry futureU futureWidth 13=0 ∧ backCarry futureR futureWidth 13=0 ∧
      backCarry futureQ futureWidth 12=1 ∧ carry futureQ 13=1))) ∧
    (futureF 11=1 → futureF 12=3 ∨ futureF 12=4 ∨ futureF 12=12 ∨ futureF 12=13) ∧
     (futureF 11=9 → futureF 12=14 ∨ futureF 12=15)) ∧
    (columnSum f U 11=9 →
      (columnSum f U 12=14 ∨ columnSum f U 12=15) ∧
      ((columnSum k K) 9=14 ∧
    (((columnSum k K) (9+2)=10 ∧
      ((columnSum k K) (9+3)=10 ∧ (columnSum j J) (9+3)=1 ∧ (columnSum c C) (9+3)=3 ∧
       (columnSum b B) (9+3)=6+backCarry (columnSum c C) (N+1) (9+4)) ∧
      (((columnSum m N) (9+3)=5 ∨ (columnSum m N) (9+3)=14) ∧
       carry (columnSum m N) (9+4)=backCarry (columnSum m N) N (9+3)) ∧
      (carry (columnSum k K) (9+3)=1 ∧ carry (columnSum j J) (9+3)=0 ∧
       carry (columnSum c C) (9+3)=0 ∧ carry (columnSum b B) (9+3)=1) ∧
      (carry (columnSum k K) (9+4)=1 ∧ carry (columnSum j J) (9+4)=0 ∧
       carry (columnSum c C) (9+4)=0 ∧ carry (columnSum b B) (9+4)=0 ∧
       backCarry (columnSum k K) (N+1) (9+4)=0 ∧ backCarry (columnSum j J) (N+1) (9+4)=1) ∧
      (columnSum f U) (9+3)=13+2*backCarry (columnSum c C) (N+1) (9+4)+backCarry (columnSum b B) (N+1) (9+4) ∧
      (((columnSum f U) (9+3)=14 ∨ (columnSum f U) (9+3)=15) →
       backCarry (columnSum c C) (N+1) (9+4)+backCarry (columnSum b B) (N+1) (9+4)=1)) ∨
     ((columnSum k K) (9+2)=11 ∧
      ((columnSum k K) (9+3)=15 ∧ (columnSum j J) (9+3)=11 ∧
       (columnSum c C) (9+3)=2+backCarry (columnSum j J) (N+1) (9+4) ∧
       (columnSum b B) (9+3)=6+backCarry (columnSum j J) (N+1) (9+4)) ∧
      (((columnSum m N) (9+3)=9 ∨ (columnSum m N) (9+3)=18) ∧
       ((columnSum m N) (9+3)=9 → (columnSum m N) (9+2)=6) ∧
       carry (columnSum m N) (9+4)=backCarry (columnSum m N) N (9+3)) ∧
      (carry (columnSum k K) (9+3)=1 ∧ carry (columnSum j J) (9+3)=0 ∧
       carry (columnSum c C) (9+3)=1 ∧ carry (columnSum b B) (9+3)=1) ∧
      (carry (columnSum k K) (9+4)=1 ∧ carry (columnSum j J) (9+4)=1 ∧
       carry (columnSum c C) (9+4)=0 ∧ carry (columnSum b B) (9+4)=0 ∧
       backCarry (columnSum k K) (N+1) (9+4)=0 ∧
       backCarry (columnSum j J) (N+1) (9+4)+backCarry (columnSum c C) (N+1) (9+4)=1) ∧
      (columnSum f U) (9+3)=13+2*backCarry (columnSum j J) (N+1) (9+4)+backCarry (columnSum b B) (N+1) (9+4) ∧
      (((columnSum f U) (9+3)=14 ∨ (columnSum f U) (9+3)=15) →
       backCarry (columnSum j J) (N+1) (9+4)+backCarry (columnSum b B) (N+1) (9+4)=1))))))) ∧ (columnSum f U 7=17 → columnSum f U 9=0 →
    columnSum f U 11=9 →
    (let futureF := columnSum f U
    let futureWidth := U+3
    let futureA := nextColumns futureF U
    let futureE := nextColumns futureA (U+1)
    let futureD := nextColumns futureE (U+2)
    let futureU := nextColumns futureD futureWidth
    let futureR := nextColumns futureU futureWidth
    let futureQ := nextColumns futureR futureWidth
    let futureS := nextColumns futureQ futureWidth
    let futureV := nextColumns futureS (futureWidth+1)
    14≤U ∧ iterPairs futureF U 7=(futureWidth+1,futureS) ∧ Admissible (futureWidth+1) futureS ∧
    carry futureS (futureWidth+1)=0 ∧ carry futureV (futureWidth+1)=0 ∧
    carry (nextColumns futureV (futureWidth+1)) (futureWidth+1)=0 ∧
    (14≤U ∧ ((futureD 10=9 ∧ futureD 11=1 ∧ futureS 9=15 ∧ futureS 10=16 ∧
     futureU 11=3 ∧ futureR 11=7 ∧ futureQ 11=15 ∧ futureS 11=14 ∧ futureV 11=9 ∧
    backCarry futureD futureWidth 12=0 ∧ backCarry futureU futureWidth 12=1 ∧ backCarry futureR futureWidth 12=0 ∧
    backCarry futureS (futureWidth+1) 12=0 ∧ backCarry futureV (futureWidth+1) 12=0 ∧
    backCarry futureS (futureWidth+1) 11=1 ∧ backCarry futureV (futureWidth+1) 11=0 ∧
    carry futureD 12=0 ∧ carry futureU 12=0 ∧ carry futureR 12=0 ∧
    carry futureQ 12=1 ∧ carry futureS 12=1 ∧ carry futureV 12=1) ∧
     (4≤futureD 12 ∧ futureD 12≤7 ∧ 9≤futureU 12 ∧ futureU 12≤14 ∧
    (futureD 12=4 → futureU 12=9 ∧ futureR 12=9 ∧
      backCarry futureD futureWidth 13=1 ∧ backCarry futureU futureWidth 13=1 ∧ backCarry futureR futureWidth 13=0) ∧
    (futureD 12=7 → futureU 12=14 ∧ backCarry futureD futureWidth 13=0)) ∧
     (3≤futureA 12 ∧ futureA 12≤6 ∧ futureA 12+1=futureD 12 ∧
    backCarry futureA (U+1) 12=0 ∧ carry futureA 13=0 ∧
    carry futureF 13=backCarry futureF U 12 ∧
    (futureF 11=1 →
      ((2≤futureF 12 ∧ futureF 12≤5) ∨ (11≤futureF 12 ∧ futureF 12≤14)) ∧
      futureF 12+2=futureD 12+9*backCarry futureF U 12 ∧
      futureE 12=futureD 12 ∧ backCarry futureE (U+2) 12=0 ∧ carry futureE 13=0) ∧
    (futureF 11=9 →
      13≤futureF 12 ∧ futureF 12≤16 ∧ futureF 12=futureD 12+9 ∧
      futureE 12=futureD 12+9 ∧ backCarry futureF U 12=1 ∧
      backCarry futureE (U+2) 12=1 ∧ carry futureE 13=1))) ∧
     (futureS 12=9 ∧ futureV 12=9 ∧
    backCarry futureS (futureWidth+1) 13=0 ∧ backCarry futureV (futureWidth+1) 13=0 ∧
    carry futureD 13=0 ∧ carry futureU 13=1 ∧ carry futureR 13=0 ∧
    carry futureS 13=1 ∧ carry futureV 13=1 ∧
    ((futureD 12=5 ∧ futureU 12=10 ∧ futureR 12=1 ∧ futureQ 12=3 ∧
      backCarry futureD futureWidth 13=0 ∧ backCarry futureU futureWidth 13=1 ∧ backCarry futureR futureWidth 13=1 ∧
      backCarry futureQ futureWidth 12=0 ∧ carry futureQ 13=0) ∨
     (futureD 12=6 ∧ futureU 12=13 ∧ futureR 12=6 ∧ futureQ 12=12 ∧
      backCarry futureD futureWidth 13=1 ∧ backCarry futureU futureWidth 13=0 ∧ backCarry futureR futureWidth 13=0 ∧
      backCarry futureQ futureWidth 12=1 ∧ carry futureQ 13=1))) ∧
     (futureF 11=1 → futureF 12=3 ∨ futureF 12=4 ∨ futureF 12=12 ∨ futureF 12=13) ∧
     (futureF 11=9 → futureF 12=14 ∨ futureF 12=15)) ∧
    (futureV 13=9 ∧ (futureS 13=4 ∨ futureS 13=9) ∧
    backCarry futureS (futureWidth+1) 14=0 ∧ backCarry futureV (futureWidth+1) 14=0 ∧
    carry futureV 14=1 ∧
    (futureQ 12=3 → 7≤futureD 13 ∧ futureD 13≤9 ∧
      ((futureD 13=7 ∧ futureU 13=14 ∧ futureR 13=10 ∧ futureQ 13=1 ∧ futureS 13=4 ∧ backCarry futureD futureWidth 14=0 ∧ backCarry futureU futureWidth 14=1 ∧ backCarry futureR futureWidth 14=1 ∧ backCarry futureQ futureWidth 13=0 ∧ carry futureD 14=0 ∧ carry futureU 14=1 ∧ carry futureR 14=1 ∧ carry futureQ 14=0 ∧ carry futureS 14=0) ∨
       (futureD 13=8 ∧ futureU 13=16 ∧ futureR 13=13 ∧ futureQ 13=6 ∧ futureS 13=9 ∧ backCarry futureD futureWidth 14=0 ∧ backCarry futureU futureWidth 14=0 ∧ backCarry futureR futureWidth 14=0 ∧ backCarry futureQ futureWidth 13=0 ∧ carry futureD 14=0 ∧ carry futureU 14=1 ∧ carry futureR 14=1 ∧ carry futureQ 14=0 ∧ carry futureS 14=1) ∨
       (futureD 13=8 ∧ futureU 13=17 ∧ futureR 13=15 ∧ futureQ 13=10 ∧ futureS 13=4 ∧ backCarry futureD futureWidth 14=1 ∧ backCarry futureU futureWidth 14=0 ∧ backCarry futureR futureWidth 14=0 ∧ backCarry futureQ futureWidth 13=1 ∧ carry futureD 14=0 ∧ carry futureU 14=1 ∧ carry futureR 14=1 ∧ carry futureQ 14=1 ∧ carry futureS 14=0) ∨
       (futureD 13=9 ∧ futureU 13=18 ∧ futureR 13=17 ∧ futureQ 13=15 ∧ futureS 13=9 ∧ backCarry futureD futureWidth 14=0 ∧ backCarry futureU futureWidth 14=0 ∧ backCarry futureR futureWidth 14=1 ∧ backCarry futureQ futureWidth 13=1 ∧ carry futureD 14=0 ∧ carry futureU 14=1 ∧ carry futureR 14=1 ∧ carry futureQ 14=1 ∧ carry futureS 14=1))) ∧
    (futureQ 12=12 → 10≤futureD 13 ∧ futureD 13≤11 ∧
      ((futureD 13=10 ∧ futureU 13=1 ∧ futureR 13=3 ∧ futureQ 13=6 ∧ futureS 13=9 ∧ backCarry futureD futureWidth 14=1 ∧ backCarry futureU futureWidth 14=0 ∧ backCarry futureR futureWidth 14=0 ∧ backCarry futureQ futureWidth 13=0 ∧ carry futureD 14=1 ∧ carry futureU 14=0 ∧ carry futureR 14=0 ∧ carry futureQ 14=0 ∧ carry futureS 14=1) ∨
       (futureD 13=11 ∧ futureU 13=2 ∧ futureR 13=5 ∧ futureQ 13=10 ∧ futureS 13=4 ∧ backCarry futureD futureWidth 14=0 ∧ backCarry futureU futureWidth 14=0 ∧ backCarry futureR futureWidth 14=0 ∧ backCarry futureQ futureWidth 13=1 ∧ carry futureD 14=1 ∧ carry futureU 14=0 ∧ carry futureR 14=0 ∧ carry futureQ 14=1 ∧ carry futureS 14=0) ∨
       (futureD 13=11 ∧ futureU 13=3 ∧ futureR 13=7 ∧ futureQ 13=15 ∧ futureS 13=9 ∧ backCarry futureD futureWidth 14=1 ∧ backCarry futureU futureWidth 14=0 ∧ backCarry futureR futureWidth 14=1 ∧ backCarry futureQ futureWidth 13=1 ∧ carry futureD 14=1 ∧ carry futureU 14=0 ∧ carry futureR 14=0 ∧ carry futureQ 14=1 ∧ carry futureS 14=1)))) ∧
    (7≤futureA 13 ∧ futureA 13≤9 ∧ 11≤futureE 13 ∧ futureE 13≤14 ∧
    backCarry futureA (U+1) 13=0 ∧ backCarry futureE (U+2) 13=1 ∧
    carry futureA 14=0 ∧ carry futureE 14=1 ∧
    carry futureF 14=backCarry futureF U 13 ∧
    (futureF 12=14 →
      (futureF 13=2 ∨ futureF 13=3 ∨ futureF 13=4 ∨
       futureF 13=11 ∨ futureF 13=12 ∨ futureF 13=13) ∧
      futureA 13=futureD 13 ∧ futureE 13=futureD 13+4 ∧
      futureF 13+5=futureD 13+9*backCarry futureF U 13) ∧
    (futureF 12=15 →
      (futureF 13=2 ∨ futureF 13=3 ∨ futureF 13=11 ∨ futureF 13=12) ∧
      futureA 13+2=futureD 13 ∧ futureE 13=futureD 13+3 ∧
      futureF 13+8=futureD 13+9*backCarry futureF U 13))) ∧
    ((columnSum k K) (9+2)=10 ∨
    ((columnSum k K) (9+2)=11 ∧ (columnSum f U) (9+3)=15 ∧
      (columnSum k K) (9+4)=9 ∧ (columnSum j J) (9+4)=9 ∧ (columnSum c C) (9+4)=0 ∧ (columnSum b B) (9+4)=1 ∧
      ((columnSum f U) (9+4)=2 ∨ (columnSum f U) (9+4)=3) ∧
      (columnSum f U) (9+4)=2+backCarry (columnSum b B) (N+1) (9+5) ∧
      ((columnSum m N) (9+4)=0 ∨ (columnSum m N) (9+4)=9) ∧
      carry (columnSum m N) (9+5)=backCarry (columnSum m N) N (9+4) ∧
      ((columnSum m N) (9+4)=9 → (columnSum m N) (9+3)=18 ∧ backCarry (columnSum m N) N (9+5)=1) ∧
      carry (columnSum k K) (9+5)=1 ∧ carry (columnSum j J) (9+5)=1 ∧
      carry (columnSum c C) (9+5)=0 ∧ carry (columnSum b B) (9+5)=0 ∧
      backCarry (columnSum k K) (N+1) (9+5)=0 ∧
      backCarry (columnSum j J) (N+1) (9+5)=1 ∧
      backCarry (columnSum c C) (N+1) (9+5)=1)) ∧
    (columnSum f U 12=14 → columnSum k K 11=10))) ∧ (columnSum f U 7=17 → columnSum f U 9=0 →
    columnSum f U 11=1 →
    (let futureF := columnSum f U
    let futureWidth := U+3
    let futureA := nextColumns futureF U
    let futureE := nextColumns futureA (U+1)
    let futureD := nextColumns futureE (U+2)
    let futureU := nextColumns futureD futureWidth
    let futureR := nextColumns futureU futureWidth
    let futureQ := nextColumns futureR futureWidth
    let futureS := nextColumns futureQ futureWidth
    let futureV := nextColumns futureS (futureWidth+1)
    14≤U ∧ iterPairs futureF U 7=(futureWidth+1,futureS) ∧ Admissible (futureWidth+1) futureS ∧
    carry futureS (futureWidth+1)=0 ∧ carry futureV (futureWidth+1)=0 ∧
    carry (nextColumns futureV (futureWidth+1)) (futureWidth+1)=0 ∧
    (14≤U ∧ ((futureD 10=9 ∧ futureD 11=1 ∧ futureS 9=15 ∧ futureS 10=16 ∧
     futureU 11=3 ∧ futureR 11=7 ∧ futureQ 11=15 ∧ futureS 11=14 ∧ futureV 11=9 ∧
    backCarry futureD futureWidth 12=0 ∧ backCarry futureU futureWidth 12=1 ∧ backCarry futureR futureWidth 12=0 ∧
    backCarry futureS (futureWidth+1) 12=0 ∧ backCarry futureV (futureWidth+1) 12=0 ∧
    backCarry futureS (futureWidth+1) 11=1 ∧ backCarry futureV (futureWidth+1) 11=0 ∧
    carry futureD 12=0 ∧ carry futureU 12=0 ∧ carry futureR 12=0 ∧
    carry futureQ 12=1 ∧ carry futureS 12=1 ∧ carry futureV 12=1) ∧
     (4≤futureD 12 ∧ futureD 12≤7 ∧ 9≤futureU 12 ∧ futureU 12≤14 ∧
    (futureD 12=4 → futureU 12=9 ∧ futureR 12=9 ∧
      backCarry futureD futureWidth 13=1 ∧ backCarry futureU futureWidth 13=1 ∧ backCarry futureR futureWidth 13=0) ∧
    (futureD 12=7 → futureU 12=14 ∧ backCarry futureD futureWidth 13=0)) ∧
     (3≤futureA 12 ∧ futureA 12≤6 ∧ futureA 12+1=futureD 12 ∧
    backCarry futureA (U+1) 12=0 ∧ carry futureA 13=0 ∧
    carry futureF 13=backCarry futureF U 12 ∧
    (futureF 11=1 →
      ((2≤futureF 12 ∧ futureF 12≤5) ∨ (11≤futureF 12 ∧ futureF 12≤14)) ∧
      futureF 12+2=futureD 12+9*backCarry futureF U 12 ∧
      futureE 12=futureD 12 ∧ backCarry futureE (U+2) 12=0 ∧ carry futureE 13=0) ∧
    (futureF 11=9 →
      13≤futureF 12 ∧ futureF 12≤16 ∧ futureF 12=futureD 12+9 ∧
      futureE 12=futureD 12+9 ∧ backCarry futureF U 12=1 ∧
      backCarry futureE (U+2) 12=1 ∧ carry futureE 13=1))) ∧
     (futureS 12=9 ∧ futureV 12=9 ∧
    backCarry futureS (futureWidth+1) 13=0 ∧ backCarry futureV (futureWidth+1) 13=0 ∧
    carry futureD 13=0 ∧ carry futureU 13=1 ∧ carry futureR 13=0 ∧
    carry futureS 13=1 ∧ carry futureV 13=1 ∧
    ((futureD 12=5 ∧ futureU 12=10 ∧ futureR 12=1 ∧ futureQ 12=3 ∧
      backCarry futureD futureWidth 13=0 ∧ backCarry futureU futureWidth 13=1 ∧ backCarry futureR futureWidth 13=1 ∧
      backCarry futureQ futureWidth 12=0 ∧ carry futureQ 13=0) ∨
     (futureD 12=6 ∧ futureU 12=13 ∧ futureR 12=6 ∧ futureQ 12=12 ∧
      backCarry futureD futureWidth 13=1 ∧ backCarry futureU futureWidth 13=0 ∧ backCarry futureR futureWidth 13=0 ∧
      backCarry futureQ futureWidth 12=1 ∧ carry futureQ 13=1))) ∧
     (futureF 11=1 → futureF 12=3 ∨ futureF 12=4 ∨ futureF 12=12 ∨ futureF 12=13) ∧
     (futureF 11=9 → futureF 12=14 ∨ futureF 12=15)) ∧
    (futureV 13=9 ∧ (futureS 13=4 ∨ futureS 13=9) ∧
    backCarry futureS (futureWidth+1) 14=0 ∧ backCarry futureV (futureWidth+1) 14=0 ∧
    carry futureV 14=1 ∧
    (futureQ 12=3 → 7≤futureD 13 ∧ futureD 13≤9 ∧
      ((futureD 13=7 ∧ futureU 13=14 ∧ futureR 13=10 ∧ futureQ 13=1 ∧ futureS 13=4 ∧ backCarry futureD futureWidth 14=0 ∧ backCarry futureU futureWidth 14=1 ∧ backCarry futureR futureWidth 14=1 ∧ backCarry futureQ futureWidth 13=0 ∧ carry futureD 14=0 ∧ carry futureU 14=1 ∧ carry futureR 14=1 ∧ carry futureQ 14=0 ∧ carry futureS 14=0) ∨
       (futureD 13=8 ∧ futureU 13=16 ∧ futureR 13=13 ∧ futureQ 13=6 ∧ futureS 13=9 ∧ backCarry futureD futureWidth 14=0 ∧ backCarry futureU futureWidth 14=0 ∧ backCarry futureR futureWidth 14=0 ∧ backCarry futureQ futureWidth 13=0 ∧ carry futureD 14=0 ∧ carry futureU 14=1 ∧ carry futureR 14=1 ∧ carry futureQ 14=0 ∧ carry futureS 14=1) ∨
       (futureD 13=8 ∧ futureU 13=17 ∧ futureR 13=15 ∧ futureQ 13=10 ∧ futureS 13=4 ∧ backCarry futureD futureWidth 14=1 ∧ backCarry futureU futureWidth 14=0 ∧ backCarry futureR futureWidth 14=0 ∧ backCarry futureQ futureWidth 13=1 ∧ carry futureD 14=0 ∧ carry futureU 14=1 ∧ carry futureR 14=1 ∧ carry futureQ 14=1 ∧ carry futureS 14=0) ∨
       (futureD 13=9 ∧ futureU 13=18 ∧ futureR 13=17 ∧ futureQ 13=15 ∧ futureS 13=9 ∧ backCarry futureD futureWidth 14=0 ∧ backCarry futureU futureWidth 14=0 ∧ backCarry futureR futureWidth 14=1 ∧ backCarry futureQ futureWidth 13=1 ∧ carry futureD 14=0 ∧ carry futureU 14=1 ∧ carry futureR 14=1 ∧ carry futureQ 14=1 ∧ carry futureS 14=1))) ∧
    (futureQ 12=12 → 10≤futureD 13 ∧ futureD 13≤11 ∧
      ((futureD 13=10 ∧ futureU 13=1 ∧ futureR 13=3 ∧ futureQ 13=6 ∧ futureS 13=9 ∧ backCarry futureD futureWidth 14=1 ∧ backCarry futureU futureWidth 14=0 ∧ backCarry futureR futureWidth 14=0 ∧ backCarry futureQ futureWidth 13=0 ∧ carry futureD 14=1 ∧ carry futureU 14=0 ∧ carry futureR 14=0 ∧ carry futureQ 14=0 ∧ carry futureS 14=1) ∨
       (futureD 13=11 ∧ futureU 13=2 ∧ futureR 13=5 ∧ futureQ 13=10 ∧ futureS 13=4 ∧ backCarry futureD futureWidth 14=0 ∧ backCarry futureU futureWidth 14=0 ∧ backCarry futureR futureWidth 14=0 ∧ backCarry futureQ futureWidth 13=1 ∧ carry futureD 14=1 ∧ carry futureU 14=0 ∧ carry futureR 14=0 ∧ carry futureQ 14=1 ∧ carry futureS 14=0) ∨
       (futureD 13=11 ∧ futureU 13=3 ∧ futureR 13=7 ∧ futureQ 13=15 ∧ futureS 13=9 ∧ backCarry futureD futureWidth 14=1 ∧ backCarry futureU futureWidth 14=0 ∧ backCarry futureR futureWidth 14=1 ∧ backCarry futureQ futureWidth 13=1 ∧ carry futureD 14=1 ∧ carry futureU 14=0 ∧ carry futureR 14=0 ∧ carry futureQ 14=1 ∧ carry futureS 14=1)))) ∧
    (7≤futureA 13 ∧ futureA 13≤9 ∧ 11≤futureE 13 ∧ futureE 13≤14 ∧
    backCarry futureA (U+1) 13=0 ∧ backCarry futureE (U+2) 13=1 ∧
    carry futureA 14=0 ∧ carry futureE 14=1 ∧
    carry futureF 14=backCarry futureF U 13 ∧
    ((futureF 12=3 ∨ futureF 12=12) →
      (futureF 13=4 ∨ futureF 13=5 ∨ futureF 13=6 ∨
       futureF 13=13 ∨ futureF 13=14 ∨ futureF 13=15) ∧
      futureA 13=futureD 13 ∧ futureE 13=futureD 13+4 ∧
      futureF 13+3=futureD 13+9*backCarry futureF U 13) ∧
    ((futureF 12=4 ∨ futureF 12=13) →
      (futureF 13=4 ∨ futureF 13=5 ∨ futureF 13=13 ∨ futureF 13=14) ∧
      futureA 13+2=futureD 13 ∧ futureE 13=futureD 13+3 ∧
      futureF 13+6=futureD 13+9*backCarry futureF U 13))) ∧
    (((columnSum k K) (9+3)=12 ∧ ((columnSum m N) (9+3)=4 ∨ (columnSum m N) (9+3)=13) ∧
    (columnSum m N) (9+3)=4+9*backCarry (columnSum m N) N (9+3) ∧ carry (columnSum m N) (9+4)=backCarry (columnSum m N) N (9+3) ∧
    carry (columnSum k K) (9+4)=1 ∧ carry (columnSum j J) (9+4)=0 ∧ carry (columnSum c C) (9+4)=1 ∧ carry (columnSum b B) (9+4)=0 ∧
    backCarry (columnSum j J) (N+1) (9+4)=1 ∧
    (((columnSum f U) (9+3)=3 ∧ (columnSum j J) (9+3)=4 ∧ (columnSum c C) (9+3)=10 ∧ (columnSum b B) (9+3)=1 ∧
      backCarry (columnSum k K) (N+1) (9+4)=0 ∧ backCarry (columnSum c C) (N+1) (9+4)=0 ∧
      backCarry (columnSum b B) (N+1) (9+4)=1) ∨
     ((columnSum f U) (9+3)=4 ∧ (columnSum j J) (9+3)=4 ∧ (columnSum c C) (9+3)=10 ∧ (columnSum b B) (9+3)=2 ∧
      backCarry (columnSum k K) (N+1) (9+4)=0 ∧ backCarry (columnSum c C) (N+1) (9+4)=1 ∧
      backCarry (columnSum b B) (N+1) (9+4)=0) ∨
     ((columnSum f U) (9+3)=12 ∧ (columnSum j J) (9+3)=5 ∧ (columnSum c C) (9+3)=12 ∧ (columnSum b B) (9+3)=6 ∧
      backCarry (columnSum k K) (N+1) (9+4)=1 ∧ backCarry (columnSum c C) (N+1) (9+4)=1 ∧
      backCarry (columnSum b B) (N+1) (9+4)=0) ∨
     ((columnSum f U) (9+3)=13 ∧ (columnSum j J) (9+3)=5 ∧ (columnSum c C) (9+3)=12 ∧ (columnSum b B) (9+3)=6 ∧
      backCarry (columnSum k K) (N+1) (9+4)=1 ∧ backCarry (columnSum c C) (N+1) (9+4)=1 ∧
      backCarry (columnSum b B) (N+1) (9+4)=1))) ∧ ((columnSum f U) (9+3)=3 ∨ (columnSum f U) (9+3)=4)))) ∧
    (columnSum f U 7=17 → columnSum f U 9=0 →
    columnSum f U 11=9 → columnSum k K 11=10 →
    (carry (columnSum m N) (9+5)=backCarry (columnSum m N) N (9+4) ∧
    (columnSum m N) (9+4)+5=(columnSum k K) (9+4)+9*backCarry (columnSum m N) N (9+4) ∧
    ((columnSum m N) (9+4)=9 → (columnSum m N) (9+3)=14 ∧ backCarry (columnSum m N) N (9+5)=1) ∧
    (((columnSum f U) (9+3)=14 ∧ (carry (columnSum k K) (9+5)=0 ∧ carry (columnSum j J) (9+5)=1 ∧
        carry (columnSum c C) (9+5)=0 ∧ carry (columnSum b B) (9+5)=1) ∧
      (((columnSum k K) (9+4)=5 ∧
        (columnSum j J) (9+4)=12 ∧
        (columnSum c C) (9+4)=5 ∧
        (columnSum b B) (9+4)=11 ∧
        (columnSum f U) (9+4)=2+backCarry (columnSum b B) (N+1) (9+5) ∧
        backCarry (columnSum k K) (N+1) (9+5)=1 ∧
        backCarry (columnSum j J) (N+1) (9+5)=1 ∧
        backCarry (columnSum c C) (N+1) (9+5)=1) ∨
      ((columnSum k K) (9+4)=6 ∧
        (columnSum j J) (9+4)=13 ∧
        (columnSum c C) (9+4)=6 ∧
        (columnSum b B) (9+4)=12 ∧
        (columnSum f U) (9+4)=4 ∧
        backCarry (columnSum k K) (N+1) (9+5)=0 ∧
        backCarry (columnSum j J) (N+1) (9+5)=0 ∧
        backCarry (columnSum c C) (N+1) (9+5)=0 ∧
        backCarry (columnSum b B) (N+1) (9+5)=0) ∨
      ((columnSum k K) (9+4)=6 ∧
        (columnSum j J) (9+4)=13 ∧
        (columnSum c C) (9+4)=7 ∧
        (columnSum b B) (9+4)=15 ∧
        (columnSum f U) (9+4)=11 ∧
        backCarry (columnSum k K) (N+1) (9+5)=0 ∧
        backCarry (columnSum j J) (N+1) (9+5)=1 ∧
        backCarry (columnSum c C) (N+1) (9+5)=1 ∧
        backCarry (columnSum b B) (N+1) (9+5)=1) ∨
      ((columnSum k K) (9+4)=6 ∧
        (columnSum j J) (9+4)=14 ∧
        (columnSum c C) (9+4)=8 ∧
        (columnSum b B) (9+4)=16 ∧
        (columnSum f U) (9+4)=12+backCarry (columnSum b B) (N+1) (9+5) ∧
        backCarry (columnSum k K) (N+1) (9+5)=1 ∧
        backCarry (columnSum j J) (N+1) (9+5)=0 ∧
        backCarry (columnSum c C) (N+1) (9+5)=0))) ∨
    ((columnSum f U) (9+3)=15 ∧ (carry (columnSum k K) (9+5)=0 ∧ carry (columnSum j J) (9+5)=1 ∧
        carry (columnSum c C) (9+5)=1 ∧ carry (columnSum b B) (9+5)=0) ∧
      (((columnSum k K) (9+4)=7 ∧
        (columnSum j J) (9+4)=15 ∧
        (columnSum c C) (9+4)=10 ∧
        (columnSum b B) (9+4)=1 ∧
        (columnSum f U) (9+4)=2+backCarry (columnSum b B) (N+1) (9+5) ∧
        backCarry (columnSum k K) (N+1) (9+5)=0 ∧
        backCarry (columnSum j J) (N+1) (9+5)=0 ∧
        backCarry (columnSum c C) (N+1) (9+5)=1) ∨
      ((columnSum k K) (9+4)=7 ∧
        (columnSum j J) (9+4)=16 ∧
        (columnSum c C) (9+4)=12 ∧
        (columnSum b B) (9+4)=5 ∧
        (columnSum f U) (9+4)=11 ∧
        backCarry (columnSum k K) (N+1) (9+5)=1 ∧
        backCarry (columnSum j J) (N+1) (9+5)=0 ∧
        backCarry (columnSum c C) (N+1) (9+5)=1 ∧
        backCarry (columnSum b B) (N+1) (9+5)=1) ∨
      ((columnSum k K) (9+4)=7 ∧
        (columnSum j J) (9+4)=16 ∧
        (columnSum c C) (9+4)=13 ∧
        (columnSum b B) (9+4)=6 ∧
        (columnSum f U) (9+4)=12 ∧
        backCarry (columnSum k K) (N+1) (9+5)=1 ∧
        backCarry (columnSum j J) (N+1) (9+5)=1 ∧
        backCarry (columnSum c C) (N+1) (9+5)=0 ∧
        backCarry (columnSum b B) (N+1) (9+5)=0))))))) ∧
    (columnSum f U 7=17 → 15≤N ∧
    (columnSum f U 9=0 → columnSum f U 11=1 → columnSum f U 12=3 →
      columnSum f U 13=13 ∨ columnSum f U 13=14))) ∧
    (columnSum f U 7=17 → columnSum f U 9=0 →
    columnSum f U 11=9 → columnSum f U 12=14 →
    columnSum f U 13≠2 ∧ columnSum f U 13≠3 ∧
    (columnSum f U 13=4 ∨ columnSum f U 13=11 ∨ columnSum f U 13=12 ∨ columnSum f U 13=13))) ∧
    (columnSum f U 7=17 → columnSum f U 9=0 →
    columnSum f U 11=1 → columnSum f U 12=4 →
    columnSum f U 13≠13 ∧
    (columnSum f U 13=4 ∨ columnSum f U 13=5 ∨ columnSum f U 13=14))) ∧
    (columnSum f U 7=17 →
    16≤N ∧
    (columnSum f U 9=0 → columnSum f U 11=9 → columnSum f U 12=14 →
      columnSum f U 13≠4 ∧
      (columnSum f U 13=11 ∨ columnSum f U 13=12 ∨ columnSum f U 13=13)) ∧
    (columnSum f U 9=0 → columnSum f U 11=1 → columnSum f U 12=4 →
      columnSum f U 13=4 →
      columnSum f U 14≠2 ∧ columnSum f U 14≠4 ∧
      (columnSum f U 14=11 ∨ columnSum f U 14=13)))) ∧
    (columnSum f U 7=17 →
    (columnSum f U 9=0 →
      columnSum f U 11=9 →
      columnSum f U 12=15 →
      columnSum f U 13=12 →
      (((columnSum k K) (13+1)=9 ∧ (columnSum j J) (13+1)=9 ∧ (columnSum c C) (13+1)=0 ∧
    (columnSum b B) (13+1)=1+backCarry (columnSum c C) (N+1) (13+2) ∧
    (columnSum f U) (13+1)=2*(columnSum b B) (13+1)+backCarry (columnSum b B) (N+1) (13+2) ∧
    2≤(columnSum f U) (13+1) ∧ (columnSum f U) (13+1)≤5 ∧
    (carry (columnSum k K) (13+2)=0 ∧ carry (columnSum j J) (13+2)=1 ∧ carry (columnSum c C) (13+2)=0 ∧ carry (columnSum b B) (13+2)=0) ∧
    backCarry (columnSum k K) (N+1) (13+2)=1 ∧ backCarry (columnSum j J) (N+1) (13+2)=1) ∧
      (let fifteenF := columnSum f U
       let fifteenA := nextColumns fifteenF U
       let fifteenE := nextColumns fifteenA (U+1)
       let fifteenD := nextColumns fifteenE (U+2)
       fifteenA (13+1)=fifteenF (13+1)+3 ∧ fifteenE (13+1)=fifteenF (13+1)+12 ∧
    fifteenD (13+1)=fifteenF (13+1)+8 ∧ 10≤fifteenD (13+1) ∧ fifteenD (13+1)≤13 ∧
    backCarry fifteenF U (13+1)=0 ∧ backCarry fifteenA (U+1) (13+1)=0 ∧
    backCarry fifteenE (U+2) (13+1)=1 ∧
    carry fifteenF (13+2)=0 ∧ carry fifteenA (13+2)=0 ∧ carry fifteenE (13+2)=1 ∧
    ((fifteenD (13+1)=12 ∨ fifteenD (13+1)=13) → fifteenF (13+1)=4 ∨ fifteenF (13+1)=5))) ∧
      (let fifteenF := columnSum f U
       let fifteenA := nextColumns fifteenF U
       let fifteenE := nextColumns fifteenA (U+1)
       let fifteenD := nextColumns fifteenE (U+2)
       let fifteenU := nextColumns fifteenD (U+3)
       let fifteenR := nextColumns fifteenU (U+3)
       let fifteenQ := nextColumns fifteenR (U+3)
       let fifteenS := nextColumns fifteenQ (U+3)
       let fifteenV := nextColumns fifteenS ((U+3)+1)
       (fifteenS 14=9 ∧ fifteenV 14=9 ∧
    backCarry fifteenS ((U+3)+1) (14+1)=0 ∧ backCarry fifteenV ((U+3)+1) (14+1)=0 ∧
    carry fifteenD (14+1)=1 ∧ carry fifteenU (14+1)=0 ∧ carry fifteenR (14+1)=1 ∧
    carry fifteenS (14+1)=1 ∧ carry fifteenV (14+1)=1 ∧
    ((fifteenD 14=12 ∧ fifteenU 14=5 ∧ fifteenR 14=11 ∧ fifteenQ 14=3 ∧
      backCarry fifteenD (U+3) (14+1)=0 ∧ backCarry fifteenU (U+3) (14+1)=1 ∧ backCarry fifteenR (U+3) (14+1)=1 ∧
      backCarry fifteenQ (U+3) 14=0 ∧ carry fifteenQ (14+1)=0) ∨
     (fifteenD 14=13 ∧ fifteenU 14=8 ∧ fifteenR 14=16 ∧ fifteenQ 14=12 ∧
      backCarry fifteenD (U+3) (14+1)=1 ∧ backCarry fifteenU (U+3) (14+1)=0 ∧ backCarry fifteenR (U+3) (14+1)=0 ∧
      backCarry fifteenQ (U+3) 14=1 ∧ carry fifteenQ (14+1)=1))) ∧
       (columnSum f U 14=4 ∨ columnSum f U 14=5))) ∧
    (columnSum f U 9=0 → columnSum f U 11=1 → columnSum f U 12=4 →
      (columnSum f U 13=5 ∨ columnSum f U 13=14) →
      (columnSum f U 14=2 ∨ columnSum f U 14=3 ∨
       columnSum f U 14=11 ∨ columnSum f U 14=12)))) ∧
    (columnSum f U 7=17 → columnSum f U 9=0 →
    columnSum f U 11=9 → columnSum f U 12=15 → columnSum f U 13=12 →
    columnSum f U 14=4 ∧
    (14+2<N ∧ (columnSum m N) 14=7 ∧ (columnSum m N) (14+1)=9 ∧
    carry (columnSum m N) (14+1)=0 ∧ carry (columnSum m N) (14+2)=0 ∧
    backCarry (columnSum m N) N 14=0 ∧ backCarry (columnSum m N) N (14+1)=1 ∧ backCarry (columnSum m N) N (14+2)=1 ∧
    (columnSum k K) (14+1)=17 ∧ (columnSum j J) (14+1)=14 ∧ backCarry (columnSum k K) (N+1) (14+2)=0 ∧
    ((columnSum f U) 14=5 →
      (columnSum c C) (14+1)=9 ∧ (columnSum b B) (14+1)=9 ∧ (columnSum f U) (14+1)=9 ∧
      backCarry (columnSum j J) (N+1) (14+2)=0 ∧ backCarry (columnSum c C) (N+1) (14+2)=1 ∧
      backCarry (columnSum b B) (N+1) (14+2)=1) ∧
    ((columnSum f U) 14=4 →
      (((columnSum c C) (14+1)=9 ∧ (columnSum b B) (14+1)=9 ∧ (columnSum f U) (14+1)=18 ∧
        backCarry (columnSum j J) (N+1) (14+2)=0 ∧ backCarry (columnSum c C) (N+1) (14+2)=1 ∧
        backCarry (columnSum b B) (N+1) (14+2)=0) ∨
       ((columnSum c C) (14+1)=10 ∧ (columnSum b B) (14+1)=backCarry (columnSum c C) (N+1) (14+2) ∧
        (columnSum f U) (14+1)=2*backCarry (columnSum c C) (N+1) (14+2)+backCarry (columnSum b B) (N+1) (14+2) ∧
        (columnSum f U) (14+1)≤3 ∧ backCarry (columnSum j J) (N+1) (14+2)=1)))))) ∧
    (columnSum f U 7=17 → columnSum f U 9=0 →
    columnSum f U 11=1 → columnSum f U 12=4 →
    (columnSum f U 13=5 → columnSum f U 14=2 ∨ columnSum f U 14=11 ∨ columnSum f U 14=12) ∧
    (columnSum f U 13=14 → columnSum f U 14=2 ∨ columnSum f U 14=3))) ∧
    (matchedStop=8 → columnSum f U 8=10 → columnSum f U 9=7 →
    columnSum f U 10=18 → columnSum f U 11=3 →
    columnSum f U 12=2 → columnSum f U 13=15 →
    let cutF := columnSum f U
    let cutA := nextColumns cutF U
    let cutE := nextColumns cutA (U+1)
    let cutD := nextColumns cutE (U+2)
    let cutU := nextColumns cutD (U+3)
    let cutR := nextColumns cutU (U+3)
    let cutQ := nextColumns cutR (U+3)
    let cutS := nextColumns cutQ (U+3)
    backCarry cutR (U+3) 13=1 → cutS 13=0 →
    columnSum f U 14≠9 ∧ (columnSum f U 14=4 → columnSum f U 15≠14))) ∧
    (columnSum f U 7=17 → columnSum f U 9=0 →
    columnSum f U 11=9 → columnSum f U 12=15 → columnSum f U 13=12 →
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    let vv := nextColumns ss ((U+3)+1)
    (columnSum c C 15=10 ∧
    columnSum b B 15=backCarry (columnSum c C) (N+1) 16 ∧
    columnSum f U 15=2*backCarry (columnSum c C) (N+1) 16+
      backCarry (columnSum b B) (N+1) 16 ∧
    columnSum f U 15≤3 ∧ backCarry (columnSum j J) (N+1) 16=1) ∧
    (vv 15=9 ∧ (ss 15=4 ∨ ss 15=9) ∧
    backCarry ss ((U+3)+1) 16=0 ∧ backCarry vv ((U+3)+1) 16=0 ∧
    carry vv 16=1 ∧
    (qq 14=3 → 7≤dd 15 ∧ dd 15≤8 ∧
      ((dd 15=7 ∧ uu 15=15 ∧ rr 15=10 ∧ qq 15=1 ∧ ss 15=4 ∧ backCarry dd (U+3) 16=0 ∧ backCarry uu (U+3) 16=0 ∧ backCarry rr (U+3) 16=0 ∧ backCarry qq (U+3) 15=0 ∧ carry dd 16=0 ∧ carry uu 16=1 ∧ carry rr 16=1 ∧ carry qq 16=0 ∧ carry ss 16=0) ∨
       (dd 15=7 ∧ uu 15=16 ∧ rr 15=12 ∧ qq 15=6 ∧ ss 15=9 ∧ backCarry dd (U+3) 16=1 ∧ backCarry uu (U+3) 16=0 ∧ backCarry rr (U+3) 16=1 ∧ backCarry qq (U+3) 15=0 ∧ carry dd 16=0 ∧ carry uu 16=1 ∧ carry rr 16=1 ∧ carry qq 16=0 ∧ carry ss 16=1) ∨
       (dd 15=8 ∧ uu 15=17 ∧ rr 15=14 ∧ qq 15=10 ∧ ss 15=4 ∧ backCarry dd (U+3) 16=0 ∧ backCarry uu (U+3) 16=0 ∧ backCarry rr (U+3) 16=1 ∧ backCarry qq (U+3) 15=1 ∧ carry dd 16=0 ∧ carry uu 16=1 ∧ carry rr 16=1 ∧ carry qq 16=1 ∧ carry ss 16=0) ∨
       (dd 15=8 ∧ uu 15=18 ∧ rr 15=17 ∧ qq 15=15 ∧ ss 15=9 ∧ backCarry dd (U+3) 16=1 ∧ backCarry uu (U+3) 16=1 ∧ backCarry rr (U+3) 16=0 ∧ backCarry qq (U+3) 15=1 ∧ carry dd 16=0 ∧ carry uu 16=1 ∧ carry rr 16=1 ∧ carry qq 16=1 ∧ carry ss 16=1))) ∧
    (qq 14=12 → 9≤dd 15 ∧ dd 15≤11 ∧
      ((dd 15=9 ∧ uu 15=0 ∧ rr 15=0 ∧ qq 15=1 ∧ ss 15=4 ∧ backCarry dd (U+3) 16=1 ∧ backCarry uu (U+3) 16=0 ∧ backCarry rr (U+3) 16=0 ∧ backCarry qq (U+3) 15=0 ∧ carry dd 16=1 ∧ carry uu 16=0 ∧ carry rr 16=0 ∧ carry qq 16=0 ∧ carry ss 16=0) ∨
       (dd 15=10 ∧ uu 15=1 ∧ rr 15=2 ∧ qq 15=6 ∧ ss 15=9 ∧ backCarry dd (U+3) 16=0 ∧ backCarry uu (U+3) 16=0 ∧ backCarry rr (U+3) 16=1 ∧ backCarry qq (U+3) 15=0 ∧ carry dd 16=1 ∧ carry uu 16=0 ∧ carry rr 16=0 ∧ carry qq 16=0 ∧ carry ss 16=1) ∨
       (dd 15=10 ∧ uu 15=2 ∧ rr 15=4 ∧ qq 15=10 ∧ ss 15=4 ∧ backCarry dd (U+3) 16=1 ∧ backCarry uu (U+3) 16=0 ∧ backCarry rr (U+3) 16=1 ∧ backCarry qq (U+3) 15=1 ∧ carry dd 16=1 ∧ carry uu 16=0 ∧ carry rr 16=0 ∧ carry qq 16=1 ∧ carry ss 16=0) ∨
       (dd 15=11 ∧ uu 15=3 ∧ rr 15=7 ∧ qq 15=15 ∧ ss 15=9 ∧ backCarry dd (U+3) 16=0 ∧ backCarry uu (U+3) 16=1 ∧ backCarry rr (U+3) 16=0 ∧ backCarry qq (U+3) 15=1 ∧ carry dd 16=1 ∧ carry uu 16=0 ∧ carry rr 16=0 ∧ carry qq 16=1 ∧ carry ss 16=1)))))) ∧
    (matchedStop=8 → columnSum f U 8=10 → columnSum f U 9=7 →
    columnSum f U 11=3 → columnSum f U 12=2 → columnSum f U 13=15 →
    columnSum f U 14=4 → columnSum f U 15≤16)) ∧
    (columnSum f U 7=17 → columnSum f U 9=0 →
    columnSum f U 11=9 → columnSum f U 12=15 → columnSum f U 13≠12)) ∧
    (columnSum f U 7=17 → columnSum f U 9=0 →
    columnSum f U 11=1 → columnSum f U 12=4 →
    columnSum f U 13=5 → columnSum f U 14=2 →
    (columnSum f U 15=9 ∨ columnSum f U 15=10) ∧
    ((columnSum m N) (13+1)=0 ∧ backCarry (columnSum m N) N (13+1)=0 ∧ carry (columnSum m N) (13+2)=0 ∧
    (columnSum m N) (13+2)=9 ∧ backCarry (columnSum m N) N (13+2)=1 ∧
    (columnSum k K) (13+2)=10 ∧ (columnSum j J) (13+2)=0 ∧ (columnSum c C) (13+2)≤1 ∧
    1≤(columnSum b B) (13+2) ∧ (columnSum b B) (13+2)≤4 ∧ 3≤(columnSum f U) (13+2) ∧ (columnSum f U) (13+2)≤10) ∧
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    let vv := nextColumns ss ((U+3)+1)
    (ee 15=dd 15+2 ∧ carry ee (15+1)=1 ∧ backCarry ee (U+2) 15=1 ∧
    ((ff 15=9 ∧ aa 15=11 ∧ ee 15=9 ∧ carry ff (15+1)=0 ∧ backCarry ff U 15=0 ∧
       carry aa (15+1)=1 ∧ backCarry aa (U+1) 15=1) ∨
     (ff 15=9 ∧ aa 15=12 ∧ ee 15=10 ∧ carry ff (15+1)=0 ∧ backCarry ff U 15=1 ∧
       carry aa (15+1)=1 ∧ backCarry aa (U+1) 15=1) ∨
     (ff 15=10 ∧ aa 15=3 ∧ ee 15=10 ∧ carry ff (15+1)=1 ∧ backCarry ff U 15=1 ∧
       carry aa (15+1)=0 ∧ backCarry aa (U+1) 15=0))) ∧
    (vv 15=9 ∧ (ss 15=4 ∨ ss 15=9) ∧
    backCarry ss ((U+3)+1) 16=0 ∧ backCarry vv ((U+3)+1) 16=0 ∧
    carry vv 16=1 ∧
    (qq 14=3 → 7≤dd 15 ∧ dd 15≤8 ∧
      ((dd 15=7 ∧ uu 15=15 ∧ rr 15=10 ∧ qq 15=1 ∧ ss 15=4 ∧ backCarry dd (U+3) 16=0 ∧ backCarry uu (U+3) 16=0 ∧ backCarry rr (U+3) 16=0 ∧ backCarry qq (U+3) 15=0 ∧ carry dd 16=0 ∧ carry uu 16=1 ∧ carry rr 16=1 ∧ carry qq 16=0 ∧ carry ss 16=0) ∨
       (dd 15=7 ∧ uu 15=16 ∧ rr 15=12 ∧ qq 15=6 ∧ ss 15=9 ∧ backCarry dd (U+3) 16=1 ∧ backCarry uu (U+3) 16=0 ∧ backCarry rr (U+3) 16=1 ∧ backCarry qq (U+3) 15=0 ∧ carry dd 16=0 ∧ carry uu 16=1 ∧ carry rr 16=1 ∧ carry qq 16=0 ∧ carry ss 16=1) ∨
       (dd 15=8 ∧ uu 15=17 ∧ rr 15=14 ∧ qq 15=10 ∧ ss 15=4 ∧ backCarry dd (U+3) 16=0 ∧ backCarry uu (U+3) 16=0 ∧ backCarry rr (U+3) 16=1 ∧ backCarry qq (U+3) 15=1 ∧ carry dd 16=0 ∧ carry uu 16=1 ∧ carry rr 16=1 ∧ carry qq 16=1 ∧ carry ss 16=0) ∨
       (dd 15=8 ∧ uu 15=18 ∧ rr 15=17 ∧ qq 15=15 ∧ ss 15=9 ∧ backCarry dd (U+3) 16=1 ∧ backCarry uu (U+3) 16=1 ∧ backCarry rr (U+3) 16=0 ∧ backCarry qq (U+3) 15=1 ∧ carry dd 16=0 ∧ carry uu 16=1 ∧ carry rr 16=1 ∧ carry qq 16=1 ∧ carry ss 16=1))) ∧
    (qq 14=12 → 9≤dd 15 ∧ dd 15≤11 ∧
      ((dd 15=9 ∧ uu 15=0 ∧ rr 15=0 ∧ qq 15=1 ∧ ss 15=4 ∧ backCarry dd (U+3) 16=1 ∧ backCarry uu (U+3) 16=0 ∧ backCarry rr (U+3) 16=0 ∧ backCarry qq (U+3) 15=0 ∧ carry dd 16=1 ∧ carry uu 16=0 ∧ carry rr 16=0 ∧ carry qq 16=0 ∧ carry ss 16=0) ∨
       (dd 15=10 ∧ uu 15=1 ∧ rr 15=2 ∧ qq 15=6 ∧ ss 15=9 ∧ backCarry dd (U+3) 16=0 ∧ backCarry uu (U+3) 16=0 ∧ backCarry rr (U+3) 16=1 ∧ backCarry qq (U+3) 15=0 ∧ carry dd 16=1 ∧ carry uu 16=0 ∧ carry rr 16=0 ∧ carry qq 16=0 ∧ carry ss 16=1) ∨
       (dd 15=10 ∧ uu 15=2 ∧ rr 15=4 ∧ qq 15=10 ∧ ss 15=4 ∧ backCarry dd (U+3) 16=1 ∧ backCarry uu (U+3) 16=0 ∧ backCarry rr (U+3) 16=1 ∧ backCarry qq (U+3) 15=1 ∧ carry dd 16=1 ∧ carry uu 16=0 ∧ carry rr 16=0 ∧ carry qq 16=1 ∧ carry ss 16=0) ∨
       (dd 15=11 ∧ uu 15=3 ∧ rr 15=7 ∧ qq 15=15 ∧ ss 15=9 ∧ backCarry dd (U+3) 16=0 ∧ backCarry uu (U+3) 16=1 ∧ backCarry rr (U+3) 16=0 ∧ backCarry qq (U+3) 15=1 ∧ carry dd 16=1 ∧ carry uu 16=0 ∧ carry rr 16=0 ∧ carry qq 16=1 ∧ carry ss 16=1)))))) ∧
    (matchedStop=8 → columnSum f U 8=10 → columnSum f U 9=7 →
    columnSum f U 11=3 → columnSum f U 12=2 → columnSum f U 13=15 →
    let cutF := columnSum f U
    let cutA := nextColumns cutF U
    let cutE := nextColumns cutA (U+1)
    let cutD := nextColumns cutE (U+2)
    let cutU := nextColumns cutD (U+3)
    let cutR := nextColumns cutU (U+3)
    let cutQ := nextColumns cutR (U+3)
    let cutS := nextColumns cutQ (U+3)
    backCarry cutR (U+3) 13=1 → cutS 13=0 →
    columnSum f U 14=4 → columnSum f U 15=16 →
    (columnSum f U 16=0 ∨ columnSum f U 16=1 ∨ columnSum f U 16=2 ∨
     columnSum f U 16=3 ∨ columnSum f U 16=6 ∨ columnSum f U 16=7) ∧
    (let p := 9+7
    (columnSum m N) p=9 ∧ carry (columnSum m N) (p+1)=0 ∧ backCarry (columnSum m N) N p=1 ∧ backCarry (columnSum m N) N (p+1)=1 ∧
    (columnSum k K) p=10 ∧ (columnSum j J) p=0 ∧ (columnSum c C) p=backCarry (columnSum j J) (N+1) (p+1) ∧
    (columnSum b B) p=2*backCarry (columnSum j J) (N+1) (p+1)+backCarry (columnSum c C) (N+1) (p+1) ∧
    (columnSum f U) p=4*backCarry (columnSum j J) (N+1) (p+1)+
      2*backCarry (columnSum c C) (N+1) (p+1)+backCarry (columnSum b B) (N+1) (p+1) ∧ (columnSum f U) p≤7 ∧
    carry (columnSum k K) (p+1)=1 ∧ carry (columnSum j J) (p+1)=0 ∧ carry (columnSum c C) (p+1)=0 ∧ carry (columnSum b B) (p+1)=0 ∧
    backCarry (columnSum k K) (N+1) (p+1)=0) ∧
    (columnSum f U 16=0 →
      9≤columnSum f U 17 ∧ columnSum f U 17≤16 ∧
      (let p := 9+8
    (columnSum m N) p=10 ∧ (columnSum k K) p=0 ∧
    (columnSum j J) p=1+backCarry (columnSum k K) (N+1) (p+1) ∧
    (columnSum c C) p=2+2*backCarry (columnSum k K) (N+1) (p+1)+backCarry (columnSum j J) (N+1) (p+1) ∧
    (columnSum b B) p=4+4*backCarry (columnSum k K) (N+1) (p+1)+2*backCarry (columnSum j J) (N+1) (p+1)+backCarry (columnSum c C) (N+1) (p+1) ∧
    (columnSum f U) p=8+8*backCarry (columnSum k K) (N+1) (p+1)+4*backCarry (columnSum j J) (N+1) (p+1)+
      2*backCarry (columnSum c C) (N+1) (p+1)+backCarry (columnSum b B) (N+1) (p+1) ∧
    8≤(columnSum f U) p ∧ (columnSum f U) p≤18 ∧
    carry (columnSum m N) (p+1)=1 ∧ carry (columnSum k K) (p+1)=0 ∧ carry (columnSum j J) (p+1)=0 ∧
    carry (columnSum c C) (p+1)=0 ∧ carry (columnSum b B) (p+1)=0 ∧
    (backCarry (columnSum k K) (N+1) (p+1)=1 → backCarry (columnSum j J) (N+1) (p+1)=0) ∧
    (backCarry (columnSum k K) (N+1) (p+1)=1 → backCarry (columnSum c C) (N+1) (p+1)=1 →
      backCarry (columnSum b B) (N+1) (p+1)=0))))) ∧
    (columnSum f U 7=17 → columnSum f U 9=0 →
    columnSum f U 11=9 → columnSum f U 12=14 → columnSum f U 13=11 →
    let futureF := columnSum f U
    let futureWidth := U+3
    let futureA := nextColumns futureF U
    let futureE := nextColumns futureA (U+1)
    let futureD := nextColumns futureE (U+2)
    let futureU := nextColumns futureD futureWidth
    let futureR := nextColumns futureU futureWidth
    let futureQ := nextColumns futureR futureWidth
    let futureS := nextColumns futureQ futureWidth
    let futureV := nextColumns futureS (futureWidth+1)
    (columnSum f U 14=5 ∨ columnSum f U 14=6 ∨
      columnSum f U 14=14 ∨ columnSum f U 14=15) ∧
    (futureS 14≤4 ∧ (futureQ 14≤3 ∨ (10≤futureQ 14 ∧ futureQ 14≤12)) ∧
    9≤futureR 14 ∧ futureR 14≤15 ∧ 14≤futureU 14 ∧ futureU 14≤17 ∧
    (futureD 14=7 ∨ futureD 14=8) ∧ carry futureD (14+1)=0 ∧
    carry futureU (14+1)=1 ∧ carry futureR (14+1)=1 ∧
    carry futureS (14+1)=0) ∧
    (futureA (13+1)=futureD (13+1) ∧ futureE (13+1)=futureA (13+1)+7 ∧
    (futureA (13+1)=7 ∨ futureA (13+1)=8) ∧
    (futureF (13+1)=5 ∨ futureF (13+1)=6 ∨ futureF (13+1)=14 ∨ futureF (13+1)=15) ∧
    futureF (13+1)+2=futureD (13+1)+9*backCarry futureF U (13+1) ∧
    carry futureF (13+2)=backCarry futureF U (13+1) ∧
    backCarry futureA (U+1) (13+1)=0 ∧ backCarry futureE (U+2) (13+1)=1 ∧
    carry futureA (13+2)=0 ∧ carry futureE (13+2)=1))) ∧
    (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=9 →
    columnSum f U 12=14 →
    columnSum f U 13=11 →
    carry (columnSum m N) (14+1)=backCarry (columnSum m N) N 14 ∧
    carry (columnSum k K) (14+1)=0 ∧ carry (columnSum j J) (14+1)=1 ∧
    carry (columnSum c C) (14+1)=1 ∧ carry (columnSum b B) (14+1)=1 ∧
    ((((columnSum f U) 14=5 ∨ (columnSum f U) 14=6) ∧ (columnSum k K) 14=8 ∧ (columnSum j J) 14=17 ∧ (columnSum c C) 14=16 ∧ (columnSum b B) 14=12 ∧
       ((columnSum m N) 14=7 ∨ (columnSum m N) 14=16) ∧ backCarry (columnSum k K) (N+1) (14+1)=1 ∧
       backCarry (columnSum j J) (N+1) (14+1)=1 ∧ backCarry (columnSum c C) (N+1) (14+1)=0 ∧
       (columnSum f U) 14=5+backCarry (columnSum b B) (N+1) (14+1)) ∨
     ((columnSum f U) 14=14 ∧ (columnSum k K) 14=9 ∧ (columnSum j J) 14=18 ∧ (columnSum c C) 14=18 ∧ (columnSum b B) 14=16 ∧
       ((columnSum m N) 14=8 ∨ (columnSum m N) 14=17) ∧ backCarry (columnSum k K) (N+1) (14+1)=0 ∧
       backCarry (columnSum j J) (N+1) (14+1)=1 ∧ backCarry (columnSum c C) (N+1) (14+1)=0 ∧
       backCarry (columnSum b B) (N+1) (14+1)=1) ∨
     ((columnSum f U) 14=15 ∧ (columnSum k K) 14=9 ∧ (columnSum j J) 14=18 ∧ (columnSum c C) 14=18 ∧ (columnSum b B) 14=17 ∧
       ((columnSum m N) 14=8 ∨ (columnSum m N) 14=17) ∧ backCarry (columnSum k K) (N+1) (14+1)=0 ∧
       backCarry (columnSum j J) (N+1) (14+1)=1 ∧ backCarry (columnSum c C) (N+1) (14+1)=1 ∧
       backCarry (columnSum b B) (N+1) (14+1)=0)))) ∧
    (matchedStop=8 → columnSum f U 8=10 → columnSum f U 9=7 →
    columnSum f U 11=3 → columnSum f U 12=2 → columnSum f U 13=15 →
    let cutF := columnSum f U
    let cutA := nextColumns cutF U
    let cutE := nextColumns cutA (U+1)
    let cutD := nextColumns cutE (U+2)
    let cutU := nextColumns cutD (U+3)
    let cutR := nextColumns cutU (U+3)
    let cutQ := nextColumns cutR (U+3)
    let cutS := nextColumns cutQ (U+3)
    backCarry cutR (U+3) 13=1 → cutS 13=0 →
    columnSum f U 14=4 → columnSum f U 15=16 →
    columnSum f U 16=0 →
    9≤columnSum f U 17 ∧ columnSum f U 17≤15)) ∧
    (columnSum f U 7=17 → columnSum f U 9=0 →
    columnSum f U 11=1 → columnSum f U 12=4 →
    columnSum f U 13=5 → columnSum f U 14=2 →
    columnSum f U 15=10 →
    (columnSum f U 16=6 ∨ columnSum f U 16=7 ∨
      columnSum f U 16=8 ∨ columnSum f U 16=9) ∧
    (columnSum f U 16≠9 → columnSum k K 16=8) ∧
    (carry (columnSum k K) (13+2)=0 ∧ carry (columnSum j J) (13+2)=0 ∧ carry (columnSum c C) (13+2)=1 ∧ carry (columnSum b B) (13+2)=1 ∧
    backCarry (columnSum k K) (N+1) (13+2)=1 ∧ backCarry (columnSum j J) (N+1) (13+2)=0 ∧
    backCarry (columnSum c C) (N+1) (13+2)=0 ∧ backCarry (columnSum b B) (N+1) (13+2)=0) ∧
    ((columnSum c C) 15=1 ∧ (columnSum b B) 15=4 ∧
    carry (columnSum k K) (15+1)=1 ∧ carry (columnSum j J) (15+1)=0 ∧ carry (columnSum c C) (15+1)=0 ∧ carry (columnSum b B) (15+1)=0 ∧
    backCarry (columnSum k K) (N+1) (15+1)=0 ∧ backCarry (columnSum j J) (N+1) (15+1)=1 ∧ backCarry (columnSum c C) (N+1) (15+1)=1 ∧
    backCarry (columnSum b B) (N+1) (15+1)+9=(columnSum f U) 15) ∧
    ((columnSum f U) 16≤11 ∧
    (((columnSum k K) 16=4 ∧ (columnSum j J) 16=9 ∧ (columnSum c C) 16=9 ∧ (columnSum b B) 16=9 ∧ (columnSum f U) 16=9) ∨
     ((columnSum k K) 16=6 ∧ (columnSum j J) 16=14 ∧ (columnSum c C) 16=9 ∧ (columnSum b B) 16=9 ∧ (columnSum f U) 16=9) ∨
     ((columnSum k K) 16=8 ∧ ((columnSum j J) 16=17 ∨ (columnSum j J) 16=18) ∧ 14≤(columnSum c C) 16 ∧ (columnSum c C) 16≤17 ∧ 9≤(columnSum b B) 16 ∧ (columnSum b B) 16≤15) ∨
     ((columnSum k K) 16=9 ∧ (columnSum j J) 16=9 ∧ (columnSum c C) 16=9 ∧ (columnSum b B) 16=9 ∧ (columnSum f U) 16=9))) ∧
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    let vv := nextColumns ss ((U+3)+1)
    (dd 15=8 ∧ uu 15=17 ∧ rr 15=14 ∧ qq 15=10 ∧ ss 15=4 ∧
      backCarry dd (U+3) 16=0 ∧ backCarry uu (U+3) 16=0 ∧
      backCarry rr (U+3) 16=1 ∧ backCarry qq (U+3) 15=1 ∧
      carry dd 16=0 ∧ carry uu 16=1 ∧ carry rr 16=1 ∧
      carry qq 16=1 ∧ carry ss 16=0) ∧
    (2≤dd 16 ∧ dd 16≤4) ∧
    (aa 16≤9 ∧ ee 16≤13 ∧ dd 16≤9 ∧ carry aa (16+1)=0 ∧
    (2≤dd 16 ∧ dd 16≤4 →
      backCarry ff U 16=0 ∧ backCarry aa (U+1) 16=0 ∧
      ((ff 16=6 ∧ aa 16=7 ∧ ee 16=10 ∧ dd 16=2 ∧
          carry ff (16+1)=0 ∧ carry ee (16+1)=1 ∧ backCarry ee (U+2) 16=1) ∨
       (ff 16=7 ∧ aa 16=8 ∧ ee 16=11 ∧ dd 16=3 ∧
          carry ff (16+1)=0 ∧ carry ee (16+1)=1 ∧ backCarry ee (U+2) 16=1) ∨
       (ff 16=8 ∧ aa 16=9 ∧ ee 16=12 ∧ dd 16=4 ∧
          carry ff (16+1)=0 ∧ carry ee (16+1)=1 ∧ backCarry ee (U+2) 16=1) ∨
       (ff 16=9 ∧ aa 16=0 ∧ ee 16=3 ∧ dd 16=4 ∧
          carry ff (16+1)=1 ∧ carry ee (16+1)=0 ∧ backCarry ee (U+2) 16=0)))))) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=9 →
    columnSum f U 12=14 →
    columnSum f U 13=11 →
    columnSum f U 14≠14 ∧
    (columnSum f U 14=5 ∨ columnSum f U 14=6 ∨ columnSum f U 14=15))) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16≠9 →
    (columnSum m N) 16=18 ∧ carry (columnSum m N) 16=0 ∧ carry (columnSum m N) (16+1)=1 ∧ backCarry (columnSum m N) N 16=1 ∧
    8≤(columnSum k K) (16+1) ∧ (columnSum k K) 16=8 ∧ carry (columnSum k K) (16+1)=0 ∧ carry (columnSum j J) (16+1)=1 ∧ carry (columnSum c C) (16+1)=1 ∧
    backCarry (columnSum k K) (N+1) (16+1)=1 ∧
    (((columnSum f U) 16=6 ∧ (columnSum j J) 16=18 ∧ (columnSum c C) 16=16 ∧ (columnSum b B) 16=13 ∧ carry (columnSum b B) (16+1)=1 ∧ backCarry (columnSum k K) (N+1) (16+1)=1 ∧ backCarry (columnSum j J) (N+1) (16+1)=0 ∧ backCarry (columnSum c C) (N+1) (16+1)=1 ∧ backCarry (columnSum b B) (N+1) (16+1)=0) ∨
     ((columnSum f U) 16=7 ∧ (columnSum j J) 16=18 ∧ (columnSum c C) 16=16 ∧ (columnSum b B) 16=13 ∧ carry (columnSum b B) (16+1)=1 ∧ backCarry (columnSum k K) (N+1) (16+1)=1 ∧ backCarry (columnSum j J) (N+1) (16+1)=0 ∧ backCarry (columnSum c C) (N+1) (16+1)=1 ∧ backCarry (columnSum b B) (N+1) (16+1)=1) ∨
     ((columnSum f U) 16=8 ∧ (columnSum j J) 16=18 ∧ (columnSum c C) 16=17 ∧ (columnSum b B) 16=14 ∧ carry (columnSum b B) (16+1)=1 ∧ backCarry (columnSum k K) (N+1) (16+1)=1 ∧ backCarry (columnSum j J) (N+1) (16+1)=1 ∧ backCarry (columnSum c C) (N+1) (16+1)=0 ∧ backCarry (columnSum b B) (N+1) (16+1)=0)))) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=8 →
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    ((columnSum f U) 17=10 ∧ (columnSum k K) 17=15 ∧ (columnSum j J) 17=10 ∧ (columnSum c C) 17=1 ∧ (columnSum b B) 17=4 ∧
    carry (columnSum k K) (17+1)=1 ∧ carry (columnSum j J) (17+1)=1 ∧ carry (columnSum c C) (17+1)=0 ∧ carry (columnSum b B) (17+1)=0 ∧
    backCarry (columnSum k K) (N+1) (17+1)=0 ∧ backCarry (columnSum j J) (N+1) (17+1)=0 ∧
    backCarry (columnSum c C) (N+1) (17+1)=1 ∧ backCarry (columnSum b B) (N+1) (17+1)=1) ∧
    (uu 16=9 ∧ rr 16=9 ∧ qq 16=0 ∧ ss 16=1 ∧
    carry dd (16+1)=0 ∧ carry uu (16+1)=1 ∧
    carry rr (16+1)=1 ∧ carry qq (16+1)=0 ∧
    backCarry dd (U+3) (16+1)=1 ∧ backCarry uu (U+3) (16+1)=0 ∧
    backCarry rr (U+3) (16+1)=1 ∧ backCarry qq (U+3) 16=0) ∧
    (((ff 17=0 ∧ aa 17=8 ∧ ee 17=17 ∧ dd 17=11 ∧ carry ff (17+1)=0 ∧ backCarry ff U 17=0) ∨
      (ff 17=1 ∧ aa 17=9 ∧ ee 17=18 ∧ dd 17=12 ∧ carry ff (17+1)=0 ∧ backCarry ff U 17=0) ∨
      (ff 17=10 ∧ aa 17=9 ∧ ee 17=18 ∧ dd 17=12 ∧ carry ff (17+1)=1 ∧ backCarry ff U 17=1)) ∧
    backCarry aa (U+1) 17=0 ∧ backCarry ee (U+2) 17=1 ∧
    carry aa (17+1)=0 ∧ carry ee (17+1)=1))) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=8 →
    (((columnSum m N) 17=6 ∧ backCarry (columnSum m N) N 17=0 ∧ carry (columnSum m N) (17+1)=0) ∨
      ((columnSum m N) 17=15 ∧ backCarry (columnSum m N) N 17=1 ∧ carry (columnSum m N) (17+1)=1)) ∧
    (columnSum k K) (17+1)=9 ∧ (columnSum j J) (17+1)=9 ∧ (columnSum c C) (17+1)=9 ∧ (columnSum b B) (17+1)=9 ∧ (columnSum f U) (17+1)=9 ∧
    (((columnSum m N) (17+1)=3 ∧ backCarry (columnSum m N) N (17+1)=0 ∧ carry (columnSum m N) (17+2)=0) ∨
      ((columnSum m N) (17+1)=12 ∧ backCarry (columnSum m N) N (17+1)=1 ∧ carry (columnSum m N) (17+2)=1)) ∧
    [carry (columnSum k K) (17+2),carry (columnSum j J) (17+2),carry (columnSum c C) (17+2),carry (columnSum b B) (17+2)]=[1,1,0,0] ∧
    [backCarry (columnSum k K) (N+1) (17+2),backCarry (columnSum j J) (N+1) (17+2),
      backCarry (columnSum c C) (N+1) (17+2),backCarry (columnSum b B) (N+1) (17+2)]=[0,0,1,1])) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=9 →
    columnSum f U 12=14 →
    columnSum f U 13=11 →
    columnSum f U 14=15 →
    columnSum f U 15≠9)) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=8 →
    backCarry (columnSum f U) U 18=0 ∧
    backCarry (columnSum f U) U 19=0 ∧ columnSum f U 19≤9)) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=8 →
    (columnSum f U 19≠4 ∧ columnSum f U 19≠5) ∧
    (((columnSum k K) 19=2 ∧ [(columnSum j J) 19,(columnSum c C) 19,(columnSum b B) 19,(columnSum f U) 19]=[6,14,9,9] ∧
      [carry (columnSum k K) (19+1),carry (columnSum j J) (19+1),carry (columnSum c C) (19+1),carry (columnSum b B) (19+1)]=[0,0,1,0] ∧
      [backCarry (columnSum k K) (N+1) (19+1),backCarry (columnSum j J) (N+1) (19+1),
        backCarry (columnSum c C) (N+1) (19+1),backCarry (columnSum b B) (N+1) (19+1)]=[1,1,1,1] ∧
      backCarry (columnSum m N) N (19-1)=1 ∧ (columnSum m N) 19=9 ∧ backCarry (columnSum m N) N 19=0 ∧
      carry (columnSum m N) (19+1)=1 ∧ backCarry (columnSum m N) N (19+1)=0) ∨
    ((columnSum k K) 19=3 ∧ (columnSum j J) 19=7+backCarry (columnSum k K) (N+1) (19+1) ∧
      (columnSum c C) 19=15+2*backCarry (columnSum k K) (N+1) (19+1)+backCarry (columnSum j J) (N+1) (19+1) ∧
      (columnSum b B) 19=10+4*backCarry (columnSum k K) (N+1) (19+1)+2*backCarry (columnSum j J) (N+1) (19+1)+
        backCarry (columnSum c C) (N+1) (19+1) ∧
      (columnSum f U) 19=8*backCarry (columnSum k K) (N+1) (19+1)+4*backCarry (columnSum j J) (N+1) (19+1)+
        2*backCarry (columnSum c C) (N+1) (19+1)+backCarry (columnSum b B) (N+1) (19+1) ∧
      [carry (columnSum k K) (19+1),carry (columnSum j J) (19+1),carry (columnSum c C) (19+1),carry (columnSum b B) (19+1)]=[0,0,1,1] ∧
      ((backCarry (columnSum k K) (N+1) (19+1)=0 ∧
          (backCarry (columnSum j J) (N+1) (19+1)=0 ∨ backCarry (columnSum c C) (N+1) (19+1)=1)) ∨
        (backCarry (columnSum k K) (N+1) (19+1)=1 ∧
          backCarry (columnSum j J) (N+1) (19+1)=0 ∧ backCarry (columnSum c C) (N+1) (19+1)=0)) ∧
      (((columnSum m N) 19=0 ∧ backCarry (columnSum m N) N 19=0 ∧ carry (columnSum m N) (19+1)=0) ∨
        (backCarry (columnSum m N) N (19-1)=1 ∧ (columnSum m N) 19=9 ∧ backCarry (columnSum m N) N 19=1 ∧
          carry (columnSum m N) (19+1)=1 ∧ backCarry (columnSum m N) N (19+1)=1))) ∨
    ((columnSum k K) 19=4 ∧ [(columnSum j J) 19,(columnSum c C) 19,(columnSum b B) 19,(columnSum f U) 19]=[9,9,9,9] ∧
      [carry (columnSum k K) (19+1),carry (columnSum j J) (19+1),carry (columnSum c C) (19+1),carry (columnSum b B) (19+1)]=[0,1,0,0] ∧
      [backCarry (columnSum k K) (N+1) (19+1),backCarry (columnSum j J) (N+1) (19+1),
        backCarry (columnSum c C) (N+1) (19+1),backCarry (columnSum b B) (N+1) (19+1)]=[0,0,1,1] ∧
      (columnSum m N) 19=1+9*backCarry (columnSum m N) N 19 ∧ carry (columnSum m N) (19+1)=backCarry (columnSum m N) N 19) ∨
    ((columnSum k K) 19=9 ∧ [(columnSum j J) 19,(columnSum c C) 19,(columnSum b B) 19,(columnSum f U) 19]=[9,9,9,9] ∧
      [carry (columnSum k K) (19+1),carry (columnSum j J) (19+1),carry (columnSum c C) (19+1),carry (columnSum b B) (19+1)]=[1,1,0,0] ∧
      [backCarry (columnSum k K) (N+1) (19+1),backCarry (columnSum j J) (N+1) (19+1),
        backCarry (columnSum c C) (N+1) (19+1),backCarry (columnSum b B) (N+1) (19+1)]=[0,0,1,1] ∧
      (columnSum m N) 19=6+9*backCarry (columnSum m N) N 19 ∧ carry (columnSum m N) (19+1)=backCarry (columnSum m N) N 19)))) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=9 →
    columnSum f U 12=14 →
    columnSum f U 13=11 →
    columnSum f U 14=15 →
    columnSum f U 15≤16)) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=9 →
    columnSum f U 12=14 →
    columnSum f U 13=11 →
    columnSum f U 14=15 →
    columnSum f U 15≠8)) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    (columnSum f U 16=6 ∨ columnSum f U 16=7) →
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    ((carry dd (16+1))=0 ∧ (carry uu (16+1))=0 ∧ (carry rr (16+1))=1 ∧
    (((dd 16)=2 ∧ (carry qq (16+1))=0 ∧ (backCarry qq (U+3) 16)=0 ∧
      (((uu 16)=4 ∧ (rr 16)=9 ∧ (qq 16)=0 ∧ (ss 16)=1 ∧ (backCarry dd (U+3) (16+1))=0 ∧ (backCarry uu (U+3) (16+1))=0 ∧ (backCarry rr (U+3) (16+1))=1) ∨
       ((uu 16)=4 ∧ (rr 16)=10 ∧ (qq 16)=1 ∧ (ss 16)=2 ∧ (backCarry dd (U+3) (16+1))=0 ∧ (backCarry uu (U+3) (16+1))=1 ∧ (backCarry rr (U+3) (16+1))=0) ∨
       ((uu 16)=5 ∧ (rr 16)=11 ∧ (qq 16)=3 ∧ (ss 16)=4 ∧ (backCarry dd (U+3) (16+1))=1 ∧ (backCarry uu (U+3) (16+1))=0 ∧ (backCarry rr (U+3) (16+1))=0))) ∨
     ((dd 16)=3 ∧ (carry qq (16+1))=1 ∧
      (((uu 16)=6 ∧ (rr 16)=14 ∧ (qq 16)=9 ∧ (ss 16)=0 ∧ (backCarry dd (U+3) (16+1))=0 ∧ (backCarry uu (U+3) (16+1))=1 ∧ (backCarry rr (U+3) (16+1))=0 ∧ (backCarry qq (U+3) 16)=0 ∧ (backCarry qq (U+3) (16+1))=0) ∨
       ((uu 16)=6 ∧ (rr 16)=14 ∧ (qq 16)=9 ∧ (ss 16)=1 ∧ (backCarry dd (U+3) (16+1))=0 ∧ (backCarry uu (U+3) (16+1))=1 ∧ (backCarry rr (U+3) (16+1))=0 ∧ (backCarry qq (U+3) 16)=1 ∧ (backCarry qq (U+3) (16+1))=1) ∨
       ((uu 16)=6 ∧ (rr 16)=14 ∧ (qq 16)=10 ∧ (ss 16)=2 ∧ (backCarry dd (U+3) (16+1))=0 ∧ (backCarry uu (U+3) (16+1))=1 ∧ (backCarry rr (U+3) (16+1))=1 ∧ (backCarry qq (U+3) 16)=1) ∨
       ((uu 16)=7 ∧ (rr 16)=15 ∧ (qq 16)=12 ∧ (ss 16)=4 ∧ (backCarry dd (U+3) (16+1))=1 ∧ (backCarry uu (U+3) (16+1))=0 ∧ (backCarry rr (U+3) (16+1))=1 ∧ (backCarry qq (U+3) 16)=1))))) ∧
    (ff 16=6 → ss 16≠4) ∧
    (ff 16=7 → ss 16=4 → (dd 17=9 ∧ uu 17=9 ∧ rr 17=18 ∧
    carry dd (17+1)=0 ∧ carry uu (17+1)=0 ∧ carry rr (17+1)=1 ∧
    backCarry dd (U+3) (17+1)=1 ∧ backCarry uu (U+3) (17+1)=0 ∧
    ((qq 17=17 ∧ backCarry rr (U+3) (17+1)=0) ∨
      (qq 17=18 ∧ backCarry rr (U+3) (17+1)=1)))))) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=9 →
    columnSum f U 12=14 →
    columnSum f U 13=11 →
    columnSum f U 14=15 →
    columnSum f U 15≠4 ∧ columnSum f U 15≠13)) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    let vv := nextColumns ss ((U+3)+1)
    ss 16=4 → qq 17=17 ∧ ss 17=11 ∧
    backCarry rr (U+3) 18=0 ∧ carry ss 17=0 ∧ carry vv 17=1)) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    let vv := nextColumns ss ((U+3)+1)
    ss 16=4 → 18<N ∧
    ff 17=1 ∧ aa 17=8 ∧ ee 17=16 ∧
    carry ff 18=0 ∧ backCarry ff U 17=0 ∧
    carry aa 18=0 ∧ backCarry aa (U+1) 17=0 ∧
    carry ee 18=1 ∧ backCarry ee (U+2) 17=1 ∧
    columnSum k K 17=13 ∧ columnSum j J 17=6 ∧
    columnSum c C 17=14 ∧ columnSum b B 17=10 ∧
    carry (columnSum k K) 18=1 ∧ carry (columnSum j J) 18=0 ∧
    carry (columnSum c C) 18=1 ∧ carry (columnSum b B) 18=1 ∧
    backCarry (columnSum k K) (N+1) 18=0 ∧
    backCarry (columnSum j J) (N+1) 18=1 ∧
    backCarry (columnSum c C) (N+1) 18=1 ∧
    backCarry (columnSum b B) (N+1) 18=0 ∧
    ((columnSum m N 17=4 ∧ carry (columnSum m N) 18=0 ∧
        backCarry (columnSum m N) N 17=0) ∨
     (columnSum m N 17=13 ∧ carry (columnSum m N) 18=1 ∧
        backCarry (columnSum m N) N 17=1)))) ∧ 27≤N) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    let vv := nextColumns ss ((U+3)+1)
    ss 16=4 → (10≤dd 18 ∧ dd 18≤12 ∧ carry dd 19=1 ∧
    uu 18≤4 ∧ carry uu 19=0 ∧ rr 18≤9 ∧
    uu 18+20=2*dd 18+backCarry dd (U+3) 19 ∧
    rr 18=2*uu 18+backCarry uu (U+3) 19) ∧
    (4≤aa 18 ∧ aa 18≤6 ∧ aa 18+6=dd 18 ∧ ee 18=dd 18+2 ∧
    backCarry aa (U+1) 18=0 ∧ carry aa 19=0 ∧
    backCarry ee (U+2) 18=1 ∧ carry ee 19=1 ∧
    carry ff 19=backCarry ff U 18 ∧
    ff 18+1=aa 18+9*backCarry ff U 18 ∧
    ((3≤ff 18 ∧ ff 18≤5 ∧ backCarry ff U 18=0 ∧ carry ff 19=0) ∨
     (12≤ff 18 ∧ ff 18≤14 ∧ backCarry ff U 18=1 ∧ carry ff 19=1))) ∧
    ((ff 18=3 ∧ aa 18=4 ∧ ee 18=12 ∧ dd 18=10 ∧
      carry ff 19=0 ∧ backCarry ff U 18=0) ∨
    (ff 18=12 ∧ aa 18=4 ∧ ee 18=12 ∧ dd 18=10 ∧
      carry ff 19=1 ∧ backCarry ff U 18=1) ∨
    (ff 18=4 ∧ aa 18=5 ∧ ee 18=13 ∧ dd 18=11 ∧
      carry ff 19=0 ∧ backCarry ff U 18=0) ∨
    (ff 18=13 ∧ aa 18=5 ∧ ee 18=13 ∧ dd 18=11 ∧
      carry ff 19=1 ∧ backCarry ff U 18=1) ∨
    (ff 18=5 ∧ aa 18=6 ∧ ee 18=14 ∧ dd 18=12 ∧
      carry ff 19=0 ∧ backCarry ff U 18=0) ∨
    (ff 18=14 ∧ aa 18=6 ∧ ee 18=14 ∧ dd 18=12 ∧
      carry ff 19=1 ∧ backCarry ff U 18=1)))) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    let vv := nextColumns ss ((U+3)+1)
    ss 16=4 → dd 18≠12 ∧ ff 18≠5 ∧ ff 18≠14 ∧
    ((ff 18=3 ∧ aa 18=4 ∧ ee 18=12 ∧ dd 18=10 ∧
      carry ff 19=0 ∧ backCarry ff U 18=0) ∨
    (ff 18=12 ∧ aa 18=4 ∧ ee 18=12 ∧ dd 18=10 ∧
      carry ff 19=1 ∧ backCarry ff U 18=1) ∨
    (ff 18=4 ∧ aa 18=5 ∧ ee 18=13 ∧ dd 18=11 ∧
      carry ff 19=0 ∧ backCarry ff U 18=0) ∨
    (ff 18=13 ∧ aa 18=5 ∧ ee 18=13 ∧ dd 18=11 ∧
      carry ff 19=1 ∧ backCarry ff U 18=1))))) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    let vv := nextColumns ss ((U+3)+1)
    ss 16=4 → ((columnSum k K) 18=7 ∧ ((columnSum j J) 18=15 ∨ (columnSum j J) 18=16) ∧ ((columnSum c C) 18=10 ∨ (columnSum c C) 18=12) ∧
    ((columnSum b B) 18=1 ∨ (columnSum b B) 18=2 ∨ (columnSum b B) 18=5 ∨ (columnSum b B) 18=6) ∧
    carry (columnSum k K) 19=0 ∧ carry (columnSum j J) 19=1 ∧
    carry (columnSum c C) 19=1 ∧ carry (columnSum b B) 19=0 ∧
    (columnSum j J) 18=15+backCarry (columnSum k K) (N+1) 19 ∧ backCarry (columnSum j J) (N+1) 19=0 ∧
    (columnSum c C) 18+20=2*(columnSum j J) 18 ∧ (columnSum b B) 18+19=2*(columnSum c C) 18+backCarry (columnSum c C) (N+1) 19 ∧
    ff 18=2*(columnSum b B) 18+1+backCarry (columnSum b B) (N+1) 19) ∧
    (columnSum m N 18=3+9*backCarry (columnSum m N) N 18 ∧
    carry (columnSum m N) 19=backCarry (columnSum m N) N 18) ∧
    ((columnSum m N 18=3 ∧ carry (columnSum m N) 19=0 ∧
      backCarry (columnSum m N) N 18=0) ∨
     (columnSum m N 18=12 ∧ carry (columnSum m N) 19=1 ∧
      backCarry (columnSum m N) N 18=1)) ∧
    ((ff 18=3 ∧ columnSum j J 18=15 ∧ columnSum c C 18=10 ∧
      columnSum b B 18=1 ∧
      backCarry (columnSum k K) (N+1) 19=0 ∧
      backCarry (columnSum c C) (N+1) 19=0 ∧
      backCarry (columnSum b B) (N+1) 19=0) ∨
    (ff 18=12 ∧ columnSum j J 18=16 ∧ columnSum c C 18=12 ∧
      columnSum b B 18=5 ∧
      backCarry (columnSum k K) (N+1) 19=1 ∧
      backCarry (columnSum c C) (N+1) 19=0 ∧
      backCarry (columnSum b B) (N+1) 19=1) ∨
    (ff 18=4 ∧ columnSum j J 18=15 ∧ columnSum c C 18=10 ∧
      columnSum b B 18=1 ∧
      backCarry (columnSum k K) (N+1) 19=0 ∧
      backCarry (columnSum c C) (N+1) 19=0 ∧
      backCarry (columnSum b B) (N+1) 19=1) ∨
    (ff 18=13 ∧ columnSum j J 18=16 ∧ columnSum c C 18=12 ∧
      columnSum b B 18=6 ∧
      backCarry (columnSum k K) (N+1) 19=1 ∧
      backCarry (columnSum c C) (N+1) 19=1 ∧
      backCarry (columnSum b B) (N+1) 19=0)))) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    let vv := nextColumns ss ((U+3)+1)
    ss 16=4 → ff 18≠3 ∧
    ((ff 18=12 ∧ aa 18=4 ∧ ee 18=12 ∧ dd 18=10 ∧
      carry ff 19=1 ∧ backCarry ff U 18=1) ∨
    (ff 18=4 ∧ aa 18=5 ∧ ee 18=13 ∧ dd 18=11 ∧
      carry ff 19=0 ∧ backCarry ff U 18=0) ∨
    (ff 18=13 ∧ aa 18=5 ∧ ee 18=13 ∧ dd 18=11 ∧
      carry ff 19=1 ∧ backCarry ff U 18=1)))) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    let vv := nextColumns ss ((U+3)+1)
    ss 16=4 → columnSum k K 19+backCarry (columnSum m N) N 18≤13 ∧
    ((ff 18=12 ∨ ff 18=13) →
      backCarry (columnSum k K) (N+1) 19=1 ∧
      6≤columnSum m N 19))) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    let vv := nextColumns ss ((U+3)+1)
    ss 16=4 → ff 18=12 → (ff 19=8 ∨ ff 19=17) →
    (iterPairs ff U 7=((U+3)+1,ss) ∧
    carry ff U=1 ∧ carry aa (U+1)=1 ∧ carry ee (U+2)=1 ∧
    carry dd (U+3)=0 ∧ carry uu (U+3)=0 ∧ carry rr (U+3)=0 ∧ carry qq (U+3)=1 ∧
    Admissible (U+1) aa ∧ Admissible (U+2) ee ∧
    Admissible (U+3) dd ∧ Admissible (U+3) uu ∧ Admissible (U+3) rr ∧ Admissible (U+3) qq ∧
    Admissible ((U+3)+1) ss ∧ Admissible ((U+3)+1) vv ∧
    carry ss ((U+3)+1)=0 ∧ carry vv ((U+3)+1)=0 ∧
    carry (nextColumns vv ((U+3)+1)) ((U+3)+1)=0) ∧
    (ff 19=8+9*backCarry ff U 19 ∧
    carry ff 20=backCarry ff U 19 ∧
    aa 19=11 ∧
    ee 19=6 ∧
    dd 19=9 ∧
    carry aa 20=1 ∧
    backCarry aa (U+1) 19=1 ∧
    carry ee 20=0 ∧
    backCarry ee (U+2) 19=0 ∧
    carry dd 20=1 ∧
    carry uu 20=0 ∧
    backCarry dd (U+3) 19=0 ∧
    backCarry dd (U+3) 20=0 ∧
    backCarry uu (U+3) 19=0 ∧
    backCarry uu (U+3) 20=0 ∧
    uu 19=9 ∧
    rr 19=18 ∧
    backCarry rr (U+3) 19=1 ∧
    carry rr 20=1 ∧
    qq 19=16+backCarry rr (U+3) 20 ∧
    qq 18=2 ∧
    ss 18=10 ∧
    carry qq 19=0 ∧
    backCarry qq (U+3) 18=0 ∧
    carry qq 20=1 ∧
    backCarry qq (U+3) 19=1 ∧
    ss 19=9+backCarry rr (U+3) 20 ∧
    carry ss 20=1 ∧
    carry ss 19=1 ∧
    carry rr 19=0 ∧
    carry uu 19=0 ∧
    carry dd 19=1) ∧
    (∀ i, i<(U+3)+1 →
      _root_.Direct196Nongrowth.DoubleLowGuard (ss i)
        (carry ss i+backCarry ss ((U+3)+1) (i+1))
        (carry vv i+backCarry vv ((U+3)+1) (i+1))))) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    let vv := nextColumns ss ((U+3)+1)
    
    ss 16=4 → ff 18=12 → ff 19≠8 ∧ ff 19≠17)) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    let vv := nextColumns ss ((U+3)+1)
    
    ss 16=4 → ff 18=4 →
    (iterPairs ff U 7=((U+3)+1,ss) ∧
    carry ff U=1 ∧ carry aa (U+1)=1 ∧ carry ee (U+2)=1 ∧
    carry dd (U+3)=0 ∧ carry uu (U+3)=0 ∧ carry rr (U+3)=0 ∧ carry qq (U+3)=1 ∧
    Admissible (U+1) aa ∧ Admissible (U+2) ee ∧
    Admissible (U+3) dd ∧ Admissible (U+3) uu ∧ Admissible (U+3) rr ∧ Admissible (U+3) qq ∧
    Admissible ((U+3)+1) ss ∧ Admissible ((U+3)+1) vv ∧
    carry ss ((U+3)+1)=0 ∧ carry vv ((U+3)+1)=0 ∧
    carry (nextColumns vv ((U+3)+1)) ((U+3)+1)=0) ∧
    ((columnSum c C) 19=9 ∧ (columnSum b B) 19=9 ∧ ff 19=9 ∧
    carry (columnSum k K) 20=0 ∧ carry (columnSum c C) 20=1 ∧ carry (columnSum b B) 20=0 ∧
    backCarry (columnSum j J) (N+1) 20=0 ∧ backCarry (columnSum c C) (N+1) 20=0 ∧ backCarry (columnSum b B) (N+1) 20=1 ∧
    (((columnSum k K) 19=2 ∧ (columnSum j J) 19=4 ∧ carry (columnSum j J) 20=0 ∧ backCarry (columnSum k K) (N+1) 20=0) ∨
     ((columnSum k K) 19=4 ∧ (columnSum j J) 19=9 ∧ carry (columnSum j J) 20=1 ∧ backCarry (columnSum k K) (N+1) 20=1))) ∧
    (carry ff 20=0 ∧ backCarry aa (U+1) 19=1 ∧
    carry aa 20=1 ∧ carry ee 20=1 ∧
    aa 19=13+backCarry ff U 19 ∧ ee 19+4=aa 19 ∧
    backCarry ff U 19=backCarry ff U 20 ∧
    ((aa 19=13 ∧ ee 19=9 ∧ dd 19=3 ∧ backCarry ff U 19=0 ∧
        backCarry ee (U+2) 19=0 ∧ backCarry ee (U+2) 20=0) ∨
     (aa 19=13 ∧ ee 19=9 ∧ dd 19=4 ∧ backCarry ff U 19=0 ∧
        backCarry ee (U+2) 19=1 ∧ backCarry ee (U+2) 20=1) ∨
     (aa 19=14 ∧ ee 19=10 ∧ dd 19=5 ∧ backCarry ff U 19=1 ∧
        backCarry ee (U+2) 19=1))) ∧
    (columnSum k K 19=2 → (backCarry (columnSum m N) N 18)=1 ∧ (columnSum m N) 19=9 ∧ carry (columnSum m N) 20=1 ∧
    backCarry (columnSum m N) N 19=0 ∧ backCarry (columnSum m N) N 20=0) ∧
    (columnSum k K 19=4 → columnSum m N 19=1+9*backCarry (columnSum m N) N 19 ∧
      carry (columnSum m N) 20=backCarry (columnSum m N) N 19) ∧
    (∀ i, i<(U+3)+1 →
      _root_.Direct196Nongrowth.DoubleLowGuard (ss i)
        (carry ss i+backCarry ss ((U+3)+1) (i+1))
        (carry vv i+backCarry vv ((U+3)+1) (i+1))))) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    
    ss 16=4 → ff 18=4 → columnSum k K 19=4 ∧ columnSum j J 19=9 ∧
    carry (columnSum j J) 20=1 ∧ backCarry (columnSum k K) (N+1) 20=1 ∧
    columnSum m N 19=1+9*backCarry (columnSum m N) N 19 ∧
    carry (columnSum m N) 20=backCarry (columnSum m N) N 19)) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    
    ss 16=4 → ff 18=4 → 9≤columnSum k K 20 ∧
    columnSum k K 20+backCarry (columnSum m N) N 19≤11 ∧
    (columnSum k K 20=9 ∨ columnSum k K 20=10 ∨ columnSum k K 20=11) ∧
    (columnSum k K 20=11 →
      columnSum m N 19=1 ∧ backCarry (columnSum m N) N 19=0 ∧
      columnSum m N 20=9 ∧ carry (columnSum m N) 20=0 ∧
      carry (columnSum m N) 21=0 ∧ backCarry (columnSum m N) N 20=1 ∧
      backCarry (columnSum m N) N 21=1 ∧ backCarry (columnSum k K) (N+1) 21=0))) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    
    ss 16=4 → ff 18=4 → (((columnSum k K) 20=9 →
      (columnSum j J) 20=9 ∧ (columnSum c C) 20=9 ∧ (columnSum b B) 20=9 ∧ ff 20=9 ∧
      carry (columnSum k K) 21=0 ∧ carry (columnSum j J) 21=1 ∧
      carry (columnSum c C) 21=1 ∧ carry (columnSum b B) 21=0 ∧
      backCarry (columnSum k K) (N+1) 21=1 ∧ backCarry (columnSum j J) (N+1) 21=0 ∧
      backCarry (columnSum c C) (N+1) 21=0 ∧ backCarry (columnSum b B) (N+1) 21=1) ∧ ((columnSum k K) 20=10 →
      (columnSum j J) 20=1 ∧ (columnSum c C) 20=4 ∧
      carry (columnSum k K) 21=1 ∧ carry (columnSum j J) 21=0 ∧ carry (columnSum c C) 21=0 ∧
      backCarry (columnSum k K) (N+1) 21=1 ∧ backCarry (columnSum j J) (N+1) 21=1 ∧
      (((columnSum b B) 20=9 ∧ ff 20=9 ∧ carry (columnSum b B) 21=0 ∧
          backCarry (columnSum c C) (N+1) 21=0 ∧ backCarry (columnSum b B) (N+1) 21=1) ∨
       ((columnSum b B) 20=10 ∧ carry (columnSum b B) 21=1 ∧ backCarry (columnSum c C) (N+1) 21=1 ∧
          ff 20=backCarry (columnSum b B) (N+1) 21))) ∧ ((columnSum k K) 20=11 → (columnSum j J) 20=2 ∧ (columnSum c C) 20=5+backCarry (columnSum j J) (N+1) 21 ∧
      (columnSum b B) 20=11+2*backCarry (columnSum j J) (N+1) 21+backCarry (columnSum c C) (N+1) 21 ∧
      ff 20=2+4*backCarry (columnSum j J) (N+1) 21+2*backCarry (columnSum c C) (N+1) 21+backCarry (columnSum b B) (N+1) 21 ∧
      carry (columnSum k K) 21=1 ∧ carry (columnSum j J) 21=0 ∧
      carry (columnSum c C) 21=0 ∧ carry (columnSum b B) 21=1 ∧
      backCarry (columnSum k K) (N+1) 21=0 ∧ 2≤ff 20 ∧ ff 20≤9)) ∧ ff 20≤9 ∧
    (columnSum k K 20=9 →
      columnSum m N 20=8+9*backCarry (columnSum m N) N 20 ∧
      carry (columnSum m N) 21=backCarry (columnSum m N) N 20))) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    let vv := nextColumns ss ((U+3)+1)
    ss 16=4 → ff 18=4 →
    dd 19≠5 ∧ backCarry ff U 19=0 ∧ aa 19=13 ∧ ee 19=9 ∧
    carry ff 21=0 ∧ aa 20=ff 20+9 ∧ carry aa 21=1 ∧
    ee 20=ff 20+3+backCarry aa (U+1) 20 ∧
    ((dd 19=3 ∧ backCarry ee (U+2) 19=0 ∧ backCarry ee (U+2) 20=0 ∧ ff 20≤5) ∨
     (dd 19=4 ∧ backCarry ee (U+2) 19=1 ∧ backCarry ee (U+2) 20=1 ∧ 5≤ff 20)))) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    ss 16=4 → ff 18=4 →
    (dd 19=3 → backCarry dd (U+3) 20=1 ∧ 9≤dd 20) ∧
    (dd 19=4 → 5≤ff 20 ∧ aa 20=ff 20+9 ∧ ee 20=ff 20+4 ∧ dd 20+5=ff 20 ∧ dd 20≤4 ∧
    carry ff 21=0 ∧ carry aa 21=1 ∧ carry ee 21=1 ∧
    backCarry ff U 20=0 ∧ backCarry aa (U+1) 20=1 ∧ backCarry ee (U+2) 20=1 ∧
    carry dd 21=0 ∧ backCarry dd (U+3) 20=0))) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    let vv := nextColumns ss (U+4)
    ss 16=4 → ff 18=4 → dd 19=4 →
    7≤ff 20 ∧ ff 20≤9 ∧ 2≤dd 20 ∧ dd 20≤4 ∧
    uu 19=9 ∧ rr 19=18 ∧ qq 19=17 ∧ ss 19=9 ∧
    backCarry uu (U+3) 19=0 ∧ backCarry uu (U+3) 20=0 ∧
    backCarry rr (U+3) 20=1)) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    let vv := nextColumns ss (U+4)
    ss 16=4 → ff 18=4 → dd 19=3 →
    ff 20≤5 ∧ ff 20≠4)) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    let vv := nextColumns ss (U+4)

    ss 16=4 → ff 18=4 → dd 19=3 → (uu 18=2 ∧ uu 19=8 ∧ rr 18=4 ∧
    rr 19=16+backCarry uu (U+3) 20 ∧ qq 18=10 ∧
    qq 19=12+2*backCarry uu (U+3) 20+backCarry rr (U+3) 20 ∧
    ss 19=4+2*backCarry uu (U+3) 20+backCarry rr (U+3) 20 ∧
    4≤ss 19 ∧ ss 19≤7 ∧
    backCarry uu (U+3) 20≤1 ∧ backCarry rr (U+3) 20≤1 ∧
    carry dd 19=1 ∧ carry dd 20=0 ∧ backCarry dd (U+3) 19=0 ∧
    carry uu 19=0 ∧ carry uu 20=0 ∧ backCarry uu (U+3) 19=0 ∧
    carry rr 19=0 ∧ carry rr 20=1 ∧ backCarry rr (U+3) 19=1 ∧
    carry qq 19=1 ∧ carry qq 20=1 ∧ backCarry qq (U+3) 19=1) ∧
    ss 19≤6 ∧ (backCarry uu (U+3) 20=0 ∨ backCarry rr (U+3) 20=0))) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    let vv := nextColumns ss (U+4)

    ss 16=4 → ff 18=4 → dd 19=3 → 9≤dd 20 ∧ dd 20≤17 ∧
    (dd 20=17 →
      backCarry dd (U+3) 21=0 ∧ uu 20=14 ∧
      carry dd 21=1 ∧ carry uu 21=1 ∧
      backCarry uu (U+3) 20=1 ∧ backCarry rr (U+3) 20=0 ∧
      rr 20=8+backCarry uu (U+3) 21 ∧
      carry rr 21=backCarry uu (U+3) 21 ∧
      backCarry uu (U+3) 21+backCarry rr (U+3) 21≤1 ∧
      8≤rr 20 ∧ rr 20≤9))) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    let vv := nextColumns ss (U+4)

    ss 16=4 → ff 18=4 → dd 19=4 → ff 20=7 → (backCarry dd (U+3) 21=1 ∧ 9≤dd 21 ∧ uu 20=5 ∧
    rr 20=10+backCarry uu (U+3) 21 ∧
    qq 20=1+2*backCarry uu (U+3) 21+backCarry rr (U+3) 21 ∧
    ss 20=9+2*backCarry uu (U+3) 21+backCarry rr (U+3) 21 ∧
    carry qq 21=0 ∧ backCarry qq (U+3) 20=0) ∧ (carry aa 22=1 ∧ backCarry aa (U+1) 21=1 ∧
    carry ee 22=0 ∧ backCarry ee (U+2) 21=0 ∧
    ((ff 21=2 ∧ aa 21=9 ∧ ee 21=7 ∧ dd 21=9 ∧ carry ff 22=0 ∧ backCarry ff U 21=0) ∨
     (ff 21=3 ∧ aa 21=10 ∧ ee 21=8 ∧ dd 21=10 ∧ carry ff 22=0 ∧ backCarry ff U 21=0) ∨
     (ff 21=11 ∧ aa 21=9 ∧ ee 21=7 ∧ dd 21=9 ∧ carry ff 22=1 ∧ backCarry ff U 21=1) ∨
     (ff 21=12 ∧ aa 21=10 ∧ ee 21=8 ∧ dd 21=10 ∧ carry ff 22=1 ∧ backCarry ff U 21=1))))) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    let vv := nextColumns ss (U+4)

    ss 16=4 → ff 18=4 → dd 19=3 → dd 20=17 → ff 20=3 ∧ aa 20=12 ∧ ee 20=7 ∧ carry ee 21=0 ∧
    (carry ff 21=0 ∧ carry aa 21=1 ∧ carry ee 21=0 ∧
    backCarry aa (U+1) 21=0 ∧ 8≤dd 21 ∧ dd 21≤9 ∧
    ((aa 21=7 ∧ ee 21=10 ∧ dd 21=8 ∧
        carry aa 22=0 ∧ carry ee 22=1 ∧
        backCarry ee (U+2) 21=1 ∧
        ((ff 21=4 ∧ carry ff 22=0 ∧ backCarry ff U 21=0) ∨
         (ff 21=13 ∧ carry ff 22=1 ∧ backCarry ff U 21=1))) ∨
     (aa 21=8 ∧ ee 21=11 ∧ dd 21=9 ∧
        carry aa 22=0 ∧ carry ee 22=1 ∧
        backCarry ee (U+2) 21=1 ∧ backCarry dd (U+3) 22=0 ∧
        ((ff 21=5 ∧ carry ff 22=0 ∧ backCarry ff U 21=0) ∨
         (ff 21=14 ∧ carry ff 22=1 ∧ backCarry ff U 21=1))) ∨
     (aa 21=9 ∧ ee 21=2 ∧ dd 21=9 ∧
        carry aa 22=1 ∧ carry ee 22=0 ∧
        backCarry ee (U+2) 21=0 ∧
        backCarry aa (U+1) 22=0 ∧ backCarry dd (U+3) 22=0 ∧
        ((ff 21=6 ∧ carry ff 22=0 ∧ backCarry ff U 21=0) ∨
         (ff 21=15 ∧ carry ff 22=1 ∧ backCarry ff U 21=1))))))) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    let vv := nextColumns ss (U+4)

    ss 16=4 → ff 18=4 → dd 19=3 → dd 20=17 → dd 21=9 ∧ (ff 21=5 ∨ ff 21=6 ∨ ff 21=14 ∨ ff 21=15) ∧ ((aa 21=8 ∧ ee 21=11 ∧ dd 21=9 ∧
        carry aa 22=0 ∧ carry ee 22=1 ∧
        backCarry ee (U+2) 21=1 ∧ backCarry dd (U+3) 22=0 ∧
        ((ff 21=5 ∧ carry ff 22=0 ∧ backCarry ff U 21=0) ∨
         (ff 21=14 ∧ carry ff 22=1 ∧ backCarry ff U 21=1))) ∨
     (aa 21=9 ∧ ee 21=2 ∧ dd 21=9 ∧
        carry aa 22=1 ∧ carry ee 22=0 ∧
        backCarry ee (U+2) 21=0 ∧
        backCarry aa (U+1) 22=0 ∧ backCarry dd (U+3) 22=0 ∧
        ((ff 21=6 ∧ carry ff 22=0 ∧ backCarry ff U 21=0) ∨
         (ff 21=15 ∧ carry ff 22=1 ∧ backCarry ff U 21=1)))))) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    let vv := nextColumns ss (U+4)
    let mm := columnSum m N
    let kk := columnSum k K
    let jj := columnSum j J
    let cc := columnSum c C
    let bb := columnSum b B

    ss 16=4 → ff 18=4 → dd 19=4 → ff 20=7 → (carry kk 22=0 ∧ carry jj 22=1 ∧
    carry cc 22=0 ∧ carry bb 22=1 ∧
    ((ff 21=2 ∧ kk 21=5 ∧ jj 21=12 ∧ cc 21=5 ∧ bb 21=10 ∧
      backCarry kk (N+1) 22=1 ∧ backCarry jj (N+1) 22=1 ∧
      backCarry cc (N+1) 22=0 ∧ backCarry bb (N+1) 22=1) ∨
     (ff 21=3 ∧ kk 21=5 ∧ jj 21=12 ∧ cc 21=5 ∧ bb 21=11 ∧
      backCarry kk (N+1) 22=1 ∧ backCarry jj (N+1) 22=1 ∧
      backCarry cc (N+1) 22=1 ∧ backCarry bb (N+1) 22=0) ∨
     (ff 21=11 ∧ kk 21=6 ∧ jj 21=13 ∧ cc 21=7 ∧ bb 21=15 ∧
      backCarry kk (N+1) 22=0 ∧ backCarry jj (N+1) 22=1 ∧
      backCarry cc (N+1) 22=1 ∧ backCarry bb (N+1) 22=0) ∨
     (ff 21=12 ∧ kk 21=6 ∧ jj 21=13 ∧ cc 21=7 ∧ bb 21=15 ∧
      backCarry kk (N+1) 22=0 ∧ backCarry jj (N+1) 22=1 ∧
      backCarry cc (N+1) 22=1 ∧ backCarry bb (N+1) 22=1))) ∧ (mm 21=kk 21+10 ∧ carry mm 22=1 ∧
    ((kk 21=5 ∧ mm 21=15) ∨ (kk 21=6 ∧ mm 21=16))))) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    let vv := nextColumns ss (U+4)
    ss 16=4 → ff 18=4 → dd 19=4 → (uu 18=2 ∧ rr 18=4 ∧ qq 18=10 ∧
    carry dd 19=1 ∧ carry uu 19=0 ∧ carry rr 19=0 ∧
    backCarry dd (U+3) 18=1 ∧ backCarry dd (U+3) 19=0 ∧
    backCarry uu (U+3) 18=0 ∧ backCarry rr (U+3) 18=0) ∧ (ss 18=9 ∧ carry ss 18=1 ∧ carry ss 19=1 ∧ carry ss 20=1) ∧
    ss 20 % 5 ≠ 2 ∧
    (ff 20=7 → ss 20≤11 ∧
      (backCarry uu (U+3) 21=0 ∨ backCarry rr (U+3) 21=0)))) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    let vv := nextColumns ss (U+4)
    let mm := columnSum m N
    let kk := columnSum k K
    let jj := columnSum j J
    let cc := columnSum c C
    let bb := columnSum b B

    ss 16=4 → ff 18=4 → dd 19=3 → dd 20=17 →
    (carry kk 22=0 ∧ carry jj 22=0 ∧
    carry cc 22=0 ∧ carry bb 22=1 ∧ kk 21=1 ∧
    ((ff 21=5 ∧ jj 21=3 ∧ cc 21=6 ∧ bb 21=12 ∧
      backCarry kk (N+1) 22=0 ∧ backCarry jj (N+1) 22=0 ∧
      backCarry cc (N+1) 22=0 ∧ backCarry bb (N+1) 22=0) ∨
     (ff 21=6 ∧ jj 21=3 ∧ cc 21=6 ∧ bb 21=12 ∧
      backCarry kk (N+1) 22=0 ∧ backCarry jj (N+1) 22=0 ∧
      backCarry cc (N+1) 22=0 ∧ backCarry bb (N+1) 22=1) ∨
     (ff 21=14 ∧ jj 21=4 ∧ cc 21=8 ∧ bb 21=16 ∧
      backCarry kk (N+1) 22=1 ∧ backCarry jj (N+1) 22=0 ∧
      backCarry cc (N+1) 22=0 ∧ backCarry bb (N+1) 22=1) ∨
     (ff 21=15 ∧ jj 21=4 ∧ cc 21=8 ∧ bb 21=17 ∧
      backCarry kk (N+1) 22=1 ∧ backCarry jj (N+1) 22=0 ∧
      backCarry cc (N+1) 22=1 ∧ backCarry bb (N+1) 22=0))) ∧ (mm 21=11 ∧ carry mm 22=1))) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    let vv := nextColumns ss (U+4)
    ss 16=4 → ff 18=4 → dd 19=3 → dd 20=17 → uu 21=9 ∧ carry dd 22=1 ∧ backCarry dd (U+3) 22=0 ∧
    carry uu 22=1 ∧
    ((backCarry uu (U+3) 21=1 ∧ backCarry uu (U+3) 22=1 ∧ rr 21=0 ∧
      carry rr 21=1 ∧ carry rr 22=0 ∧ backCarry rr (U+3) 21=0 ∧
      qq 21=1+backCarry rr (U+3) 22 ∧ (qq 21=1 ∨ qq 21=2)) ∨
     (backCarry uu (U+3) 21=0 ∧ backCarry uu (U+3) 22=0 ∧ rr 21=9 ∧
      carry rr 21=0 ∧ carry rr 22=0 ∧ backCarry rr (U+3) 21=0 ∧
      backCarry rr (U+3) 22=0 ∧ qq 21=18) ∨
     (backCarry uu (U+3) 21=0 ∧ backCarry uu (U+3) 22=0 ∧ rr 21=9 ∧
      carry rr 21=0 ∧ carry rr 22=0 ∧ backCarry rr (U+3) 21=1 ∧
      backCarry rr (U+3) 22=1 ∧ qq 21=9)))) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    let vv := nextColumns ss (U+4)
    ss 16=4 → ff 18=4 → dd 19=3 → dd 20=17 → qq 19=14 ∧ ss 19=6 ∧
    (carry qq 20=1 ∧ carry qq 21=1 ∧
    backCarry qq (U+3) 19=1 ∧
    carry ss 20=0 ∧ backCarry ss ((U+3)+1) 19=0 ∧
    ((qq 20=9 ∧ (qq 21=1 ∨ qq 21=2) ∧
      carry qq 22=0 ∧ backCarry qq (U+3) 20=0 ∧
      backCarry qq (U+3) 21=0 ∧ ss 20=4 ∧ ss 21=qq 21+10 ∧
      carry ss 21=0 ∧ carry ss 22=1 ∧
      backCarry ss ((U+3)+1) 20=0 ∧ backCarry ss ((U+3)+1) 21=1) ∨
     (qq 20=17 ∧ qq 21=18 ∧
      carry qq 22=1 ∧ backCarry qq (U+3) 20=1 ∧
      backCarry qq (U+3) 21=1 ∧ ss 20=13 ∧ ss 21=17 ∧
      carry ss 21=1 ∧ carry ss 22=1 ∧
      backCarry ss ((U+3)+1) 20=1 ∧ backCarry ss ((U+3)+1) 21=1) ∨
     (qq 20=18 ∧ qq 21=9 ∧
      carry qq 22=1 ∧ backCarry qq (U+3) 20=1 ∧
      backCarry qq (U+3) 21=backCarry qq (U+3) 22 ∧
      ss 20=14 ∧ ss 21=8+backCarry qq (U+3) 21 ∧
      carry ss 21=1 ∧ carry ss 22=backCarry qq (U+3) 21 ∧
      backCarry ss ((U+3)+1) 20=1 ∧
      ((backCarry qq (U+3) 21=0 ∧ backCarry qq (U+3) 22=0 ∧
        ss 21=8 ∧ carry ss 22=0 ∧ backCarry ss ((U+3)+1) 21=0) ∨
       (backCarry qq (U+3) 21=1 ∧ backCarry qq (U+3) 22=1 ∧
        ss 21=9 ∧ carry ss 22=1 ∧
        backCarry ss ((U+3)+1) 21=backCarry ss ((U+3)+1) 22))))))) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    let vv := nextColumns ss (U+4)
    ss 16=4 → ff 18=4 → dd 19=3 → dd 20=17 → carry qq 20=1 ∧ carry qq 21=1 ∧
    backCarry qq (U+3) 19=1 ∧
    carry ss 20=0 ∧ backCarry ss ((U+3)+1) 19=0 ∧
    1≤(carry vv 20+backCarry vv ((U+3)+1) 21) ∧
    ((qq 20=9 ∧ qq 21=1 ∧
      carry qq 22=0 ∧ backCarry qq (U+3) 20=0 ∧
      backCarry qq (U+3) 21=0 ∧ ss 20=4 ∧ ss 21=11 ∧
      carry ss 21=0 ∧ carry ss 22=1 ∧
      backCarry ss ((U+3)+1) 20=0 ∧ backCarry ss ((U+3)+1) 21=1 ∧
      2*backCarry ss ((U+3)+1) 22+(carry vv 21+backCarry vv ((U+3)+1) 22)≤5) ∨
     (qq 20=9 ∧ qq 21=2 ∧
      carry qq 22=0 ∧ backCarry qq (U+3) 20=0 ∧
      backCarry qq (U+3) 21=0 ∧ ss 20=4 ∧ ss 21=12 ∧
      carry ss 21=0 ∧ carry ss 22=1 ∧
      backCarry ss ((U+3)+1) 20=0 ∧ backCarry ss ((U+3)+1) 21=1 ∧
      backCarry ss ((U+3)+1) 22=0 ∧ (carry vv 21+backCarry vv ((U+3)+1) 22)≤1) ∨
     (qq 20=18 ∧ qq 21=9 ∧
      carry qq 22=1 ∧ backCarry qq (U+3) 20=1 ∧
      backCarry qq (U+3) 21=1 ∧ backCarry qq (U+3) 22=1 ∧
      ss 20=14 ∧ ss 21=9 ∧
      carry ss 21=1 ∧ carry ss 22=1 ∧
      backCarry ss ((U+3)+1) 20=1 ∧ backCarry ss ((U+3)+1) 21=1 ∧
      backCarry ss ((U+3)+1) 22=1)))) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    let vv := nextColumns ss (U+4)
    let futureW := nextColumns vv ((U+3)+1)
    ss 16=4 → ff 18=4 → dd 19=3 → dd 20=17 → carry vv 20=1 ∧ carry vv 21=1 ∧ carry vv 22=0 ∧
    backCarry vv ((U+3)+1) 19=1 ∧ backCarry vv ((U+3)+1) 20=0 ∧
    backCarry vv ((U+3)+1) 21=0 ∧ vv 20=9 ∧ futureW 20=9 ∧
    ((ss 21=11 ∧ vv 19=12+carry ss 19 ∧
      vv 21=2+backCarry ss ((U+3)+1) 22 ∧
      futureW 21=5+2*backCarry ss ((U+3)+1) 22+backCarry vv ((U+3)+1) 22 ∧
      5≤futureW 21 ∧ futureW 21≤8) ∨
     (ss 21=12 ∧ vv 19=12+carry ss 19 ∧
      vv 21=4 ∧ backCarry vv ((U+3)+1) 22=0 ∧ futureW 21=9) ∨
     (ss 21=9 ∧ vv 19=13+carry ss 19 ∧
      vv 21=0 ∧ futureW 21=1+backCarry vv ((U+3)+1) 22 ∧
      1≤futureW 21 ∧ futureW 21≤2)))) ∧
    (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    let vv := nextColumns ss (U+4)
    let futureW := nextColumns vv ((U+3)+1)
    ss 16=4 → ff 18=4 → Admissible ((U+3)+1) futureW ∧
    (∀ i, i<(U+3)+1 → futureW i≤9) ∧
    (∀ i, i≤(U+3)+1 → carry futureW i=0) ∧
    (∀ i, i≤(U+3)+1 → backCarry futureW ((U+3)+1) i=0) ∧
    carry futureW ((U+3)+1)=0 ∧
    (∀ i, i<(U+3)+1 → output futureW i=output futureW (((U+3)+1)-1-i)))) ∧
    (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    let vv := nextColumns ss (U+4)
    ss 16=4 → ff 18=4 → dd 19=3 → dd 20=17 → carry qq 20=1 ∧
    carry qq 21=1 ∧
    backCarry qq (U+3) 19=1 ∧
    carry ss 20=0 ∧
    backCarry ss ((U+3)+1) 19=0 ∧
    1≤(carry vv 20+backCarry vv ((U+3)+1) 21) ∧
    ((qq 20=9 ∧ qq 21=1 ∧
      carry qq 22=0 ∧ backCarry qq (U+3) 20=0 ∧
      backCarry qq (U+3) 21=0 ∧ ss 20=4 ∧ ss 21=11 ∧
      carry ss 21=0 ∧ carry ss 22=1 ∧
      backCarry ss ((U+3)+1) 20=0 ∧ backCarry ss ((U+3)+1) 21=1 ∧
      2*backCarry ss ((U+3)+1) 22+(carry vv 21+backCarry vv ((U+3)+1) 22)≤5) ∨
     (qq 20=9 ∧ qq 21=2 ∧
      carry qq 22=0 ∧ backCarry qq (U+3) 20=0 ∧
      backCarry qq (U+3) 21=0 ∧ ss 20=4 ∧ ss 21=12 ∧
      carry ss 21=0 ∧ carry ss 22=1 ∧
      backCarry ss ((U+3)+1) 20=0 ∧ backCarry ss ((U+3)+1) 21=1 ∧
      backCarry ss ((U+3)+1) 22=0 ∧ (carry vv 21+backCarry vv ((U+3)+1) 22)≤1)))) ∧
    (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    let vv := nextColumns ss (U+4)
    ss 16=4 → ff 18=4 → dd 19=3 → dd 20=17 → carry qq 20=1 ∧
    carry qq 21=1 ∧
    backCarry qq (U+3) 19=1 ∧
    carry ss 20=0 ∧
    backCarry ss ((U+3)+1) 19=0 ∧
    1≤(carry vv 20+backCarry vv ((U+3)+1) 21) ∧
    (qq 20=9 ∧ qq 21=1 ∧
      carry qq 22=0 ∧ backCarry qq (U+3) 20=0 ∧
      backCarry qq (U+3) 21=0 ∧ ss 20=4 ∧ ss 21=11 ∧
      carry ss 21=0 ∧ carry ss 22=1 ∧
      backCarry ss ((U+3)+1) 20=0 ∧ backCarry ss ((U+3)+1) 21=1 ∧
      2*backCarry ss ((U+3)+1) 22+(carry vv 21+backCarry vv ((U+3)+1) 22)≤5))) ∧
    (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
        let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)

    ss 16=4 → ff 18=4 → dd 19=3 → dd 20=17 → (carry dd 22=1 ∧ carry uu 22=1 ∧ carry rr 22=0) ∧
    (backCarry dd (U+3) 22=0 ∧ backCarry uu (U+3) 22=1 ∧ backCarry rr (U+3) 22=0) ∧
    (9≤uu 22 ∧ uu 22≤14 ∧ rr 22≤9 ∧
    carry uu 23=1 ∧ carry rr 23=0 ∧
    rr 22+20=2*uu 22+1+backCarry uu (U+3) 23 ∧
    ((dd 22=4 ∧ carry dd 23=0 ∧ uu 22=9+backCarry dd (U+3) 23 ∧
        rr 22+1=2*backCarry dd (U+3) 23+backCarry uu (U+3) 23) ∨
     (dd 22=5 ∧ carry dd 23=0 ∧ uu 22=11+backCarry dd (U+3) 23 ∧
        rr 22=3+2*backCarry dd (U+3) 23+backCarry uu (U+3) 23) ∨
     (dd 22=6 ∧ carry dd 23=0 ∧ uu 22=13+backCarry dd (U+3) 23 ∧
        rr 22=7+2*backCarry dd (U+3) 23+backCarry uu (U+3) 23) ∨
     (dd 22=9 ∧ carry dd 23=1 ∧ backCarry dd (U+3) 23=0 ∧
        uu 22=9 ∧ rr 22=0 ∧ backCarry uu (U+3) 23=1))))) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    let vv := nextColumns ss (U+4)
    let mm := columnSum m N
    let kk := columnSum k K
    let jj := columnSum j J
    let cc := columnSum c C
    let bb := columnSum b B

    ss 16=4 → ff 18=4 → dd 19=3 → dd 20=17 →
    (carry ee 23=1 ∧ backCarry ee ((N+1)+2) 22=1 ∧
    ((ff 22=0 ∧ aa 22=5 ∧ ee 22=13 ∧ dd 22=6 ∧ carry ff 23=0 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=0 ∧ backCarry aa ((N+1)+1) 22=0 ∧ (ff 21=5 ∨ ff 21=14)) ∨
      (ff 22=3 ∧ aa 22=8 ∧ ee 22=16 ∧ dd 22=9 ∧ carry ff 23=0 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=0 ∧ backCarry aa ((N+1)+1) 22=0 ∧ (ff 21=5 ∨ ff 21=14)) ∨
      (ff 22=7 ∧ aa 22=12 ∧ ee 22=11 ∧ dd 22=4 ∧ carry ff 23=0 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=1 ∧ backCarry aa ((N+1)+1) 22=1 ∧ (ff 21=5 ∨ ff 21=14)) ∨
      (ff 22=8 ∧ aa 22=13 ∧ ee 22=12 ∧ dd 22=5 ∧ carry ff 23=0 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=1 ∧ backCarry aa ((N+1)+1) 22=1 ∧ (ff 21=5 ∨ ff 21=14)) ∨
      (ff 22=9 ∧ aa 22=14 ∧ ee 22=13 ∧ dd 22=6 ∧ carry ff 23=0 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=1 ∧ backCarry aa ((N+1)+1) 22=1 ∧ (ff 21=5) ∧ backCarry ff (N+1) 23=0) ∨
      (ff 22=12 ∧ aa 22=8 ∧ ee 22=16 ∧ dd 22=9 ∧ carry ff 23=1 ∧ backCarry ff (N+1) 22=1 ∧ carry aa 23=0 ∧ backCarry aa ((N+1)+1) 22=0 ∧ (ff 21=5 ∨ ff 21=14)) ∨
      (ff 22=16 ∧ aa 22=12 ∧ ee 22=11 ∧ dd 22=4 ∧ carry ff 23=1 ∧ backCarry ff (N+1) 22=1 ∧ carry aa 23=1 ∧ backCarry aa ((N+1)+1) 22=1 ∧ (ff 21=5 ∨ ff 21=14)) ∨
      (ff 22=17 ∧ aa 22=13 ∧ ee 22=12 ∧ dd 22=5 ∧ carry ff 23=1 ∧ backCarry ff (N+1) 22=1 ∧ carry aa 23=1 ∧ backCarry aa ((N+1)+1) 22=1 ∧ (ff 21=5 ∨ ff 21=14)) ∨
      (ff 22=18 ∧ aa 22=14 ∧ ee 22=13 ∧ dd 22=6 ∧ carry ff 23=1 ∧ backCarry ff (N+1) 22=1 ∧ carry aa 23=1 ∧ backCarry aa ((N+1)+1) 22=1 ∧ (ff 21=5 ∨ ff 21=14)) ∨
      (ff 22=9 ∧ aa 22=4 ∧ ee 22=12 ∧ dd 22=5 ∧ carry ff 23=1 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=0 ∧ backCarry aa ((N+1)+1) 22=0 ∧ (ff 21=14) ∧ backCarry ff (N+1) 23=0) ∨
      (ff 22=9 ∧ aa 22=5 ∧ ee 22=13 ∧ dd 22=6 ∧ carry ff 23=1 ∧ backCarry ff (N+1) 22=1 ∧ carry aa 23=0 ∧ backCarry aa ((N+1)+1) 22=0 ∧ (ff 21=14) ∧ backCarry ff (N+1) 23=1) ∨
      (ff 22=0 ∧ aa 22=6 ∧ ee 22=16 ∧ dd 22=9 ∧ carry ff 23=0 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=0 ∧ backCarry aa ((N+1)+1) 22=0 ∧ (ff 21=6 ∨ ff 21=15)) ∨
      (ff 22=9 ∧ aa 22=6 ∧ ee 22=16 ∧ dd 22=9 ∧ carry ff 23=1 ∧ backCarry ff (N+1) 22=1 ∧ carry aa 23=0 ∧ backCarry aa ((N+1)+1) 22=0 ∧ (ff 21=15) ∧ backCarry ff (N+1) 23=1))) ∧
    ((ff 21=5 ∧ mm 22=9 ∧ kk 22=1 ∧ jj 22=2 ∧ cc 22=4 ∧ bb 22=8 ∧ ff 22=17 ∧ aa 22=13 ∧ ee 22=12 ∧ dd 22=5 ∧ carry ff 23=1 ∧ backCarry ff (N+1) 22=1 ∧ carry aa 23=1 ∧ backCarry aa (N+2) 22=1 ∧ carry mm 23=1 ∧ backCarry mm N 22=0 ∧ carry kk 23=0 ∧ carry jj 23=0 ∧ carry cc 23=0 ∧ carry bb 23=0 ∧ backCarry kk (N+1) 23=0 ∧ backCarry jj (N+1) 23=0 ∧ backCarry cc (N+1) 23=0 ∧ backCarry bb (N+1) 23=0 ∧ backCarry mm N 23=0) ∨
      (ff 21=5 ∧ mm 22=9 ∧ kk 22=1 ∧ jj 22=2 ∧ cc 22=4 ∧ bb 22=9 ∧ ff 22=9 ∧ aa 22=14 ∧ ee 22=13 ∧ dd 22=6 ∧ carry ff 23=0 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=1 ∧ backCarry aa (N+2) 22=1 ∧ carry mm 23=1 ∧ backCarry mm N 22=0 ∧ carry kk 23=0 ∧ carry jj 23=0 ∧ carry cc 23=0 ∧ carry bb 23=1 ∧ backCarry kk (N+1) 23=0 ∧ backCarry jj (N+1) 23=0 ∧ backCarry cc (N+1) 23=1 ∧ backCarry bb (N+1) 23=0 ∧ backCarry mm N 23=0 ∧ backCarry ff (N+1) 23=0) ∨
      (ff 21=5 ∧ mm 22=9 ∧ kk 22=1 ∧ jj 22=2 ∧ cc 22=4 ∧ bb 22=8 ∧ ff 22=18 ∧ aa 22=14 ∧ ee 22=13 ∧ dd 22=6 ∧ carry ff 23=1 ∧ backCarry ff (N+1) 22=1 ∧ carry aa 23=1 ∧ backCarry aa (N+2) 22=1 ∧ carry mm 23=1 ∧ backCarry mm N 22=0 ∧ carry kk 23=0 ∧ carry jj 23=0 ∧ carry cc 23=0 ∧ carry bb 23=0 ∧ backCarry kk (N+1) 23=0 ∧ backCarry jj (N+1) 23=0 ∧ backCarry cc (N+1) 23=0 ∧ backCarry bb (N+1) 23=1 ∧ backCarry mm N 23=0) ∨
      (ff 21=6 ∧ mm 22=9 ∧ kk 22=1 ∧ jj 22=2 ∧ cc 22=4 ∧ bb 22=9 ∧ ff 22=0 ∧ aa 22=6 ∧ ee 22=16 ∧ dd 22=9 ∧ carry ff 23=0 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=0 ∧ backCarry aa (N+2) 22=0 ∧ carry mm 23=1 ∧ backCarry mm N 22=0 ∧ carry kk 23=0 ∧ carry jj 23=0 ∧ carry cc 23=0 ∧ carry bb 23=1 ∧ backCarry kk (N+1) 23=0 ∧ backCarry jj (N+1) 23=0 ∧ backCarry cc (N+1) 23=1 ∧ backCarry bb (N+1) 23=1 ∧ backCarry mm N 23=0) ∨
      (ff 21=14 ∧ mm 22=18 ∧ kk 22=11 ∧ jj 22=3 ∧ cc 22=7 ∧ bb 22=14 ∧ ff 22=9 ∧ aa 22=4 ∧ ee 22=12 ∧ dd 22=5 ∧ carry ff 23=1 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=0 ∧ backCarry aa (N+2) 22=0 ∧ carry mm 23=1 ∧ backCarry mm N 22=1 ∧ carry kk 23=1 ∧ carry jj 23=0 ∧ carry cc 23=0 ∧ carry bb 23=1 ∧ backCarry kk (N+1) 23=1 ∧ backCarry jj (N+1) 23=1 ∧ backCarry cc (N+1) 23=0 ∧ backCarry bb (N+1) 23=0 ∧ backCarry ff (N+1) 23=0) ∨
      (ff 21=14 ∧ mm 22=18 ∧ kk 22=11 ∧ jj 22=3 ∧ cc 22=7 ∧ bb 22=14 ∧ ff 22=9 ∧ aa 22=5 ∧ ee 22=13 ∧ dd 22=6 ∧ carry ff 23=1 ∧ backCarry ff (N+1) 22=1 ∧ carry aa 23=0 ∧ backCarry aa (N+2) 22=0 ∧ carry mm 23=1 ∧ backCarry mm N 22=1 ∧ carry kk 23=1 ∧ carry jj 23=0 ∧ carry cc 23=0 ∧ carry bb 23=1 ∧ backCarry kk (N+1) 23=1 ∧ backCarry jj (N+1) 23=1 ∧ backCarry cc (N+1) 23=0 ∧ backCarry bb (N+1) 23=0 ∧ backCarry ff (N+1) 23=1) ∨
      (ff 21=14 ∧ mm 22=18 ∧ kk 22=11 ∧ jj 22=3 ∧ cc 22=6 ∧ bb 22=13 ∧ ff 22=7 ∧ aa 22=12 ∧ ee 22=11 ∧ dd 22=4 ∧ carry ff 23=0 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=1 ∧ backCarry aa (N+2) 22=1 ∧ carry mm 23=1 ∧ backCarry mm N 22=1 ∧ carry kk 23=1 ∧ carry jj 23=0 ∧ carry cc 23=0 ∧ carry bb 23=1 ∧ backCarry kk (N+1) 23=1 ∧ backCarry jj (N+1) 23=0 ∧ backCarry cc (N+1) 23=1 ∧ backCarry bb (N+1) 23=0) ∨
      (ff 21=14 ∧ mm 22=18 ∧ kk 22=11 ∧ jj 22=2 ∧ cc 22=5 ∧ bb 22=11 ∧ ff 22=3 ∧ aa 22=8 ∧ ee 22=16 ∧ dd 22=9 ∧ carry ff 23=0 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=0 ∧ backCarry aa (N+2) 22=0 ∧ carry mm 23=1 ∧ backCarry mm N 22=1 ∧ carry kk 23=1 ∧ carry jj 23=0 ∧ carry cc 23=0 ∧ carry bb 23=1 ∧ backCarry kk (N+1) 23=0 ∧ backCarry jj (N+1) 23=1 ∧ backCarry cc (N+1) 23=1 ∧ backCarry bb (N+1) 23=0) ∨
      (ff 21=14 ∧ mm 22=18 ∧ kk 22=11 ∧ jj 22=2 ∧ cc 22=4 ∧ bb 22=9 ∧ ff 22=0 ∧ aa 22=5 ∧ ee 22=13 ∧ dd 22=6 ∧ carry ff 23=0 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=0 ∧ backCarry aa (N+2) 22=0 ∧ carry mm 23=1 ∧ backCarry mm N 22=1 ∧ carry kk 23=1 ∧ carry jj 23=0 ∧ carry cc 23=0 ∧ carry bb 23=1 ∧ backCarry kk (N+1) 23=0 ∧ backCarry jj (N+1) 23=0 ∧ backCarry cc (N+1) 23=1 ∧ backCarry bb (N+1) 23=1) ∨
      (ff 21=14 ∧ mm 22=18 ∧ kk 22=11 ∧ jj 22=3 ∧ cc 22=6 ∧ bb 22=13 ∧ ff 22=8 ∧ aa 22=13 ∧ ee 22=12 ∧ dd 22=5 ∧ carry ff 23=0 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=1 ∧ backCarry aa (N+2) 22=1 ∧ carry mm 23=1 ∧ backCarry mm N 22=1 ∧ carry kk 23=1 ∧ carry jj 23=0 ∧ carry cc 23=0 ∧ carry bb 23=1 ∧ backCarry kk (N+1) 23=1 ∧ backCarry jj (N+1) 23=0 ∧ backCarry cc (N+1) 23=1 ∧ backCarry bb (N+1) 23=1) ∨
      (ff 21=14 ∧ mm 22=18 ∧ kk 22=11 ∧ jj 22=3 ∧ cc 22=7 ∧ bb 22=15 ∧ ff 22=12 ∧ aa 22=8 ∧ ee 22=16 ∧ dd 22=9 ∧ carry ff 23=1 ∧ backCarry ff (N+1) 22=1 ∧ carry aa 23=0 ∧ backCarry aa (N+2) 22=0 ∧ carry mm 23=1 ∧ backCarry mm N 22=1 ∧ carry kk 23=1 ∧ carry jj 23=0 ∧ carry cc 23=0 ∧ carry bb 23=1 ∧ backCarry kk (N+1) 23=1 ∧ backCarry jj (N+1) 23=1 ∧ backCarry cc (N+1) 23=1 ∧ backCarry bb (N+1) 23=1))))) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    let vv := nextColumns ss (U+4)
    let mm := columnSum m N
    let kk := columnSum k K
    let jj := columnSum j J
    let cc := columnSum c C
    let bb := columnSum b B

    ss 16=4 → ff 18=4 → dd 19=3 → dd 20=17 →
    ((carry ee 23=1 ∧ backCarry ee ((N+1)+2) 22=1 ∧
    ((ff 22=0 ∧ aa 22=5 ∧ ee 22=13 ∧ dd 22=6 ∧ carry ff 23=0 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=0 ∧ backCarry aa ((N+1)+1) 22=0 ∧ (ff 21=5 ∨ ff 21=14)) ∨
      (ff 22=3 ∧ aa 22=8 ∧ ee 22=16 ∧ dd 22=9 ∧ carry ff 23=0 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=0 ∧ backCarry aa ((N+1)+1) 22=0 ∧ (ff 21=5 ∨ ff 21=14)) ∨
      (ff 22=7 ∧ aa 22=12 ∧ ee 22=11 ∧ dd 22=4 ∧ carry ff 23=0 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=1 ∧ backCarry aa ((N+1)+1) 22=1 ∧ (ff 21=5 ∨ ff 21=14)) ∨
      (ff 22=8 ∧ aa 22=13 ∧ ee 22=12 ∧ dd 22=5 ∧ carry ff 23=0 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=1 ∧ backCarry aa ((N+1)+1) 22=1 ∧ (ff 21=5 ∨ ff 21=14)) ∨
      (ff 22=9 ∧ aa 22=14 ∧ ee 22=13 ∧ dd 22=6 ∧ carry ff 23=0 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=1 ∧ backCarry aa ((N+1)+1) 22=1 ∧ (ff 21=5) ∧ backCarry ff (N+1) 23=0) ∨
      (ff 22=12 ∧ aa 22=8 ∧ ee 22=16 ∧ dd 22=9 ∧ carry ff 23=1 ∧ backCarry ff (N+1) 22=1 ∧ carry aa 23=0 ∧ backCarry aa ((N+1)+1) 22=0 ∧ (ff 21=5 ∨ ff 21=14)) ∨
      (ff 22=16 ∧ aa 22=12 ∧ ee 22=11 ∧ dd 22=4 ∧ carry ff 23=1 ∧ backCarry ff (N+1) 22=1 ∧ carry aa 23=1 ∧ backCarry aa ((N+1)+1) 22=1 ∧ (ff 21=5 ∨ ff 21=14)) ∨
      (ff 22=17 ∧ aa 22=13 ∧ ee 22=12 ∧ dd 22=5 ∧ carry ff 23=1 ∧ backCarry ff (N+1) 22=1 ∧ carry aa 23=1 ∧ backCarry aa ((N+1)+1) 22=1 ∧ (ff 21=5 ∨ ff 21=14)) ∨
      (ff 22=18 ∧ aa 22=14 ∧ ee 22=13 ∧ dd 22=6 ∧ carry ff 23=1 ∧ backCarry ff (N+1) 22=1 ∧ carry aa 23=1 ∧ backCarry aa ((N+1)+1) 22=1 ∧ (ff 21=5 ∨ ff 21=14)) ∨
      (ff 22=9 ∧ aa 22=4 ∧ ee 22=12 ∧ dd 22=5 ∧ carry ff 23=1 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=0 ∧ backCarry aa ((N+1)+1) 22=0 ∧ (ff 21=14) ∧ backCarry ff (N+1) 23=0) ∨
      (ff 22=9 ∧ aa 22=5 ∧ ee 22=13 ∧ dd 22=6 ∧ carry ff 23=1 ∧ backCarry ff (N+1) 22=1 ∧ carry aa 23=0 ∧ backCarry aa ((N+1)+1) 22=0 ∧ (ff 21=14) ∧ backCarry ff (N+1) 23=1) ∨
      (ff 22=0 ∧ aa 22=6 ∧ ee 22=16 ∧ dd 22=9 ∧ carry ff 23=0 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=0 ∧ backCarry aa ((N+1)+1) 22=0 ∧ (ff 21=6 ∨ ff 21=15)) ∨
      (ff 22=9 ∧ aa 22=6 ∧ ee 22=16 ∧ dd 22=9 ∧ carry ff 23=1 ∧ backCarry ff (N+1) 22=1 ∧ carry aa 23=0 ∧ backCarry aa ((N+1)+1) 22=0 ∧ (ff 21=15) ∧ backCarry ff (N+1) 23=1))) ∧
    ((ff 21=5 ∧ mm 22=9 ∧ kk 22=1 ∧ jj 22=2 ∧ cc 22=4 ∧ bb 22=8 ∧ ff 22=17 ∧ aa 22=13 ∧ ee 22=12 ∧ dd 22=5 ∧ carry ff 23=1 ∧ backCarry ff (N+1) 22=1 ∧ carry aa 23=1 ∧ backCarry aa (N+2) 22=1 ∧ carry mm 23=1 ∧ backCarry mm N 22=0 ∧ carry kk 23=0 ∧ carry jj 23=0 ∧ carry cc 23=0 ∧ carry bb 23=0 ∧ backCarry kk (N+1) 23=0 ∧ backCarry jj (N+1) 23=0 ∧ backCarry cc (N+1) 23=0 ∧ backCarry bb (N+1) 23=0 ∧ backCarry mm N 23=0) ∨
      (ff 21=5 ∧ mm 22=9 ∧ kk 22=1 ∧ jj 22=2 ∧ cc 22=4 ∧ bb 22=9 ∧ ff 22=9 ∧ aa 22=14 ∧ ee 22=13 ∧ dd 22=6 ∧ carry ff 23=0 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=1 ∧ backCarry aa (N+2) 22=1 ∧ carry mm 23=1 ∧ backCarry mm N 22=0 ∧ carry kk 23=0 ∧ carry jj 23=0 ∧ carry cc 23=0 ∧ carry bb 23=1 ∧ backCarry kk (N+1) 23=0 ∧ backCarry jj (N+1) 23=0 ∧ backCarry cc (N+1) 23=1 ∧ backCarry bb (N+1) 23=0 ∧ backCarry mm N 23=0 ∧ backCarry ff (N+1) 23=0) ∨
      (ff 21=5 ∧ mm 22=9 ∧ kk 22=1 ∧ jj 22=2 ∧ cc 22=4 ∧ bb 22=8 ∧ ff 22=18 ∧ aa 22=14 ∧ ee 22=13 ∧ dd 22=6 ∧ carry ff 23=1 ∧ backCarry ff (N+1) 22=1 ∧ carry aa 23=1 ∧ backCarry aa (N+2) 22=1 ∧ carry mm 23=1 ∧ backCarry mm N 22=0 ∧ carry kk 23=0 ∧ carry jj 23=0 ∧ carry cc 23=0 ∧ carry bb 23=0 ∧ backCarry kk (N+1) 23=0 ∧ backCarry jj (N+1) 23=0 ∧ backCarry cc (N+1) 23=0 ∧ backCarry bb (N+1) 23=1 ∧ backCarry mm N 23=0) ∨
      (ff 21=6 ∧ mm 22=9 ∧ kk 22=1 ∧ jj 22=2 ∧ cc 22=4 ∧ bb 22=9 ∧ ff 22=0 ∧ aa 22=6 ∧ ee 22=16 ∧ dd 22=9 ∧ carry ff 23=0 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=0 ∧ backCarry aa (N+2) 22=0 ∧ carry mm 23=1 ∧ backCarry mm N 22=0 ∧ carry kk 23=0 ∧ carry jj 23=0 ∧ carry cc 23=0 ∧ carry bb 23=1 ∧ backCarry kk (N+1) 23=0 ∧ backCarry jj (N+1) 23=0 ∧ backCarry cc (N+1) 23=1 ∧ backCarry bb (N+1) 23=1 ∧ backCarry mm N 23=0) ∨
      (ff 21=14 ∧ mm 22=18 ∧ kk 22=11 ∧ jj 22=3 ∧ cc 22=7 ∧ bb 22=14 ∧ ff 22=9 ∧ aa 22=4 ∧ ee 22=12 ∧ dd 22=5 ∧ carry ff 23=1 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=0 ∧ backCarry aa (N+2) 22=0 ∧ carry mm 23=1 ∧ backCarry mm N 22=1 ∧ carry kk 23=1 ∧ carry jj 23=0 ∧ carry cc 23=0 ∧ carry bb 23=1 ∧ backCarry kk (N+1) 23=1 ∧ backCarry jj (N+1) 23=1 ∧ backCarry cc (N+1) 23=0 ∧ backCarry bb (N+1) 23=0 ∧ backCarry ff (N+1) 23=0) ∨
      (ff 21=14 ∧ mm 22=18 ∧ kk 22=11 ∧ jj 22=3 ∧ cc 22=7 ∧ bb 22=14 ∧ ff 22=9 ∧ aa 22=5 ∧ ee 22=13 ∧ dd 22=6 ∧ carry ff 23=1 ∧ backCarry ff (N+1) 22=1 ∧ carry aa 23=0 ∧ backCarry aa (N+2) 22=0 ∧ carry mm 23=1 ∧ backCarry mm N 22=1 ∧ carry kk 23=1 ∧ carry jj 23=0 ∧ carry cc 23=0 ∧ carry bb 23=1 ∧ backCarry kk (N+1) 23=1 ∧ backCarry jj (N+1) 23=1 ∧ backCarry cc (N+1) 23=0 ∧ backCarry bb (N+1) 23=0 ∧ backCarry ff (N+1) 23=1) ∨
      (ff 21=14 ∧ mm 22=18 ∧ kk 22=11 ∧ jj 22=3 ∧ cc 22=6 ∧ bb 22=13 ∧ ff 22=7 ∧ aa 22=12 ∧ ee 22=11 ∧ dd 22=4 ∧ carry ff 23=0 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=1 ∧ backCarry aa (N+2) 22=1 ∧ carry mm 23=1 ∧ backCarry mm N 22=1 ∧ carry kk 23=1 ∧ carry jj 23=0 ∧ carry cc 23=0 ∧ carry bb 23=1 ∧ backCarry kk (N+1) 23=1 ∧ backCarry jj (N+1) 23=0 ∧ backCarry cc (N+1) 23=1 ∧ backCarry bb (N+1) 23=0) ∨
      (ff 21=14 ∧ mm 22=18 ∧ kk 22=11 ∧ jj 22=2 ∧ cc 22=5 ∧ bb 22=11 ∧ ff 22=3 ∧ aa 22=8 ∧ ee 22=16 ∧ dd 22=9 ∧ carry ff 23=0 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=0 ∧ backCarry aa (N+2) 22=0 ∧ carry mm 23=1 ∧ backCarry mm N 22=1 ∧ carry kk 23=1 ∧ carry jj 23=0 ∧ carry cc 23=0 ∧ carry bb 23=1 ∧ backCarry kk (N+1) 23=0 ∧ backCarry jj (N+1) 23=1 ∧ backCarry cc (N+1) 23=1 ∧ backCarry bb (N+1) 23=0) ∨
      (ff 21=14 ∧ mm 22=18 ∧ kk 22=11 ∧ jj 22=2 ∧ cc 22=4 ∧ bb 22=9 ∧ ff 22=0 ∧ aa 22=5 ∧ ee 22=13 ∧ dd 22=6 ∧ carry ff 23=0 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=0 ∧ backCarry aa (N+2) 22=0 ∧ carry mm 23=1 ∧ backCarry mm N 22=1 ∧ carry kk 23=1 ∧ carry jj 23=0 ∧ carry cc 23=0 ∧ carry bb 23=1 ∧ backCarry kk (N+1) 23=0 ∧ backCarry jj (N+1) 23=0 ∧ backCarry cc (N+1) 23=1 ∧ backCarry bb (N+1) 23=1) ∨
      (ff 21=14 ∧ mm 22=18 ∧ kk 22=11 ∧ jj 22=3 ∧ cc 22=6 ∧ bb 22=13 ∧ ff 22=8 ∧ aa 22=13 ∧ ee 22=12 ∧ dd 22=5 ∧ carry ff 23=0 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=1 ∧ backCarry aa (N+2) 22=1 ∧ carry mm 23=1 ∧ backCarry mm N 22=1 ∧ carry kk 23=1 ∧ carry jj 23=0 ∧ carry cc 23=0 ∧ carry bb 23=1 ∧ backCarry kk (N+1) 23=1 ∧ backCarry jj (N+1) 23=0 ∧ backCarry cc (N+1) 23=1 ∧ backCarry bb (N+1) 23=1) ∨
      (ff 21=14 ∧ mm 22=18 ∧ kk 22=11 ∧ jj 22=3 ∧ cc 22=7 ∧ bb 22=15 ∧ ff 22=12 ∧ aa 22=8 ∧ ee 22=16 ∧ dd 22=9 ∧ carry ff 23=1 ∧ backCarry ff (N+1) 22=1 ∧ carry aa 23=0 ∧ backCarry aa (N+2) 22=0 ∧ carry mm 23=1 ∧ backCarry mm N 22=1 ∧ carry kk 23=1 ∧ carry jj 23=0 ∧ carry cc 23=0 ∧ carry bb 23=1 ∧ backCarry kk (N+1) 23=1 ∧ backCarry jj (N+1) 23=1 ∧ backCarry cc (N+1) 23=1 ∧ backCarry bb (N+1) 23=1))) ∧
    (ff 21=14 ∧ mm 22=18 ∧ kk 22=11 ∧
    carry mm 23=1 ∧ backCarry mm N 22=1 ∧
    carry kk 23=1 ∧ carry jj 23=0 ∧
    carry cc 23=0 ∧ carry bb 23=1 ∧
    (ff 22=0 ∨ ff 22=3 ∨ ff 22=7 ∨ ff 22=8 ∨ ff 22=9 ∨ ff 22=12)))) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    let vv := nextColumns ss (U+4)
    let futureW := nextColumns vv ((U+3)+1)
    ss 16=4 → ff 18=4 → dd 19=3 → dd 20=17 → (((9≤uu 22 ∧ uu 22≤14 ∧ rr 22≤9 ∧
    carry uu 23=1 ∧ carry rr 23=0 ∧
    rr 22+20=2*uu 22+1+backCarry uu (U+3) 23 ∧
    ((dd 22=4 ∧ carry dd 23=0 ∧ uu 22=9+backCarry dd (U+3) 23 ∧
        rr 22+1=2*backCarry dd (U+3) 23+backCarry uu (U+3) 23) ∨
     (dd 22=5 ∧ carry dd 23=0 ∧ uu 22=11+backCarry dd (U+3) 23 ∧
        rr 22=3+2*backCarry dd (U+3) 23+backCarry uu (U+3) 23) ∨
     (dd 22=6 ∧ carry dd 23=0 ∧ uu 22=13+backCarry dd (U+3) 23 ∧
        rr 22=7+2*backCarry dd (U+3) 23+backCarry uu (U+3) 23) ∨
     (dd 22=9 ∧ carry dd 23=1 ∧ backCarry dd (U+3) 23=0 ∧
        uu 22=9 ∧ rr 22=0 ∧ backCarry uu (U+3) 23=1))) ∧
    (1≤ss 22 ∧ ss 22≤11 ∧ futureW 22≤9 ∧
    (qq 22=0 ∨ qq 22=3 ∨ qq 22=4 ∨ qq 22=5 ∨ qq 22=8 ∨ qq 22=9 ∨
      qq 22=12 ∨ qq 22=13 ∨ qq 22=14 ∨ qq 22=17 ∨ qq 22=18) ∧
    (carry qq 23=0 → 22+1<(U+3)) ∧
    ((ss 22≤10 ∧ carry qq 23=backCarry qq (U+3) 22 ∧
        qq 22+1=ss 22+9*backCarry qq (U+3) 22 ∧
        (ss 22=1 → qq 22=0 ∧ carry qq 23=0 ∧ backCarry qq (U+3) 22=0) ∧
        (ss 22=10 → backCarry qq (U+3) 22=0 → backCarry qq (U+3) 23=0)) ∨
      (ss 22=11 ∧ qq 22=9 ∧ carry qq 23=0 ∧
        backCarry qq (U+3) 22=1 ∧ backCarry qq (U+3) 23=1)) ∧
    ((backCarry ss ((U+3)+1) 22=0 ∧ backCarry vv ((U+3)+1) 22=0 ∧
        ss 22=1 ∧ carry ss 23=0 ∧ carry vv 23=0 ∧
        vv 22=3+backCarry ss ((U+3)+1) 23 ∧
        futureW 22=6+2*backCarry ss ((U+3)+1) 23+backCarry vv ((U+3)+1) 23) ∨
      (backCarry ss ((U+3)+1) 22=0 ∧ backCarry vv ((U+3)+1) 22=1 ∧
        ((ss 22=4 ∧ carry ss 23=0 ∧
          ((backCarry ss ((U+3)+1) 23=0 ∧ backCarry vv ((U+3)+1) 23=1 ∧
              vv 22=9 ∧ carry vv 23=0 ∧ futureW 22=9) ∨
           (backCarry ss ((U+3)+1) 23=1 ∧ vv 22=10 ∧
              carry vv 23=1 ∧ futureW 22=backCarry vv ((U+3)+1) 23))) ∨
         (ss 22=5 ∧ carry ss 23=0 ∧ carry vv 23=1 ∧
            vv 22=11+backCarry ss ((U+3)+1) 23 ∧
            futureW 22=2+2*backCarry ss ((U+3)+1) 23+backCarry vv ((U+3)+1) 23) ∨
         (ss 22=6 ∧ carry ss 23=0 ∧ carry vv 23=1 ∧
            vv 22=13+backCarry ss ((U+3)+1) 23 ∧
            futureW 22=6+2*backCarry ss ((U+3)+1) 23+backCarry vv ((U+3)+1) 23) ∨
         (ss 22=9 ∧ carry ss 23=1 ∧ carry vv 23=0 ∧
            backCarry ss ((U+3)+1) 23=0 ∧ backCarry vv ((U+3)+1) 23=1 ∧
            vv 22=9 ∧ futureW 22=9))) ∨
      (backCarry ss ((U+3)+1) 22=1 ∧ backCarry vv ((U+3)+1) 22=0 ∧
        ((ss 22=9 ∧ carry ss 23=1 ∧ carry vv 23=0 ∧
            backCarry ss ((U+3)+1) 23=1 ∧ vv 22=0 ∧
            futureW 22=backCarry vv ((U+3)+1) 23) ∨
         (ss 22=10 ∧ carry ss 23=1 ∧ carry vv 23=0 ∧
            vv 22=1+backCarry ss ((U+3)+1) 23 ∧
            futureW 22=2+2*backCarry ss ((U+3)+1) 23+backCarry vv ((U+3)+1) 23) ∨
         (ss 22=11 ∧ carry ss 23=1 ∧ carry vv 23=0 ∧
            vv 22=3+backCarry ss ((U+3)+1) 23 ∧
            futureW 22=6+2*backCarry ss ((U+3)+1) 23+backCarry vv ((U+3)+1) 23))))) ∧
    qq 22=2*rr 22+backCarry rr (U+3) 23 ∧
    (dd 22=5 → backCarry uu (U+3) 23=1) ∧
    ((dd 22=4 ∧ uu 22=9 ∧ rr 22=0 ∧ qq 22=0 ∧ ss 22=1 ∧ carry dd 23=0 ∧ carry qq 23=0 ∧ backCarry qq (U+3) 22=0 ∧ backCarry dd (U+3) 23=0 ∧ backCarry uu (U+3) 23=1 ∧ backCarry rr (U+3) 23=0) ∨
      (dd 22=4 ∧ uu 22=10 ∧ rr 22=1 ∧ qq 22=3 ∧ ss 22=4 ∧ carry dd 23=0 ∧ carry qq 23=0 ∧ backCarry qq (U+3) 22=0 ∧ backCarry dd (U+3) 23=1 ∧ backCarry uu (U+3) 23=0 ∧ backCarry rr (U+3) 23=1) ∨
      (dd 22=4 ∧ uu 22=10 ∧ rr 22=2 ∧ qq 22=4 ∧ ss 22=5 ∧ carry dd 23=0 ∧ carry qq 23=0 ∧ backCarry qq (U+3) 22=0 ∧ backCarry dd (U+3) 23=1 ∧ backCarry uu (U+3) 23=1 ∧ backCarry rr (U+3) 23=0) ∨
      (dd 22=4 ∧ uu 22=10 ∧ rr 22=2 ∧ qq 22=5 ∧ ss 22=6 ∧ carry dd 23=0 ∧ carry qq 23=0 ∧ backCarry qq (U+3) 22=0 ∧ backCarry dd (U+3) 23=1 ∧ backCarry uu (U+3) 23=1 ∧ backCarry rr (U+3) 23=1) ∨
      (dd 22=5 ∧ uu 22=11 ∧ rr 22=4 ∧ qq 22=8 ∧ ss 22=9 ∧ carry dd 23=0 ∧ carry qq 23=0 ∧ backCarry qq (U+3) 22=0 ∧ backCarry dd (U+3) 23=0 ∧ backCarry uu (U+3) 23=1 ∧ backCarry rr (U+3) 23=0) ∨
      (dd 22=5 ∧ uu 22=11 ∧ rr 22=4 ∧ qq 22=9 ∧ ss 22=10 ∧ carry dd 23=0 ∧ carry qq 23=0 ∧ backCarry qq (U+3) 22=0 ∧ backCarry dd (U+3) 23=0 ∧ backCarry uu (U+3) 23=1 ∧ backCarry rr (U+3) 23=1) ∨
      (dd 22=5 ∧ uu 22=11 ∧ rr 22=4 ∧ qq 22=9 ∧ ss 22=11 ∧ carry dd 23=0 ∧ carry qq 23=0 ∧ backCarry qq (U+3) 22=1 ∧ backCarry dd (U+3) 23=0 ∧ backCarry uu (U+3) 23=1 ∧ backCarry rr (U+3) 23=1) ∨
      (dd 22=5 ∧ uu 22=12 ∧ rr 22=6 ∧ qq 22=12 ∧ ss 22=4 ∧ carry dd 23=0 ∧ carry qq 23=1 ∧ backCarry qq (U+3) 22=1 ∧ backCarry dd (U+3) 23=1 ∧ backCarry uu (U+3) 23=1 ∧ backCarry rr (U+3) 23=0) ∨
      (dd 22=5 ∧ uu 22=12 ∧ rr 22=6 ∧ qq 22=13 ∧ ss 22=5 ∧ carry dd 23=0 ∧ carry qq 23=1 ∧ backCarry qq (U+3) 22=1 ∧ backCarry dd (U+3) 23=1 ∧ backCarry uu (U+3) 23=1 ∧ backCarry rr (U+3) 23=1) ∨
      (dd 22=6 ∧ uu 22=13 ∧ rr 22=7 ∧ qq 22=14 ∧ ss 22=6 ∧ carry dd 23=0 ∧ carry qq 23=1 ∧ backCarry qq (U+3) 22=1 ∧ backCarry dd (U+3) 23=0 ∧ backCarry uu (U+3) 23=0 ∧ backCarry rr (U+3) 23=0) ∨
      (dd 22=6 ∧ uu 22=13 ∧ rr 22=8 ∧ qq 22=17 ∧ ss 22=9 ∧ carry dd 23=0 ∧ carry qq 23=1 ∧ backCarry qq (U+3) 22=1 ∧ backCarry dd (U+3) 23=0 ∧ backCarry uu (U+3) 23=1 ∧ backCarry rr (U+3) 23=1) ∨
      (dd 22=6 ∧ uu 22=14 ∧ rr 22=9 ∧ qq 22=18 ∧ ss 22=10 ∧ carry dd 23=0 ∧ carry qq 23=1 ∧ backCarry qq (U+3) 22=1 ∧ backCarry dd (U+3) 23=1 ∧ backCarry uu (U+3) 23=0 ∧ backCarry rr (U+3) 23=0) ∨
      (dd 22=9 ∧ uu 22=9 ∧ rr 22=0 ∧ qq 22=0 ∧ ss 22=1 ∧ carry dd 23=1 ∧ carry qq 23=0 ∧ backCarry qq (U+3) 22=0 ∧ backCarry dd (U+3) 23=0 ∧ backCarry uu (U+3) 23=1 ∧ backCarry rr (U+3) 23=0))) ∧
    (ss 22=11 → qq 22=9 ∧ carry qq 23=0 ∧ backCarry qq (U+3) 22=1 ∧
      backCarry qq (U+3) 23=1 ∧ 22+1<(U+3) ∧
      backCarry ss ((U+3)+1) 23=0 ∧ vv 22=3 ∧
      futureW 22=6+backCarry vv ((U+3)+1) 23 ∧ 6≤futureW 22 ∧ futureW 22≤7)))) ∧ (columnSum f U 7=17 →
    columnSum f U 9=0 →
    columnSum f U 11=1 →
    columnSum f U 12=4 →
    columnSum f U 13=5 →
    columnSum f U 14=2 →
    columnSum f U 15=10 →
    columnSum f U 16=7 →
    let ff := columnSum f U
    let aa := nextColumns ff U
    let ee := nextColumns aa (U+1)
    let dd := nextColumns ee (U+2)
    let uu := nextColumns dd (U+3)
    let rr := nextColumns uu (U+3)
    let qq := nextColumns rr (U+3)
    let ss := nextColumns qq (U+3)
    let vv := nextColumns ss (U+4)
    let mm := columnSum m N
    let kk := columnSum k K
    let jj := columnSum j J
    let cc := columnSum c C
    let bb := columnSum b B

    ss 16=4 → ff 18=4 → dd 19=3 → dd 20=17 →
    (((carry ee 23=1 ∧ backCarry ee ((N+1)+2) 22=1 ∧
    ((ff 22=0 ∧ aa 22=5 ∧ ee 22=13 ∧ dd 22=6 ∧ carry ff 23=0 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=0 ∧ backCarry aa ((N+1)+1) 22=0 ∧ (ff 21=5 ∨ ff 21=14)) ∨
      (ff 22=3 ∧ aa 22=8 ∧ ee 22=16 ∧ dd 22=9 ∧ carry ff 23=0 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=0 ∧ backCarry aa ((N+1)+1) 22=0 ∧ (ff 21=5 ∨ ff 21=14)) ∨
      (ff 22=7 ∧ aa 22=12 ∧ ee 22=11 ∧ dd 22=4 ∧ carry ff 23=0 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=1 ∧ backCarry aa ((N+1)+1) 22=1 ∧ (ff 21=5 ∨ ff 21=14)) ∨
      (ff 22=8 ∧ aa 22=13 ∧ ee 22=12 ∧ dd 22=5 ∧ carry ff 23=0 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=1 ∧ backCarry aa ((N+1)+1) 22=1 ∧ (ff 21=5 ∨ ff 21=14)) ∨
      (ff 22=9 ∧ aa 22=14 ∧ ee 22=13 ∧ dd 22=6 ∧ carry ff 23=0 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=1 ∧ backCarry aa ((N+1)+1) 22=1 ∧ (ff 21=5) ∧ backCarry ff (N+1) 23=0) ∨
      (ff 22=12 ∧ aa 22=8 ∧ ee 22=16 ∧ dd 22=9 ∧ carry ff 23=1 ∧ backCarry ff (N+1) 22=1 ∧ carry aa 23=0 ∧ backCarry aa ((N+1)+1) 22=0 ∧ (ff 21=5 ∨ ff 21=14)) ∨
      (ff 22=16 ∧ aa 22=12 ∧ ee 22=11 ∧ dd 22=4 ∧ carry ff 23=1 ∧ backCarry ff (N+1) 22=1 ∧ carry aa 23=1 ∧ backCarry aa ((N+1)+1) 22=1 ∧ (ff 21=5 ∨ ff 21=14)) ∨
      (ff 22=17 ∧ aa 22=13 ∧ ee 22=12 ∧ dd 22=5 ∧ carry ff 23=1 ∧ backCarry ff (N+1) 22=1 ∧ carry aa 23=1 ∧ backCarry aa ((N+1)+1) 22=1 ∧ (ff 21=5 ∨ ff 21=14)) ∨
      (ff 22=18 ∧ aa 22=14 ∧ ee 22=13 ∧ dd 22=6 ∧ carry ff 23=1 ∧ backCarry ff (N+1) 22=1 ∧ carry aa 23=1 ∧ backCarry aa ((N+1)+1) 22=1 ∧ (ff 21=5 ∨ ff 21=14)) ∨
      (ff 22=9 ∧ aa 22=4 ∧ ee 22=12 ∧ dd 22=5 ∧ carry ff 23=1 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=0 ∧ backCarry aa ((N+1)+1) 22=0 ∧ (ff 21=14) ∧ backCarry ff (N+1) 23=0) ∨
      (ff 22=9 ∧ aa 22=5 ∧ ee 22=13 ∧ dd 22=6 ∧ carry ff 23=1 ∧ backCarry ff (N+1) 22=1 ∧ carry aa 23=0 ∧ backCarry aa ((N+1)+1) 22=0 ∧ (ff 21=14) ∧ backCarry ff (N+1) 23=1) ∨
      (ff 22=0 ∧ aa 22=6 ∧ ee 22=16 ∧ dd 22=9 ∧ carry ff 23=0 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=0 ∧ backCarry aa ((N+1)+1) 22=0 ∧ (ff 21=6 ∨ ff 21=15)) ∨
      (ff 22=9 ∧ aa 22=6 ∧ ee 22=16 ∧ dd 22=9 ∧ carry ff 23=1 ∧ backCarry ff (N+1) 22=1 ∧ carry aa 23=0 ∧ backCarry aa ((N+1)+1) 22=0 ∧ (ff 21=15) ∧ backCarry ff (N+1) 23=1))) ∧
    ((ff 21=5 ∧ mm 22=9 ∧ kk 22=1 ∧ jj 22=2 ∧ cc 22=4 ∧ bb 22=8 ∧ ff 22=17 ∧ aa 22=13 ∧ ee 22=12 ∧ dd 22=5 ∧ carry ff 23=1 ∧ backCarry ff (N+1) 22=1 ∧ carry aa 23=1 ∧ backCarry aa (N+2) 22=1 ∧ carry mm 23=1 ∧ backCarry mm N 22=0 ∧ carry kk 23=0 ∧ carry jj 23=0 ∧ carry cc 23=0 ∧ carry bb 23=0 ∧ backCarry kk (N+1) 23=0 ∧ backCarry jj (N+1) 23=0 ∧ backCarry cc (N+1) 23=0 ∧ backCarry bb (N+1) 23=0 ∧ backCarry mm N 23=0) ∨
      (ff 21=5 ∧ mm 22=9 ∧ kk 22=1 ∧ jj 22=2 ∧ cc 22=4 ∧ bb 22=9 ∧ ff 22=9 ∧ aa 22=14 ∧ ee 22=13 ∧ dd 22=6 ∧ carry ff 23=0 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=1 ∧ backCarry aa (N+2) 22=1 ∧ carry mm 23=1 ∧ backCarry mm N 22=0 ∧ carry kk 23=0 ∧ carry jj 23=0 ∧ carry cc 23=0 ∧ carry bb 23=1 ∧ backCarry kk (N+1) 23=0 ∧ backCarry jj (N+1) 23=0 ∧ backCarry cc (N+1) 23=1 ∧ backCarry bb (N+1) 23=0 ∧ backCarry mm N 23=0 ∧ backCarry ff (N+1) 23=0) ∨
      (ff 21=5 ∧ mm 22=9 ∧ kk 22=1 ∧ jj 22=2 ∧ cc 22=4 ∧ bb 22=8 ∧ ff 22=18 ∧ aa 22=14 ∧ ee 22=13 ∧ dd 22=6 ∧ carry ff 23=1 ∧ backCarry ff (N+1) 22=1 ∧ carry aa 23=1 ∧ backCarry aa (N+2) 22=1 ∧ carry mm 23=1 ∧ backCarry mm N 22=0 ∧ carry kk 23=0 ∧ carry jj 23=0 ∧ carry cc 23=0 ∧ carry bb 23=0 ∧ backCarry kk (N+1) 23=0 ∧ backCarry jj (N+1) 23=0 ∧ backCarry cc (N+1) 23=0 ∧ backCarry bb (N+1) 23=1 ∧ backCarry mm N 23=0) ∨
      (ff 21=6 ∧ mm 22=9 ∧ kk 22=1 ∧ jj 22=2 ∧ cc 22=4 ∧ bb 22=9 ∧ ff 22=0 ∧ aa 22=6 ∧ ee 22=16 ∧ dd 22=9 ∧ carry ff 23=0 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=0 ∧ backCarry aa (N+2) 22=0 ∧ carry mm 23=1 ∧ backCarry mm N 22=0 ∧ carry kk 23=0 ∧ carry jj 23=0 ∧ carry cc 23=0 ∧ carry bb 23=1 ∧ backCarry kk (N+1) 23=0 ∧ backCarry jj (N+1) 23=0 ∧ backCarry cc (N+1) 23=1 ∧ backCarry bb (N+1) 23=1 ∧ backCarry mm N 23=0) ∨
      (ff 21=14 ∧ mm 22=18 ∧ kk 22=11 ∧ jj 22=3 ∧ cc 22=7 ∧ bb 22=14 ∧ ff 22=9 ∧ aa 22=4 ∧ ee 22=12 ∧ dd 22=5 ∧ carry ff 23=1 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=0 ∧ backCarry aa (N+2) 22=0 ∧ carry mm 23=1 ∧ backCarry mm N 22=1 ∧ carry kk 23=1 ∧ carry jj 23=0 ∧ carry cc 23=0 ∧ carry bb 23=1 ∧ backCarry kk (N+1) 23=1 ∧ backCarry jj (N+1) 23=1 ∧ backCarry cc (N+1) 23=0 ∧ backCarry bb (N+1) 23=0 ∧ backCarry ff (N+1) 23=0) ∨
      (ff 21=14 ∧ mm 22=18 ∧ kk 22=11 ∧ jj 22=3 ∧ cc 22=7 ∧ bb 22=14 ∧ ff 22=9 ∧ aa 22=5 ∧ ee 22=13 ∧ dd 22=6 ∧ carry ff 23=1 ∧ backCarry ff (N+1) 22=1 ∧ carry aa 23=0 ∧ backCarry aa (N+2) 22=0 ∧ carry mm 23=1 ∧ backCarry mm N 22=1 ∧ carry kk 23=1 ∧ carry jj 23=0 ∧ carry cc 23=0 ∧ carry bb 23=1 ∧ backCarry kk (N+1) 23=1 ∧ backCarry jj (N+1) 23=1 ∧ backCarry cc (N+1) 23=0 ∧ backCarry bb (N+1) 23=0 ∧ backCarry ff (N+1) 23=1) ∨
      (ff 21=14 ∧ mm 22=18 ∧ kk 22=11 ∧ jj 22=3 ∧ cc 22=6 ∧ bb 22=13 ∧ ff 22=7 ∧ aa 22=12 ∧ ee 22=11 ∧ dd 22=4 ∧ carry ff 23=0 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=1 ∧ backCarry aa (N+2) 22=1 ∧ carry mm 23=1 ∧ backCarry mm N 22=1 ∧ carry kk 23=1 ∧ carry jj 23=0 ∧ carry cc 23=0 ∧ carry bb 23=1 ∧ backCarry kk (N+1) 23=1 ∧ backCarry jj (N+1) 23=0 ∧ backCarry cc (N+1) 23=1 ∧ backCarry bb (N+1) 23=0) ∨
      (ff 21=14 ∧ mm 22=18 ∧ kk 22=11 ∧ jj 22=2 ∧ cc 22=5 ∧ bb 22=11 ∧ ff 22=3 ∧ aa 22=8 ∧ ee 22=16 ∧ dd 22=9 ∧ carry ff 23=0 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=0 ∧ backCarry aa (N+2) 22=0 ∧ carry mm 23=1 ∧ backCarry mm N 22=1 ∧ carry kk 23=1 ∧ carry jj 23=0 ∧ carry cc 23=0 ∧ carry bb 23=1 ∧ backCarry kk (N+1) 23=0 ∧ backCarry jj (N+1) 23=1 ∧ backCarry cc (N+1) 23=1 ∧ backCarry bb (N+1) 23=0) ∨
      (ff 21=14 ∧ mm 22=18 ∧ kk 22=11 ∧ jj 22=2 ∧ cc 22=4 ∧ bb 22=9 ∧ ff 22=0 ∧ aa 22=5 ∧ ee 22=13 ∧ dd 22=6 ∧ carry ff 23=0 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=0 ∧ backCarry aa (N+2) 22=0 ∧ carry mm 23=1 ∧ backCarry mm N 22=1 ∧ carry kk 23=1 ∧ carry jj 23=0 ∧ carry cc 23=0 ∧ carry bb 23=1 ∧ backCarry kk (N+1) 23=0 ∧ backCarry jj (N+1) 23=0 ∧ backCarry cc (N+1) 23=1 ∧ backCarry bb (N+1) 23=1) ∨
      (ff 21=14 ∧ mm 22=18 ∧ kk 22=11 ∧ jj 22=3 ∧ cc 22=6 ∧ bb 22=13 ∧ ff 22=8 ∧ aa 22=13 ∧ ee 22=12 ∧ dd 22=5 ∧ carry ff 23=0 ∧ backCarry ff (N+1) 22=0 ∧ carry aa 23=1 ∧ backCarry aa (N+2) 22=1 ∧ carry mm 23=1 ∧ backCarry mm N 22=1 ∧ carry kk 23=1 ∧ carry jj 23=0 ∧ carry cc 23=0 ∧ carry bb 23=1 ∧ backCarry kk (N+1) 23=1 ∧ backCarry jj (N+1) 23=0 ∧ backCarry cc (N+1) 23=1 ∧ backCarry bb (N+1) 23=1) ∨
      (ff 21=14 ∧ mm 22=18 ∧ kk 22=11 ∧ jj 22=3 ∧ cc 22=7 ∧ bb 22=15 ∧ ff 22=12 ∧ aa 22=8 ∧ ee 22=16 ∧ dd 22=9 ∧ carry ff 23=1 ∧ backCarry ff (N+1) 22=1 ∧ carry aa 23=0 ∧ backCarry aa (N+2) 22=0 ∧ carry mm 23=1 ∧ backCarry mm N 22=1 ∧ carry kk 23=1 ∧ carry jj 23=0 ∧ carry cc 23=0 ∧ carry bb 23=1 ∧ backCarry kk (N+1) 23=1 ∧ backCarry jj (N+1) 23=1 ∧ backCarry cc (N+1) 23=1 ∧ backCarry bb (N+1) 23=1))) ∧
    (ff 21=14 ∧ mm 22=18 ∧ kk 22=11 ∧
    carry mm 23=1 ∧ backCarry mm N 22=1 ∧
    carry kk 23=1 ∧ carry jj 23=0 ∧
    carry cc 23=0 ∧ carry bb 23=1 ∧
    (ff 22=0 ∨ ff 22=3 ∨ ff 22=7 ∨ ff 22=8 ∨ ff 22=9 ∨ ff 22=12))) ∧
    (backCarry kk (N+1) 23=0 →
    kk 23=9 ∧ jj 23=9 ∧ carry kk 24=1 ∧
    backCarry kk (N+1) 24=0 ∧ carry jj 24=0 ∧
    backCarry jj (N+1) 24=backCarry jj (N+1) 23 ∧
    ((mm 23=0 ∧ carry mm 24=0 ∧ backCarry mm N 23=0) ∨
     (mm 23=9 ∧ carry mm 24=1 ∧ backCarry mm N 23=1 ∧
      backCarry mm N 24=1)) ∧
    ((backCarry jj (N+1) 23=0 ∧ cc 23=18) ∨
     (backCarry jj (N+1) 23=1 ∧ cc 23=9))))))))))) ∧
    (∀ (T globalWidth ell : Nat) (gGlobal eGlobal dGlobal : Nat → Nat),
    T=t+6 → 110≤T →
    Canonical (orbit 196 (T-3)) gGlobal globalWidth →
    Canonical (orbit 196 (T-3+1)) eGlobal ell →
    Canonical (orbit 196 T) dGlobal ell →
    9≤U →
    [columnSum f U 0,columnSum f U 1,columnSum f U 2,
      columnSum f U 3,columnSum f U 4,columnSum f U 5,columnSum f U 6]=
      [18,16,13,5,17,6,9] →
    columnSum f U 7=17 → columnSum f U 8=0 →
    t=T-6 ∧ 104≤t ∧ t+7=T+1 ∧ T=t+6 ∧
    globalWidth=U+3 ∧ ell=U+4 ∧
    (iterPairs (columnSum f U) U 6).1=globalWidth ∧
    (iterPairs (columnSum f U) U 7).1=ell ∧
    (iterPairs (columnSum f U) U 9).1=ell ∧
    (∀ i, i<globalWidth →
      (iterPairs (columnSum f U) U 6).2 i=columnSum gGlobal globalWidth i) ∧
    (∀ i, i<ell →
      (iterPairs (columnSum f U) U 7).2 i=columnSum eGlobal ell i) ∧
    (∀ i, i<ell →
      (iterPairs (columnSum f U) U 9).2 i=columnSum dGlobal ell i)) := by
  intro t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent
  exact P196.Direct196Nongrowth.ActualElevenSelectedClockEarlierZeroK.actual196_selected_clock_earlier_zero_k t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent

#print axioms P196.Direct196Nongrowth.ActualElevenSelectedClockReturn.selected_seed_same_return
#print axioms P196.Direct196Nongrowth.ActualElevenSelectedClockEarlierZeroK.actual196_selected_clock_earlier_zero_k
