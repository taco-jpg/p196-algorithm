import P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenAcceptingTracePredecessor

namespace NonfullBFourteenAcceptingTracePredecessorAudit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenNinthHistory
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenAcceptingTraceUniqueEarlier
open P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenParentRanks
open P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenActualParent

set_option autoImplicit false
set_option Elab.async false

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (history : FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9)
    (selected : wordPrefix (columnSum e9 J) 14=
      [10,12,18,11,17,17,14,17,0,3,1,5,2,3]) :
    (((FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9 ∧
    columnSum f L 9=9 ∧ columnSum f L 10=9 ∧
    ((columnSum u (L-1) 10=9 ∧ columnSum g L 10=9 ∧
        DecimalDigits.carry (columnSum u (L-1)) (L-1-11)=1 ∧
        DecimalDigits.carry (columnSum g L) 11=1 ∧
        DecimalDigits.carry (columnSum g L) (L-11)=0) ∨
      (columnSum u (L-1) 10=14 ∧ columnSum g L 10=4 ∧
        DecimalDigits.carry (columnSum g L) 11=0 ∧
        DecimalDigits.carry (columnSum g L) (L-11)=0)) ∧
    9≤m ∧ 27≤L ∧
    ∃ n z, m=n+9 ∧
      z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10 ∧
      wordPrefix (columnSum f L) (m+4)=2::17::14::9::9::9::9::9::9::9::9::z ∧
      ((columnSum f L 11=4 ∧ (columnSum f L 12=4 ∨ columnSum f L 12=7)) ∨
        (columnSum f L 11=7 ∧ columnSum f L 12=2) ∨ columnSum f L 11=9)) ∧
    columnSum e9 J 7=17 ∧
    ((columnSum e9 J 8=0 ∧
        (columnSum e9 J 9=3 ∨ columnSum e9 J 9=4 ∨
          columnSum e9 J 9=12 ∨ columnSum e9 J 9=13)) ∨
      (columnSum e9 J 8=9 ∧
        (columnSum e9 J 9=12 ∨ columnSum e9 J 9=13))) ∧
    wordPrefix (columnSum e9 J) 10=
      [10,12,18,11,17,17,14,17,columnSum e9 J 8,columnSum e9 J 9]) ∧
    ∃ ee ff gg,
      LargeEighteenEarlier ((t-5)-4) J 1 1 17 9 11 e9 ee ff gg ∧
      24≤J ∧ 98≤(((t-5)-4)-2)-1 ∧
      Canonical (orbit 196 ((((t-5)-4)-2)-1)) gg J ∧
      wordPrefix (columnSum gg J) 8=[1,6,9,11,9,4,1,columnSum gg J 7] ∧
      columnSum ee J 6=6 ∧ columnSum ff J 6=3 ∧ columnSum gg J 6=1 ∧
      DecimalDigits.carry (columnSum ee J) 7=0 ∧
      DecimalDigits.carry (columnSum ee J) (J-7)=1 ∧
      DecimalDigits.carry (columnSum ff J) 7=0 ∧
      DecimalDigits.carry (columnSum ff J) (J-7)=0 ∧
      DecimalDigits.carry (columnSum gg J) 7=0 ∧
      DecimalDigits.carry (columnSum gg J) (J-7)=1 ∧
      columnSum ee J 7=18 ∧ columnSum ff J 7=9 ∧
      DecimalDigits.carry (columnSum ee J) 8=1 ∧
      DecimalDigits.carry (columnSum ee J) (J-8)=1 ∧
      DecimalDigits.carry (columnSum ff J) 8=0 ∧
      DecimalDigits.carry (columnSum ff J) (J-8)=0 ∧
      DecimalDigits.carry (columnSum gg J) (J-8)=1 ∧
      ((columnSum gg J 7=9 ∧ DecimalDigits.carry (columnSum gg J) 8=0) ∨
        (columnSum gg J 7=14 ∧ DecimalDigits.carry (columnSum gg J) 8=1)) ∧
      (columnSum e9 J 8=0 →
        columnSum ee J 8=9 ∧ columnSum ff J 8=4 ∧
        DecimalDigits.carry (columnSum ee J) 9=1 ∧
        DecimalDigits.carry (columnSum ee J) (J-9)=1 ∧
        DecimalDigits.carry (columnSum ff J) 9=0 ∧
        DecimalDigits.carry (columnSum ff J) (J-9)=1 ∧
        DecimalDigits.carry (columnSum gg J) 9=1 ∧
        ((DecimalDigits.carry (columnSum gg J) 8=0 ∧ columnSum gg J 8=12 ∧
            DecimalDigits.carry (columnSum gg J) (J-9)=0) ∨
          (DecimalDigits.carry (columnSum gg J) 8=1 ∧ columnSum gg J 8=11 ∧
            DecimalDigits.carry (columnSum gg J) (J-9)=1))) ∧
      (columnSum e9 J 8=9 →
        columnSum ee J 8=14 ∧ columnSum ff J 8=7 ∧
        DecimalDigits.carry (columnSum ee J) 9=1 ∧
        DecimalDigits.carry (columnSum ee J) (J-9)=0 ∧
        DecimalDigits.carry (columnSum ff J) 9=0 ∧
        DecimalDigits.carry (columnSum ff J) (J-9)=0 ∧
        columnSum gg J 8=13 ∧ DecimalDigits.carry (columnSum gg J) 9=1 ∧
        ((DecimalDigits.carry (columnSum gg J) 8=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-9)=1) ∨
          (DecimalDigits.carry (columnSum gg J) 8=1 ∧
            DecimalDigits.carry (columnSum gg J) (J-9)=0)))) ∧
    ∃ ee ff gg,
      LargeEighteenEarlier ((t-5)-4) J 1 1 17 9 11 e9 ee ff gg ∧
      24≤J ∧ 98≤(((t-5)-4)-2)-1 ∧
      Canonical (orbit 196 ((((t-5)-4)-2)-1)) gg J ∧
      [columnSum ee J 9,columnSum ee J 10,columnSum ee J 11,
        columnSum ee J 12,columnSum ee J 13]=[11,0,2,11,1] ∧
      [columnSum ff J 9,columnSum ff J 10,columnSum ff J 11,
        columnSum ff J 12,columnSum ff J 13]=[15,9,10,15,0] ∧
      DecimalDigits.carry (columnSum ee J) 14=0 ∧
      DecimalDigits.carry (columnSum ee J) (J-14)=0 ∧
      DecimalDigits.carry (columnSum ff J) 14=0 ∧
      DecimalDigits.carry (columnSum ff J) (J-14)=0 ∧
      wordPrefix (columnSum gg J) 14=[1,6,9,11,9,4,1,14,11,17,4,5,7,10] ∧
      DecimalDigits.carry (columnSum gg J) 14=1 ∧
      DecimalDigits.carry (columnSum gg J) (J-14)=0 :=
  P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenAcceptingTraceUniqueEarlier.refine_supplied_fourteen_accepting_trace_unique_earlier
    t L m J b j d e f g u v e6 e7 e8 e9 history selected

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenAcceptingTraceUniqueEarlier.refine_supplied_fourteen_accepting_trace_unique_earlier
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenAcceptingTraceUniqueEarlier.refine_supplied_fourteen_accepting_trace_unique_earlier

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (history : FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9)
    (selected : wordPrefix (columnSum e9 J) 14=
      [10,12,18,11,17,17,14,17,0,3,1,5,2,3]) :
    ((((FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9 ∧
    columnSum f L 9=9 ∧ columnSum f L 10=9 ∧
    ((columnSum u (L-1) 10=9 ∧ columnSum g L 10=9 ∧
        DecimalDigits.carry (columnSum u (L-1)) (L-1-11)=1 ∧
        DecimalDigits.carry (columnSum g L) 11=1 ∧
        DecimalDigits.carry (columnSum g L) (L-11)=0) ∨
      (columnSum u (L-1) 10=14 ∧ columnSum g L 10=4 ∧
        DecimalDigits.carry (columnSum g L) 11=0 ∧
        DecimalDigits.carry (columnSum g L) (L-11)=0)) ∧
    9≤m ∧ 27≤L ∧
    ∃ n z, m=n+9 ∧
      z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10 ∧
      wordPrefix (columnSum f L) (m+4)=2::17::14::9::9::9::9::9::9::9::9::z ∧
      ((columnSum f L 11=4 ∧ (columnSum f L 12=4 ∨ columnSum f L 12=7)) ∨
        (columnSum f L 11=7 ∧ columnSum f L 12=2) ∨ columnSum f L 11=9)) ∧
    columnSum e9 J 7=17 ∧
    ((columnSum e9 J 8=0 ∧
        (columnSum e9 J 9=3 ∨ columnSum e9 J 9=4 ∨
          columnSum e9 J 9=12 ∨ columnSum e9 J 9=13)) ∨
      (columnSum e9 J 8=9 ∧
        (columnSum e9 J 9=12 ∨ columnSum e9 J 9=13))) ∧
    wordPrefix (columnSum e9 J) 10=
      [10,12,18,11,17,17,14,17,columnSum e9 J 8,columnSum e9 J 9]) ∧
    ∃ ee ff gg,
      LargeEighteenEarlier ((t-5)-4) J 1 1 17 9 11 e9 ee ff gg ∧
      24≤J ∧ 98≤(((t-5)-4)-2)-1 ∧
      Canonical (orbit 196 ((((t-5)-4)-2)-1)) gg J ∧
      wordPrefix (columnSum gg J) 8=[1,6,9,11,9,4,1,columnSum gg J 7] ∧
      columnSum ee J 6=6 ∧ columnSum ff J 6=3 ∧ columnSum gg J 6=1 ∧
      DecimalDigits.carry (columnSum ee J) 7=0 ∧
      DecimalDigits.carry (columnSum ee J) (J-7)=1 ∧
      DecimalDigits.carry (columnSum ff J) 7=0 ∧
      DecimalDigits.carry (columnSum ff J) (J-7)=0 ∧
      DecimalDigits.carry (columnSum gg J) 7=0 ∧
      DecimalDigits.carry (columnSum gg J) (J-7)=1 ∧
      columnSum ee J 7=18 ∧ columnSum ff J 7=9 ∧
      DecimalDigits.carry (columnSum ee J) 8=1 ∧
      DecimalDigits.carry (columnSum ee J) (J-8)=1 ∧
      DecimalDigits.carry (columnSum ff J) 8=0 ∧
      DecimalDigits.carry (columnSum ff J) (J-8)=0 ∧
      DecimalDigits.carry (columnSum gg J) (J-8)=1 ∧
      ((columnSum gg J 7=9 ∧ DecimalDigits.carry (columnSum gg J) 8=0) ∨
        (columnSum gg J 7=14 ∧ DecimalDigits.carry (columnSum gg J) 8=1)) ∧
      (columnSum e9 J 8=0 →
        columnSum ee J 8=9 ∧ columnSum ff J 8=4 ∧
        DecimalDigits.carry (columnSum ee J) 9=1 ∧
        DecimalDigits.carry (columnSum ee J) (J-9)=1 ∧
        DecimalDigits.carry (columnSum ff J) 9=0 ∧
        DecimalDigits.carry (columnSum ff J) (J-9)=1 ∧
        DecimalDigits.carry (columnSum gg J) 9=1 ∧
        ((DecimalDigits.carry (columnSum gg J) 8=0 ∧ columnSum gg J 8=12 ∧
            DecimalDigits.carry (columnSum gg J) (J-9)=0) ∨
          (DecimalDigits.carry (columnSum gg J) 8=1 ∧ columnSum gg J 8=11 ∧
            DecimalDigits.carry (columnSum gg J) (J-9)=1))) ∧
      (columnSum e9 J 8=9 →
        columnSum ee J 8=14 ∧ columnSum ff J 8=7 ∧
        DecimalDigits.carry (columnSum ee J) 9=1 ∧
        DecimalDigits.carry (columnSum ee J) (J-9)=0 ∧
        DecimalDigits.carry (columnSum ff J) 9=0 ∧
        DecimalDigits.carry (columnSum ff J) (J-9)=0 ∧
        columnSum gg J 8=13 ∧ DecimalDigits.carry (columnSum gg J) 9=1 ∧
        ((DecimalDigits.carry (columnSum gg J) 8=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-9)=1) ∨
          (DecimalDigits.carry (columnSum gg J) 8=1 ∧
            DecimalDigits.carry (columnSum gg J) (J-9)=0)))) ∧
    ∃ ee ff gg,
      LargeEighteenEarlier ((t-5)-4) J 1 1 17 9 11 e9 ee ff gg ∧
      24≤J ∧ 98≤(((t-5)-4)-2)-1 ∧
      Canonical (orbit 196 ((((t-5)-4)-2)-1)) gg J ∧
      [columnSum ee J 9,columnSum ee J 10,columnSum ee J 11,
        columnSum ee J 12,columnSum ee J 13]=[11,0,2,11,1] ∧
      [columnSum ff J 9,columnSum ff J 10,columnSum ff J 11,
        columnSum ff J 12,columnSum ff J 13]=[15,9,10,15,0] ∧
      DecimalDigits.carry (columnSum ee J) 14=0 ∧
      DecimalDigits.carry (columnSum ee J) (J-14)=0 ∧
      DecimalDigits.carry (columnSum ff J) 14=0 ∧
      DecimalDigits.carry (columnSum ff J) (J-14)=0 ∧
      wordPrefix (columnSum gg J) 14=[1,6,9,11,9,4,1,14,11,17,4,5,7,10] ∧
      DecimalDigits.carry (columnSum gg J) 14=1 ∧
      DecimalDigits.carry (columnSum gg J) (J-14)=0) ∧
    ∃ ee ff gg,
      LargeEighteenEarlier ((t-5)-4) J 1 1 17 9 11 e9 ee ff gg ∧
      24≤J ∧ 98≤(((t-5)-4)-2)-1 ∧
      Canonical (orbit 196 ((((t-5)-4)-2)-1)) gg J ∧
      [columnSum ee J 9,columnSum ee J 10,columnSum ee J 11,
        columnSum ee J 12,columnSum ee J 13]=[11,0,2,11,1] ∧
      [columnSum ff J 9,columnSum ff J 10,columnSum ff J 11,
        columnSum ff J 12,columnSum ff J 13]=[15,9,10,15,0] ∧
      DecimalDigits.carry (columnSum ee J) 14=0 ∧
      DecimalDigits.carry (columnSum ee J) (J-14)=0 ∧
      DecimalDigits.carry (columnSum ff J) 14=0 ∧
      DecimalDigits.carry (columnSum ff J) (J-14)=0 ∧
      wordPrefix (columnSum gg J) 14=[1,6,9,11,9,4,1,14,11,17,4,5,7,10] ∧
      DecimalDigits.carry (columnSum gg J) 14=1 ∧
      DecimalDigits.carry (columnSum gg J) (J-14)=0 ∧
      ∃ hh K, Canonical (orbit 196 (((((t-5)-4)-2)-1)-1)) hh K ∧
        K+1=J ∧
        nextWidth (columnSum hh K) K=J ∧
        (∀ i,i<J → nextColumns (columnSum hh K) K i=columnSum gg J i) ∧
        DecimalDigits.carry (columnSum hh K) K=1 ∧
        wordPrefix (columnSum hh K) 14 ∈ survivingParents :=
  P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenAcceptingTracePredecessor.refine_supplied_fourteen_accepting_trace_predecessor
    t L m J b j d e f g u v e6 e7 e8 e9 history selected

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenAcceptingTracePredecessor.refine_supplied_fourteen_accepting_trace_predecessor
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenAcceptingTracePredecessor.refine_supplied_fourteen_accepting_trace_predecessor

end NonfullBFourteenAcceptingTracePredecessorAudit
