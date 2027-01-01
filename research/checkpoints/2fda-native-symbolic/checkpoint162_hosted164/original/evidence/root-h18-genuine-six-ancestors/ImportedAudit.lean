import P196.Actual196HighFourthEighteenGenuineSixAncestors

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196HighFourthEighteenGenuineNineBranch

set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196HighFourthEighteenGenuineSixAncestors.actual_twelve_six_thirteen_nine_three_predecessors
example
    (t L p r v : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hpbit : p<2) (hrbit : r<2) (hvbit : v<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[12,6,13,9,10+2*p,1+3*p+2*r+9*v]) :
    3≤t ∧ ∃ (e f g : Nat → Nat) (F n : Nat),
      Canonical (orbit 196 (t-1)) e L ∧
      Canonical (orbit 196 ((t-1)-1)) f L ∧
      Canonical (orbit 196 (((t-1)-1)-1)) g L ∧
      nextWidth (columnSum e L) L=L ∧
      (∀ j, j<L → nextColumns (columnSum e L) L j=columnSum d L j) ∧
      DecimalDigits.carry (columnSum e L) L=0 ∧
      nextWidth (columnSum f L) L=L ∧
      (∀ j, j<L → nextColumns (columnSum f L) L j=columnSum e L j) ∧
      DecimalDigits.carry (columnSum f L) L=0 ∧
      nextWidth (columnSum g L) L=L ∧
      (∀ j, j<L → nextColumns (columnSum g L) L j=columnSum f L j) ∧
      DecimalDigits.carry (columnSum g L) L=0 ∧
      F≤7 ∧ n<2 ∧ 2*F+n=3*p+2*r+9*v ∧
      wordPrefix (columnSum e L) 6=[6,3,6,9,15+p,F] ∧
      wordPrefix (columnSum f L) 6=[3,1,13,9,7,10*p+F/2] ∧
      wordPrefix (columnSum g L) 6=[1,10,16,9,3,5*p+v] :=
  @Actual196HighFourthEighteenGenuineSixAncestors.actual_twelve_six_thirteen_nine_three_predecessors t L p r v d hL hpbit hrbit hvbit hd hp

#print axioms Actual196HighFourthEighteenGenuineSixAncestors.actual_twelve_six_thirteen_nine_three_predecessors

#check @Actual196HighFourthEighteenGenuineSixAncestors.actual_fourteen_eighteen_genuine_six_predecessors
example
    (t L p r : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hpbit : p<2) (hrbit : r<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[14,18,0,18,4+9*p,8+9*r]) :
    6≤t ∧ ∃ (e f q : Nat → Nat) (K v : Nat),
      Canonical (orbit 196 (t-1)) e L ∧
      Canonical (orbit 196 ((t-1)-1)) f L ∧
      Canonical (orbit 196 (((t-1)-1)-1)) q K ∧
      nextWidth (columnSum e L) L=L ∧
      (∀ j, j<L → nextColumns (columnSum e L) L j=columnSum d L j) ∧
      DecimalDigits.carry (columnSum e L) L=0 ∧
      nextWidth (columnSum f L) L=L ∧
      (∀ j, j<L → nextColumns (columnSum f L) L j=columnSum e L j) ∧
      DecimalDigits.carry (columnSum f L) L=0 ∧
      K+1=L ∧ nextWidth (columnSum q K) K=L ∧
      (∀ j, j<L → nextColumns (columnSum q K) K j=columnSum f L j) ∧
      DecimalDigits.carry (columnSum q K) K=1 ∧
      wordPrefix (columnSum e L) 6=[7,9,0,9,2+4*p,4+10*p+4*r] ∧
      wordPrefix (columnSum f L) 6=[3,9,10,4,1+2*p,2+5*p+2*r] ∧
      6≤K ∧ v<2 ∧ wordPrefix (columnSum q K) 6=
        [12,6,13,9,10+2*p,1+3*p+2*r+9*v] ∧
      ∃ (w x y : Nat → Nat) (F n : Nat),
        Canonical (orbit 196 ((((t-1)-1)-1)-1)) w K ∧
        Canonical (orbit 196 (((((t-1)-1)-1)-1)-1)) x K ∧
        Canonical (orbit 196 ((((((t-1)-1)-1)-1)-1)-1)) y K ∧
        nextWidth (columnSum w K) K=K ∧
        (∀ j, j<K → nextColumns (columnSum w K) K j=columnSum q K j) ∧
        DecimalDigits.carry (columnSum w K) K=0 ∧
        nextWidth (columnSum x K) K=K ∧
        (∀ j, j<K → nextColumns (columnSum x K) K j=columnSum w K j) ∧
        DecimalDigits.carry (columnSum x K) K=0 ∧
        nextWidth (columnSum y K) K=K ∧
        (∀ j, j<K → nextColumns (columnSum y K) K j=columnSum x K j) ∧
        DecimalDigits.carry (columnSum y K) K=0 ∧
        F≤7 ∧ n<2 ∧ 2*F+n=3*p+2*r+9*v ∧
        wordPrefix (columnSum w K) 6=[6,3,6,9,15+p,F] ∧
        wordPrefix (columnSum x K) 6=[3,1,13,9,7,10*p+F/2] ∧
        wordPrefix (columnSum y K) 6=[1,10,16,9,3,5*p+v] :=
  @Actual196HighFourthEighteenGenuineSixAncestors.actual_fourteen_eighteen_genuine_six_predecessors t L p r d hL hpbit hrbit hd hp

#print axioms Actual196HighFourthEighteenGenuineSixAncestors.actual_fourteen_eighteen_genuine_six_predecessors

#check @Actual196HighFourthEighteenGenuineSixAncestors.actual_twelve_six_thirteen_nine_three_predecessors
#check @Actual196HighFourthEighteenGenuineSixAncestors.actual_fourteen_eighteen_genuine_six_predecessors
