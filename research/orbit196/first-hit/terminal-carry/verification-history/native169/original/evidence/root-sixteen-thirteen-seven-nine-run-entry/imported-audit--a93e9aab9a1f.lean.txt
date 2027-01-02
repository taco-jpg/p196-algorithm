import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunEntry

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

example
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi12 : I 12=14) (hi13 : I 13=10) (hi16 : I 16=13) :
    (((
   (
(
FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n ∧
    (I 17=7 ∨ I 17=8 ∨ I 17=9) ∧
    (I 17=8 →
      H 17=17 ∧ G 17=14 ∧ F 17=9 ∧ E 17=9 ∧
      DecimalDigits.carry I (L-18)=0 ∧ DecimalDigits.carry H (L-18)=0 ∧
      DecimalDigits.carry G (L-18)=0 ∧ DecimalDigits.carry F (L-18)=0 ∧
      DecimalDigits.carry E (L-18)=0 ∧
      I 18=4 ∧ H 18=9 ∧ G 18=9 ∧ F 18=9 ∧ E 18=9 ∧
      DecimalDigits.carry I (L-19)=1 ∧ DecimalDigits.carry H (L-19)=0 ∧
      DecimalDigits.carry G (L-19)=0 ∧ DecimalDigits.carry F (L-19)=0 ∧
      DecimalDigits.carry E (L-19)=0)
    ) ∧
    (I 17=7 →
      H 17=15 ∧ G 17=10+DecimalDigits.carry H (L-18) ∧
      F 17=1+2*DecimalDigits.carry H (L-18)+DecimalDigits.carry G (L-18) ∧
      E 17=3+4*DecimalDigits.carry H (L-18)+2*DecimalDigits.carry G (L-18)+
        DecimalDigits.carry F (L-18) ∧
      DecimalDigits.carry I (L-18)=0 ∧ I 18≤9 ∧
      (DecimalDigits.carry H (L-18)=1 → DecimalDigits.carry G (L-18)=1 →
        DecimalDigits.carry F (L-18)=0 ∧ DecimalDigits.carry E (L-18)=0))
    ) ∧
    (I 17=7 → DecimalDigits.carry H (L-18)=1 →
      DecimalDigits.carry G (L-18)=1 → I 18=7)
    ) ∧
    (I 17=7 → I 18≤7)) ∧
    (I 17=7 → E 17=9 →
      I 18=7 ∧ DecimalDigits.carry H (L-18)=1 ∧
      DecimalDigits.carry G (L-18)=1 ∧ DecimalDigits.carry F (L-18)=0 ∧
      DecimalDigits.carry E (L-18)=0 ∧
      (E 18=9 →
        H 18=15 ∧ G 18=11 ∧ F 18=4 ∧
        DecimalDigits.carry I (L-19)=1 ∧ DecimalDigits.carry H (L-19)=0 ∧
        DecimalDigits.carry G (L-19)=1 ∧ DecimalDigits.carry F (L-19)=1 ∧
        DecimalDigits.carry E (L-19)=0 ∧ I 19=13))) ∧
    (I 17=7 → E 17=9 → E 18=9 → E 19=9 → E 20=9 →
      21<L ∧ I 20=9 ∧ H 20=9 ∧ G 20=9 ∧ F 20=9 ∧
      DecimalDigits.carry I (L-21)=0 ∧ DecimalDigits.carry H (L-21)=1 ∧
      DecimalDigits.carry G (L-21)=0 ∧ DecimalDigits.carry F (L-21)=1 ∧
      DecimalDigits.carry E (L-21)=0) := by
  exact Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunEntry.refine_sixteen_thirteen_seven_nine_run_entry
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi12 hi13 hi16
#print Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunEntry.refine_sixteen_thirteen_seven_nine_run_entry
#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunEntry.refine_sixteen_thirteen_seven_nine_run_entry

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) (hi16 : columnSum i L 16=13) :
    (((
   (
(
FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s ∧
    (columnSum i L 17=7 ∨ columnSum i L 17=8 ∨ columnSum i L 17=9) ∧
    (columnSum i L 17=8 →
      columnSum h L 17=17 ∧ columnSum g L 17=14 ∧
      columnSum f L 17=9 ∧ columnSum e L 17=9 ∧
      DecimalDigits.carry (columnSum i L) (L-18)=0 ∧
      DecimalDigits.carry (columnSum h L) (L-18)=0 ∧
      DecimalDigits.carry (columnSum g L) (L-18)=0 ∧
      DecimalDigits.carry (columnSum f L) (L-18)=0 ∧
      DecimalDigits.carry (columnSum e L) (L-18)=0 ∧
      columnSum i L 18=4 ∧ columnSum h L 18=9 ∧
      columnSum g L 18=9 ∧ columnSum f L 18=9 ∧ columnSum e L 18=9 ∧
      DecimalDigits.carry (columnSum i L) (L-19)=1 ∧
      DecimalDigits.carry (columnSum h L) (L-19)=0 ∧
      DecimalDigits.carry (columnSum g L) (L-19)=0 ∧
      DecimalDigits.carry (columnSum f L) (L-19)=0 ∧
      DecimalDigits.carry (columnSum e L) (L-19)=0)
    ) ∧
    (columnSum i L 17=7 →
      columnSum h L 17=15 ∧ columnSum g L 17=10+DecimalDigits.carry (columnSum h L) (L-18) ∧
      columnSum f L 17=1+2*DecimalDigits.carry (columnSum h L) (L-18)+DecimalDigits.carry (columnSum g L) (L-18) ∧
      columnSum e L 17=3+4*DecimalDigits.carry (columnSum h L) (L-18)+2*DecimalDigits.carry (columnSum g L) (L-18)+
        DecimalDigits.carry (columnSum f L) (L-18) ∧
      DecimalDigits.carry (columnSum i L) (L-18)=0 ∧ columnSum i L 18≤9 ∧
      (DecimalDigits.carry (columnSum h L) (L-18)=1 → DecimalDigits.carry (columnSum g L) (L-18)=1 →
        DecimalDigits.carry (columnSum f L) (L-18)=0 ∧ DecimalDigits.carry (columnSum e L) (L-18)=0))
    ) ∧
    (columnSum i L 17=7 → DecimalDigits.carry (columnSum h L) (L-18)=1 →
      DecimalDigits.carry (columnSum g L) (L-18)=1 → columnSum i L 18=7)
    ) ∧
    (columnSum i L 17=7 → columnSum i L 18≤7)) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 →
      columnSum i L 18=7 ∧ DecimalDigits.carry (columnSum h L) (L-18)=1 ∧
      DecimalDigits.carry (columnSum g L) (L-18)=1 ∧ DecimalDigits.carry (columnSum f L) (L-18)=0 ∧
      DecimalDigits.carry (columnSum e L) (L-18)=0 ∧
      (columnSum e L 18=9 →
        columnSum h L 18=15 ∧ columnSum g L 18=11 ∧ columnSum f L 18=4 ∧
        DecimalDigits.carry (columnSum i L) (L-19)=1 ∧ DecimalDigits.carry (columnSum h L) (L-19)=0 ∧
        DecimalDigits.carry (columnSum g L) (L-19)=1 ∧ DecimalDigits.carry (columnSum f L) (L-19)=1 ∧
        DecimalDigits.carry (columnSum e L) (L-19)=0 ∧ columnSum i L 19=13))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 → columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      21<L ∧ columnSum i L 20=9 ∧ columnSum h L 20=9 ∧ columnSum g L 20=9 ∧ columnSum f L 20=9 ∧
      DecimalDigits.carry (columnSum i L) (L-21)=0 ∧ DecimalDigits.carry (columnSum h L) (L-21)=1 ∧
      DecimalDigits.carry (columnSum g L) (L-21)=0 ∧ DecimalDigits.carry (columnSum f L) (L-21)=1 ∧
      DecimalDigits.carry (columnSum e L) (L-21)=0) := by
  exact Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunEntry.actual_sixteen_thirteen_seven_nine_run_entry
    t tI L N M V K0 W0 v i h g f e a p c s
    history hi7 hi8 hi9 hi12 hi13 hi16
#print Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunEntry.actual_sixteen_thirteen_seven_nine_run_entry
#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunEntry.actual_sixteen_thirteen_seven_nine_run_entry

#check @Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunEntry.refine_sixteen_thirteen_seven_nine_run_entry
#check @Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunEntry.actual_sixteen_thirteen_seven_nine_run_entry
