import P196.Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNext
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenFifteenth
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenSixteenth
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunExit
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunParity
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunContact
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option pp.all true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi12 : I 12=14) (hi13 : I 13=10) :
    FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n ∧
    I 14=5 ∧ j 14=10 ∧ H 14=12 ∧ G 14=4 ∧ F 14=9 ∧ E 14=9 ∧
    I 15=9 ∧ H 15=9 ∧ G 15=9 ∧ F 15=9 ∧ E 15=9 ∧
    DecimalDigits.carry I (L-16)=1 ∧ DecimalDigits.carry H (L-16)=0 ∧
    DecimalDigits.carry G (L-16)=1 ∧ DecimalDigits.carry F (L-16)=0 ∧
    DecimalDigits.carry E (L-16)=0 ∧
    16<L ∧ (I 16=9 ∨ I 16=12 ∨ I 16=13 ∨ I 16=14) ∧
    (∃ k, 16≤k ∧ k+1<L ∧ (I k=12 ∨ I k=13 ∨ I k=14) ∧
      DecimalDigits.carry I k=0 ∧ DecimalDigits.carry H k=1 ∧ DecimalDigits.carry G k=0 ∧ DecimalDigits.carry F k=1 ∧
      DecimalDigits.carry I (L-k)=1 ∧ DecimalDigits.carry H (L-k)=0 ∧
      DecimalDigits.carry G (L-k)=1 ∧ DecimalDigits.carry F (L-k)=0 ∧ DecimalDigits.carry E (L-k)=0 ∧
      (∀ m, 16≤m → m<k → I m=9 ∧ H m=9 ∧ G m=9 ∧ F m=9 ∧ E m=9) ∧ k%2=0 ∧
    (I k=13 → H k=6 ∧ G k=14 ∧ F k=9 ∧ E k=9 ∧
      DecimalDigits.carry I (L-(k+1))=0 ∧
      DecimalDigits.carry H (L-(k+1))=1 ∧
      DecimalDigits.carry G (L-(k+1))=1 ∧
      DecimalDigits.carry F (L-(k+1))=0 ∧ DecimalDigits.carry E (L-(k+1))=0) ∧
    (I k=14 → H k=9 ∧ G k=9 ∧ F k=9 ∧ E k=9 ∧
      DecimalDigits.carry I (L-(k+1))=1 ∧
      DecimalDigits.carry H (L-(k+1))=0 ∧
      DecimalDigits.carry G (L-(k+1))=1 ∧
      DecimalDigits.carry F (L-(k+1))=0 ∧ DecimalDigits.carry E (L-(k+1))=0) ∧
    (I k=12 →
    (H k=4 ∧ G k=9 ∧ F k=9 ∧ E k=9 ∧
      DecimalDigits.carry I (L-(k+1))=0 ∧ DecimalDigits.carry H (L-(k+1))=0 ∧ DecimalDigits.carry G (L-(k+1))=1 ∧ DecimalDigits.carry F (L-(k+1))=0 ∧ DecimalDigits.carry E (L-(k+1))=0) ∨
    (H k=4 ∧ G k=10 ∧ DecimalDigits.carry I (L-(k+1))=0 ∧ DecimalDigits.carry H (L-(k+1))=1 ∧
      F k=DecimalDigits.carry G (L-(k+1)) ∧ E k=2*F k+1+DecimalDigits.carry F (L-(k+1))) ∨
    (H k=5 ∧ G k=11 ∧ DecimalDigits.carry I (L-(k+1))=1 ∧ DecimalDigits.carry H (L-(k+1))=0 ∧
      F k=2+DecimalDigits.carry G (L-(k+1)) ∧ E k=2*F k+1+DecimalDigits.carry F (L-(k+1))) ∨
    (H k=5 ∧ G k=12 ∧ F k=4 ∧ E k=9 ∧
      DecimalDigits.carry I (L-(k+1))=1 ∧ DecimalDigits.carry H (L-(k+1))=1 ∧ DecimalDigits.carry G (L-(k+1))=0 ∧ DecimalDigits.carry F (L-(k+1))=0 ∧ DecimalDigits.carry E (L-(k+1))=0))) :=
  Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact.refine_fourteen_ten_nine_run_twelve_contact
    R K S L N M V v r q j I H G F E A P C a b c d e f g h x y z v0 w n history hi12 hi13

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) :
    FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s ∧ columnSum i L 14=5 ∧ columnSum i L 15=9 ∧
    16<L ∧ (columnSum i L 16=9 ∨ columnSum i L 16=12 ∨
      columnSum i L 16=13 ∨ columnSum i L 16=14) ∧
    (∃ k, 16≤k ∧ k+1<L ∧ ((columnSum i L) k=12 ∨ (columnSum i L) k=13 ∨ (columnSum i L) k=14) ∧
      DecimalDigits.carry (columnSum i L) k=0 ∧ DecimalDigits.carry (columnSum h L) k=1 ∧ DecimalDigits.carry (columnSum g L) k=0 ∧ DecimalDigits.carry (columnSum f L) k=1 ∧
      DecimalDigits.carry (columnSum i L) (L-k)=1 ∧ DecimalDigits.carry (columnSum h L) (L-k)=0 ∧
      DecimalDigits.carry (columnSum g L) (L-k)=1 ∧ DecimalDigits.carry (columnSum f L) (L-k)=0 ∧ DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
      (∀ m, 16≤m → m<k → (columnSum i L) m=9 ∧ (columnSum h L) m=9 ∧ (columnSum g L) m=9 ∧ (columnSum f L) m=9 ∧ (columnSum e L) m=9) ∧ k%2=0 ∧
    ((columnSum i L) k=13 → (columnSum h L) k=6 ∧ (columnSum g L) k=14 ∧ (columnSum f L) k=9 ∧ (columnSum e L) k=9 ∧
      DecimalDigits.carry (columnSum i L) (L-(k+1))=0 ∧
      DecimalDigits.carry (columnSum h L) (L-(k+1))=1 ∧
      DecimalDigits.carry (columnSum g L) (L-(k+1))=1 ∧
      DecimalDigits.carry (columnSum f L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum e L) (L-(k+1))=0) ∧
    ((columnSum i L) k=14 → (columnSum h L) k=9 ∧ (columnSum g L) k=9 ∧ (columnSum f L) k=9 ∧ (columnSum e L) k=9 ∧
      DecimalDigits.carry (columnSum i L) (L-(k+1))=1 ∧
      DecimalDigits.carry (columnSum h L) (L-(k+1))=0 ∧
      DecimalDigits.carry (columnSum g L) (L-(k+1))=1 ∧
      DecimalDigits.carry (columnSum f L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum e L) (L-(k+1))=0) ∧
    ((columnSum i L) k=12 →
    ((columnSum h L) k=4 ∧ (columnSum g L) k=9 ∧ (columnSum f L) k=9 ∧ (columnSum e L) k=9 ∧
      DecimalDigits.carry (columnSum i L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum h L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum g L) (L-(k+1))=1 ∧ DecimalDigits.carry (columnSum f L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum e L) (L-(k+1))=0) ∨
    ((columnSum h L) k=4 ∧ (columnSum g L) k=10 ∧ DecimalDigits.carry (columnSum i L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum h L) (L-(k+1))=1 ∧
      (columnSum f L) k=DecimalDigits.carry (columnSum g L) (L-(k+1)) ∧ (columnSum e L) k=2*(columnSum f L) k+1+DecimalDigits.carry (columnSum f L) (L-(k+1))) ∨
    ((columnSum h L) k=5 ∧ (columnSum g L) k=11 ∧ DecimalDigits.carry (columnSum i L) (L-(k+1))=1 ∧ DecimalDigits.carry (columnSum h L) (L-(k+1))=0 ∧
      (columnSum f L) k=2+DecimalDigits.carry (columnSum g L) (L-(k+1)) ∧ (columnSum e L) k=2*(columnSum f L) k+1+DecimalDigits.carry (columnSum f L) (L-(k+1))) ∨
    ((columnSum h L) k=5 ∧ (columnSum g L) k=12 ∧ (columnSum f L) k=4 ∧ (columnSum e L) k=9 ∧
      DecimalDigits.carry (columnSum i L) (L-(k+1))=1 ∧ DecimalDigits.carry (columnSum h L) (L-(k+1))=1 ∧ DecimalDigits.carry (columnSum g L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum f L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum e L) (L-(k+1))=0))) :=
  Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact.actual_fourteen_ten_nine_run_twelve_contact
    t tI L N M V K0 W0 v i h g f e a p c s history hi7 hi8 hi9 hi12 hi13

#print Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact.refine_fourteen_ten_nine_run_twelve_contact
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact.refine_fourteen_ten_nine_run_twelve_contact
#print Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact.actual_fourteen_ten_nine_run_twelve_contact
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact.actual_fourteen_ten_nine_run_twelve_contact

#check @Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact.refine_fourteen_ten_nine_run_twelve_contact
#check @Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact.actual_fourteen_ten_nine_run_twelve_contact
