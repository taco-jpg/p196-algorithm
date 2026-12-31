import P196.Actual196C2BOneHNineRetainedTwoWordWitness

open DecimalDigits FoldedDecimal NormalizationBridge
open Actual196C2BOneHNineRetainedTwoWordWitness

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : Admissible 19 wordDN ∧
    Admissible 20 wordCN ∧
    Admissible 20 wordBN ∧
    Admissible 20 wordEN ∧
    Admissible 20 wordR ∧
    Admissible 21 wordH ∧
    Admissible 22 wordU ∧
    Admissible 22 wordQ ∧
    Admissible 22 wordP ∧
    Admissible 22 wordF ∧
    Admissible 23 wordA ∧
    Admissible 23 wordE ∧
    Admissible 23 wordD ∧
    Admissible 23 wordS :=
  Actual196C2BOneHNineRetainedTwoWordWitness.local_words_admissible

#print Actual196C2BOneHNineRetainedTwoWordWitness.local_words_admissible
#print axioms Actual196C2BOneHNineRetainedTwoWordWitness.local_words_admissible

example : (∀ i, i<20 → nextColumns wordDN 19 i=wordCN i) ∧
    (∀ i, i<20 → nextColumns wordCN 20 i=wordBN i) ∧
    (∀ i, i<20 → nextColumns wordBN 20 i=wordEN i) ∧
    (∀ i, i<20 → nextColumns wordEN 20 i=wordR i) ∧
    (∀ i, i<21 → nextColumns wordR 20 i=wordH i) ∧
    (∀ i, i<22 → nextColumns wordH 21 i=wordU i) ∧
    (∀ i, i<22 → nextColumns wordU 22 i=wordQ i) ∧
    (∀ i, i<22 → nextColumns wordQ 22 i=wordP i) ∧
    (∀ i, i<22 → nextColumns wordP 22 i=wordF i) ∧
    (∀ i, i<23 → nextColumns wordF 22 i=wordA i) ∧
    (∀ i, i<23 → nextColumns wordA 23 i=wordE i) ∧
    (∀ i, i<23 → nextColumns wordE 23 i=wordD i) ∧
    (∀ i, i<23 → nextColumns wordD 23 i=wordS i) :=
  Actual196C2BOneHNineRetainedTwoWordWitness.local_whole_maps

#print Actual196C2BOneHNineRetainedTwoWordWitness.local_whole_maps
#print axioms Actual196C2BOneHNineRetainedTwoWordWitness.local_whole_maps

example : DecimalDigits.carry wordDN 19=1 ∧
    DecimalDigits.carry wordCN 20=0 ∧
    DecimalDigits.carry wordBN 20=0 ∧
    DecimalDigits.carry wordEN 20=0 ∧
    DecimalDigits.carry wordR 20=1 ∧
    DecimalDigits.carry wordH 21=1 ∧
    DecimalDigits.carry wordU 22=0 ∧
    DecimalDigits.carry wordQ 22=0 ∧
    DecimalDigits.carry wordP 22=0 ∧
    DecimalDigits.carry wordF 22=1 ∧
    DecimalDigits.carry wordA 23=0 ∧
    DecimalDigits.carry wordE 23=0 ∧
    DecimalDigits.carry wordD 23=0 ∧
    DecimalDigits.carry wordS 23=1 ∧
    DecimalDigits.carry wordDN 8=0 ∧
    DecimalDigits.carry wordDN 9=0 ∧
    DecimalDigits.carry wordDN (19-8)=1 ∧
    DecimalDigits.carry wordDN (19-9)=1 ∧
    DecimalDigits.carry wordCN (20-9)=0 ∧
    DecimalDigits.carry wordP (22-7)=1 ∧
    DecimalDigits.carry wordF (22-7)=0 ∧
    DecimalDigits.carry wordA (23-7)=0 :=
  Actual196C2BOneHNineRetainedTwoWordWitness.local_modes_and_ports

#print Actual196C2BOneHNineRetainedTwoWordWitness.local_modes_and_ports
#print axioms Actual196C2BOneHNineRetainedTwoWordWitness.local_modes_and_ports

example : [wordDN 0,wordDN 1,wordDN 2,wordDN 3,wordDN 4,wordDN 5,wordDN 6,wordDN 7,wordDN 8]=
      [10,3,3,2,5,9,15,2,9] ∧
    [wordCN 0,wordCN 1,wordCN 2,wordCN 3,wordCN 4,wordCN 5,wordCN 6,wordCN 7,wordCN 8]=
      [1,4,6,5,7,15,5,8,12] ∧
    [wordBN 0,wordBN 1,wordBN 2,wordBN 3,wordBN 4,wordBN 5,wordBN 6,wordBN 7,wordBN 8]=
      [2,8,12,10,15,10,11,17,4] ∧
    [wordEN 0,wordEN 1,wordEN 2,wordEN 3,wordEN 4,wordEN 5,wordEN 6,wordEN 7,wordEN 8]=
      [4,17,5,2,12,2,4,15,10] ∧
    [wordR 0,wordR 1,wordR 2,wordR 3,wordR 4,wordR 5,wordR 6,wordR 7,wordR 8]=
      [9,14,11,5,4,5,9,11,2] ∧
    [wordF 0,wordF 1,wordF 2,wordF 3,wordF 4,wordF 5,wordF 6,wordF 7]=
      [10,4,16,3,4,1,9,0] ∧
    [wordA 0,wordA 1,wordA 2,wordA 3,wordA 4,wordA 5,wordA 6,wordA 7]=
      [1,5,11,10,7,5,10,9] ∧
    [wordE 0,wordE 1,wordE 2,wordE 3,wordE 4,wordE 5,wordE 6,wordE 7]=
      [2,11,3,1,15,11,0,9] ∧
    [wordD 0,wordD 1,wordD 2,wordD 3,wordD 4,wordD 5,wordD 6,wordD 7]=
      [5,2,7,3,11,3,2,9] ∧
    [wordS 0,wordS 1,wordS 2,wordS 3,wordS 4,wordS 5,wordS 6,wordS 7]=
      [10,4,14,7,2,7,5,9] :=
  Actual196C2BOneHNineRetainedTwoWordWitness.local_fixed_prefixes

#print Actual196C2BOneHNineRetainedTwoWordWitness.local_fixed_prefixes
#print axioms Actual196C2BOneHNineRetainedTwoWordWitness.local_fixed_prefixes


#check @Actual196C2BOneHNineRetainedTwoWordWitness.local_words_admissible
#check @Actual196C2BOneHNineRetainedTwoWordWitness.local_whole_maps
#check @Actual196C2BOneHNineRetainedTwoWordWitness.local_modes_and_ports
#check @Actual196C2BOneHNineRetainedTwoWordWitness.local_fixed_prefixes
