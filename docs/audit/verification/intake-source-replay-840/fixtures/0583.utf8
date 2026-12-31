import P196.Foundations.LychrelDigitSums

/-!
A saved failed-route witness for the retained R2 local whole-word argument.
These fourteen explicit admissible words satisfy the thirteen complete
updates and the selected reverse-port conditions. The terminal source
has width19 and R has width20. This is a finite-word certificate only:
no membership in orbit196, actual predecessor history or FirstHitSegment
is asserted. The separate original R2 branch remains open.
-/
namespace Actual196C2BOneHNineRetainedTwoWordWitness

open DecimalDigits FoldedDecimal NormalizationBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def wordDN (i : Nat) : Nat :=
  [10,3,3,2,5,9,15,2,9,18,9,2,15,9,5,2,3,3,10].getD i 0

def wordCN (i : Nat) : Nat :=
  [1,4,6,5,7,15,5,8,12,8,8,12,8,5,15,7,5,6,4,1].getD i 0

def wordBN (i : Nat) : Nat :=
  [2,8,12,10,15,10,11,17,4,17,17,4,17,11,10,15,10,12,8,2].getD i 0

def wordEN (i : Nat) : Nat :=
  [4,17,5,2,12,2,4,15,10,15,15,10,15,4,2,12,2,5,17,4].getD i 0

def wordR (i : Nat) : Nat :=
  [9,14,11,5,4,5,9,11,2,12,12,2,11,9,5,4,5,11,14,9].getD i 0

def wordH (i : Nat) : Nat :=
  [10,4,7,7,9,9,15,1,4,5,6,5,4,1,15,9,9,7,7,4,10].getD i 0

def wordU (i : Nat) : Nat :=
  [1,5,11,14,17,9,5,7,5,9,11,11,9,5,7,5,9,17,14,11,5,1].getD i 0

def wordQ (i : Nat) : Nat :=
  [2,11,3,10,15,9,11,14,11,9,3,3,9,11,14,11,9,15,10,3,11,2].getD i 0

def wordP (i : Nat) : Nat :=
  [5,2,8,1,12,0,4,10,3,9,7,7,9,3,10,4,0,12,1,8,2,5].getD i 0

def wordF (i : Nat) : Nat :=
  [10,4,16,3,4,1,9,0,7,18,14,14,18,7,0,9,1,4,3,16,4,10].getD i 0

def wordA (i : Nat) : Nat :=
  [1,5,11,10,7,5,10,9,7,16,14,10,14,16,7,9,10,5,7,10,11,5,1].getD i 0

def wordE (i : Nat) : Nat :=
  [2,11,3,1,15,11,0,9,16,13,10,2,10,13,16,9,0,11,15,1,3,11,2].getD i 0

def wordD (i : Nat) : Nat :=
  [5,2,7,3,11,3,2,9,13,8,1,6,1,8,13,9,2,3,11,3,7,2,5].getD i 0

def wordS (i : Nat) : Nat :=
  [10,4,14,7,2,7,5,9,6,17,2,12,2,17,6,9,5,7,2,7,14,4,10].getD i 0

private theorem admissible_of_finite
    (q : Nat → Nat) (K : Nat)
    (hK : 0<K) (hhead : 0<q 0)
    (hbound : ∀ i : Fin K, q i.val≤18)
    (hsym : ∀ i : Fin K, q i.val=q (K-1-i.val))
    (hcenter : ∀ i : Fin K, i.val=K-1-i.val → q i.val%2=0) :
    Admissible K q := by
  exact ⟨hK,hhead,(fun i hi => hbound ⟨i,hi⟩),
    (fun i hi => hsym ⟨i,hi⟩),
    (fun i hi hmid => hcenter ⟨i,hi⟩ hmid)⟩

private theorem whole_map_of_finite
    (q r : Nat → Nat) (K L : Nat)
    (h : ∀ i : Fin L, nextColumns q K i.val=r i.val) :
    ∀ i, i<L → nextColumns q K i=r i := by
  intro i hi
  exact h ⟨i,hi⟩

theorem local_words_admissible :
    Admissible 19 wordDN ∧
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
    Admissible 23 wordS := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact admissible_of_finite wordDN 19
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact admissible_of_finite wordCN 20
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact admissible_of_finite wordBN 20
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact admissible_of_finite wordEN 20
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact admissible_of_finite wordR 20
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact admissible_of_finite wordH 21
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact admissible_of_finite wordU 22
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact admissible_of_finite wordQ 22
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact admissible_of_finite wordP 22
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact admissible_of_finite wordF 22
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact admissible_of_finite wordA 23
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact admissible_of_finite wordE 23
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact admissible_of_finite wordD 23
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact admissible_of_finite wordS 23
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

theorem local_whole_maps :
    (∀ i, i<20 → nextColumns wordDN 19 i=wordCN i) ∧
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
    (∀ i, i<23 → nextColumns wordD 23 i=wordS i) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact whole_map_of_finite wordDN wordCN 19 20
      (by decide +kernel)
  · exact whole_map_of_finite wordCN wordBN 20 20
      (by decide +kernel)
  · exact whole_map_of_finite wordBN wordEN 20 20
      (by decide +kernel)
  · exact whole_map_of_finite wordEN wordR 20 20
      (by decide +kernel)
  · exact whole_map_of_finite wordR wordH 20 21
      (by decide +kernel)
  · exact whole_map_of_finite wordH wordU 21 22
      (by decide +kernel)
  · exact whole_map_of_finite wordU wordQ 22 22
      (by decide +kernel)
  · exact whole_map_of_finite wordQ wordP 22 22
      (by decide +kernel)
  · exact whole_map_of_finite wordP wordF 22 22
      (by decide +kernel)
  · exact whole_map_of_finite wordF wordA 22 23
      (by decide +kernel)
  · exact whole_map_of_finite wordA wordE 23 23
      (by decide +kernel)
  · exact whole_map_of_finite wordE wordD 23 23
      (by decide +kernel)
  · exact whole_map_of_finite wordD wordS 23 23
      (by decide +kernel)

theorem local_modes_and_ports :
    DecimalDigits.carry wordDN 19=1 ∧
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
    DecimalDigits.carry wordA (23-7)=0 := by
  decide +kernel

theorem local_fixed_prefixes :
    [wordDN 0,wordDN 1,wordDN 2,wordDN 3,wordDN 4,wordDN 5,wordDN 6,wordDN 7,wordDN 8]=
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
      [10,4,14,7,2,7,5,9] := by
  decide +kernel

#print axioms local_words_admissible
#print axioms local_whole_maps
#print axioms local_modes_and_ports
#print axioms local_fixed_prefixes

end Actual196C2BOneHNineRetainedTwoWordWitness
