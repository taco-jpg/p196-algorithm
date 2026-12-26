import P196.Direct196Overflow.AZeroOlderRPrefixObstruction
open Direct196Overflow
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFoldedPredecessorExperiment
open Direct196Overflow.AZeroProductChoiceCompleteness
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroTenRowCentreCounterpath
set_option autoImplicit false
set_option Elab.async false
open Direct196Overflow.AZeroOlderRPrefixObstruction

#check (actual_pairPaths_member : ∀ (n : Nat) (q : Nat → Nat) (_ha : Admissible n q)
    (target : List Nat) (j fuel : Nat) (left : List Nat)
    (_hfit : j+fuel≤n)
    (_hout : ∀ i, j≤i → i<j+fuel →
      nextColumns q n i=target.getD i 0),
    ∃ path : List Nat,
      (path,actualState n q (j+fuel)) ∈
        pairPaths target fuel j (actualState n q j) left)
#print axioms Direct196Overflow.AZeroOlderRPrefixObstruction.actual_pairPaths_member

#check (prefix_nine_nine_eleven_forces_no_growth : ∀ (n : Nat) (q : Nat → Nat) (_ha : Admissible n q)
    (_hfit : 3≤n)
    (_h0 : nextColumns q n 0=9)
    (_h1 : nextColumns q n 1=9)
    (_h2 : nextColumns q n 2=11),
    carry q n=0)
#print axioms Direct196Overflow.AZeroOlderRPrefixObstruction.prefix_nine_nine_eleven_forces_no_growth

#check (counterpath_R_has_no_admissible_predecessor : ∀ (n : Nat) (q : Nat → Nat) (_ha : Admissible n q)
    (_hwidth : n+carry q n=r18.length)
    (_hmap : ∀ i, i<r18.length → nextColumns q n i=r18.getD i 0),
    False)
#print axioms Direct196Overflow.AZeroOlderRPrefixObstruction.counterpath_R_has_no_admissible_predecessor
