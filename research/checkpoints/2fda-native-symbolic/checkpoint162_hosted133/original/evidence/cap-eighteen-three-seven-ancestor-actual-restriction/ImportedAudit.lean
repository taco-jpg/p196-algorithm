import P196.CapEighteenThreeSevenAncestorActualRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196FirstGrowingFifteenIncomingHistory
open Actual196FirstGrowingFifteenTwoMapCoupling
open Actual196FirstGrowingFifteenHeadEighteenNextPorts
open Actual196FirstGrowingFifteenHeadEighteenIncoming
open Actual196FirstGrowingFifteenEThreePortsCoupling
open Actual196FirstGrowingFifteenEThreePortsActual
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196CommonSourceHeadEighteenGrowingFrame
open Actual196FirstGrowingFifteenEThreeNinthActual
open CapI18LowOneEighteenThreeSevenAncestor
open CapEighteenThreeSevenAncestorActualRestriction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t R K c d x y z v0 w n : Nat) (r q : Nat → Nat)
    (hr : Canonical (orbit 196 t) r R)
    (head : HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v0 w n)
    (hc : c=0) (hd : d=1) : 1≤x+y+z :=
  @CapEighteenThreeSevenAncestorActualRestriction.actual_head_zero_one_ancestor_nonzero t R K c d x y z v0 w n r q hr head hc hd

#check @CapEighteenThreeSevenAncestorActualRestriction.actual_head_zero_one_ancestor_nonzero
#print axioms CapEighteenThreeSevenAncestorActualRestriction.actual_head_zero_one_ancestor_nonzero

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenNinthAncestorRestrictedActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s :=
  @CapEighteenThreeSevenAncestorActualRestriction.refine_fifteen_ninth_actual_ancestor_restriction t tI L N M V K0 W0 v i h g f e a p c s history

#check @CapEighteenThreeSevenAncestorActualRestriction.refine_fifteen_ninth_actual_ancestor_restriction
#print axioms CapEighteenThreeSevenAncestorActualRestriction.refine_fifteen_ninth_actual_ancestor_restriction

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenNinthAncestorRestrictedActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s :=
  @CapEighteenThreeSevenAncestorActualRestriction.fifteen_ninth_actual_ancestor_restriction_preserves t tI L N M V K0 W0 v i h g f e a p c s history

#check @CapEighteenThreeSevenAncestorActualRestriction.fifteen_ninth_actual_ancestor_restriction_preserves
#print axioms CapEighteenThreeSevenAncestorActualRestriction.fifteen_ninth_actual_ancestor_restriction_preserves


#check @CapEighteenThreeSevenAncestorActualRestriction.actual_head_zero_one_ancestor_nonzero
#check @CapEighteenThreeSevenAncestorActualRestriction.refine_fifteen_ninth_actual_ancestor_restriction
#check @CapEighteenThreeSevenAncestorActualRestriction.fifteen_ninth_actual_ancestor_restriction_preserves
