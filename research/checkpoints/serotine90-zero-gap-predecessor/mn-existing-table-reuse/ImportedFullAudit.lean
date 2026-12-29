import P196.Direct196Nongrowth.MNExistingRankLookup
open SevenColumn.Certificate
open P196.Direct196Nongrowth
open P196.Direct196Nongrowth.MNExistingRankLookup
set_option autoImplicit false
set_option Elab.async false

example :
    (mCandidates ++ nCandidates).all
      (fun w => decide (lookup EarlierFiveAncestryCuts.rankTree w = none)) = true :=
  earlier_five_lookup_none

example :
    (mCandidates ++ nCandidates).all
      (fun w => decide (lookup D17NewDependentRankCuts.rankTree w = none)) = true :=
  d17_lookup_none

example :
    (mCandidates ++ nCandidates).all
      (fun w => decide (lookup FSixteenHighTailRankCertificate.rankTree w = none)) = true :=
  f16_lookup_none

#print axioms earlier_five_lookup_none
#print axioms d17_lookup_none
#print axioms f16_lookup_none
