import P196.Direct196Nongrowth.KLG14AcceptedTreeLookup
open SevenColumn.Certificate
open P196.Direct196Nongrowth.KLG14AcceptedTreeLookup
set_option autoImplicit false

example :
    (kCandidates ++ lCandidates).all (fun w =>
      decide (lookup P196.Direct196Nongrowth.EarlierFiveAncestryCuts.rankTree w = none))
      = true := earlier_five_KL_lookup_none

example :
    (kCandidates ++ lCandidates).all (fun w =>
      decide (lookup P196.Direct196Nongrowth.D17NewDependentRankCuts.rankTree w = none))
      = true := d17_KL_lookup_none

example :
    g14NewWords.all (fun w =>
      decide (lookup P196.Direct196Nongrowth.EarlierFiveAncestryCuts.rankTree w = none))
      = true := earlier_five_G14_delta_lookup_none

example :
    g14NewWords.all (fun w =>
      decide (lookup P196.Direct196Nongrowth.D17NewDependentRankCuts.rankTree w = none))
      = true := d17_G14_delta_lookup_none

#print axioms earlier_five_KL_lookup_none
#print axioms d17_KL_lookup_none
#print axioms earlier_five_G14_delta_lookup_none
#print axioms d17_G14_delta_lookup_none
