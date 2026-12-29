import P196.Direct196Nongrowth.EarlierFiveAncestryCuts
import P196.Direct196Nongrowth.D17NewDependentRankCuts

/-!
SOURCE_ONLY_UNCOMPILED. New seven-word literal lookup projection only.
No inverse enumeration, rank propagation, accepted row proof, or earlier K/L
lookup is run. A lookup-none result is not an orbit impossibility statement.
The two N words remain preliminary. D17's held pre-marker f4c84c source has
the same literal tree as Root's accepted marker-selected 9d55 source.
-/
namespace P196.Direct196Nongrowth.MNExistingRankLookup
open SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

def mCandidates : List Word := [[2,2,4,4,17],[2,2,4,4,18],[2,2,4,7,7],[2,2,4,7,8],[2,2,4,7,9]]

def nCandidates : List Word := [[1,1,2,2,8],[1,1,2,2,9]]

theorem earlier_five_lookup_none :
    (mCandidates ++ nCandidates).all
      (fun w => decide (lookup EarlierFiveAncestryCuts.rankTree w = none)) = true := by
  decide

theorem d17_lookup_none :
    (mCandidates ++ nCandidates).all
      (fun w => decide (lookup D17NewDependentRankCuts.rankTree w = none)) = true := by
  decide

#print axioms earlier_five_lookup_none
#print axioms d17_lookup_none
end P196.Direct196Nongrowth.MNExistingRankLookup
