import P196.Direct196Nongrowth.EarlierFiveAncestryCuts
import P196.Direct196Nongrowth.D17NewDependentRankCuts

/-!
SOURCE_ONLY_UNCOMPILED. Bounded literal lookup checks only.
No listed K/L word occurs in either of these two certificate trees.
No listed G14 non-F16 word occurs in either tree either.
This does not assert global absence or exclude any actual orbit.
L words remain provisional candidates. Only lookup is reduced.
No inverse, rank propagation or accepted row proof is re-executed.
EarlierFive source:85a538837b8a211fca4c8a3357781cf8473a3860.
D17 tree directly read:f4c84c0b3b263479c576b8db2a6defa1757f4e41.
Root reports literal tree preservation in accepted marker source9d55b821.
G14 delta is Root's exact cached19d190 extraction, with ranks retained below.
-/
namespace P196.Direct196Nongrowth.KLG14AcceptedTreeLookup
open SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

def kCandidates : List Word := [[8,8,17,9,10],[8,8,17,9,15],[8,8,17,9,13],[8,8,17,9,17],[8,8,17,14,5],[8,8,17,14,7]]
def lCandidates : List Word := [[4,4,8,9,15],[4,4,8,14,14],[4,4,8,9,17],[4,4,8,14,17],[4,4,8,9,16],[4,4,8,14,16],[4,4,8,9,18],[4,4,8,14,18],[4,4,8,17,2],[4,4,8,17,3]]
def g14NewRows : List (Word × Nat) :=
  [([1,18,16,12,3],0),([1,12,0,1,3],0),([6,0,10,0,12],2),([3,4,1,2,7],7),([3,17,14,5,7],1),([6,0,10,5,2],2),([6,5,0,1,2],2),([6,5,0,5,12],5),([6,5,4,15,16],5),([6,8,2,4,14],8),([12,1,0,2,5],3),([7,15,9,11,14],2),([12,1,0,2,14],3),([12,1,0,11,5],3),([12,1,0,11,14],3),([12,10,0,2,5],3),([12,10,0,2,14],3),([12,10,0,11,14],6),([12,10,0,11,5],6),([12,10,9,11,5],6),([12,10,9,11,14],6),([15,2,0,4,9],0),([15,11,0,4,9],3)]
def g14NewWords : List Word := g14NewRows.map (fun row => row.1)

theorem earlier_five_KL_lookup_none :
    (kCandidates ++ lCandidates).all (fun w =>
      decide (lookup P196.Direct196Nongrowth.EarlierFiveAncestryCuts.rankTree w = none))
      = true := by
  decide

theorem d17_KL_lookup_none :
    (kCandidates ++ lCandidates).all (fun w =>
      decide (lookup P196.Direct196Nongrowth.D17NewDependentRankCuts.rankTree w = none))
      = true := by
  decide

theorem earlier_five_G14_delta_lookup_none :
    g14NewWords.all (fun w =>
      decide (lookup P196.Direct196Nongrowth.EarlierFiveAncestryCuts.rankTree w = none))
      = true := by
  decide

theorem d17_G14_delta_lookup_none :
    g14NewWords.all (fun w =>
      decide (lookup P196.Direct196Nongrowth.D17NewDependentRankCuts.rankTree w = none))
      = true := by
  decide

#print axioms earlier_five_KL_lookup_none
#print axioms d17_KL_lookup_none
#print axioms earlier_five_G14_delta_lookup_none
#print axioms d17_G14_delta_lookup_none
end P196.Direct196Nongrowth.KLG14AcceptedTreeLookup
