import P196.Orbit196.ArbitraryZeroReset.TwelfthPrefix.EarlierPrefixFinite

/-!
Only the previously uncovered fourth values 10, 11, 13, 14 are evaluated.
The existing cases 9 and 12 are imported unchanged. These are exact finite
prefix-filter statements, not complete-word or original196 occurrence claims.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Overflow.AZeroTwelfthEarlierSelectorFinite
open Agent124.CodeCert SevenColumn.Certificate
open Direct196Overflow.AZeroTwelfthEarlierPrefixFinite

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def SelectedTargets (B : List Nat) : Prop :=
  B = [2,4,17,14] ∨ B = [2,7,7,9] ∨ B = [2,7,7,12]

theorem late_preds_277_thirteen :
    latePreds [2,7,7,13] = [] := by
  decide +kernel

theorem late_preds_277_fourteen :
    latePreds [2,7,7,14] = [] := by
  decide +kernel

theorem earlier_pairs_277_ten :
    earlierPairs [2,7,7,10] =
      [([11,5,2,8],[5,12,10,13]),
       ([11,5,2,17],[5,12,10,18]),
       ([11,5,11,8],[5,12,15,3]),
       ([11,5,11,17],[5,12,15,8])] := by
  decide +kernel

theorem earlier_pairs_277_eleven :
    earlierPairs [2,7,7,11] =
      [([11,5,2,9],[5,12,10,14]),
       ([11,5,2,18],[5,12,10,18]),
       ([11,5,11,18],[5,12,15,8])] := by
  decide +kernel

theorem finite_gap_control :
    (([11,5,2,8],[5,12,10,13]) ∈ earlierPairs [2,7,7,10] ∧
      ¬ SelectedTargets [2,7,7,10]) ∧
    (([11,5,2,9],[5,12,10,14]) ∈ earlierPairs [2,7,7,11] ∧
      ¬ SelectedTargets [2,7,7,11]) ∧
    (lookupC Agent124.FwdW3.fset (wordCode [13,5,9])).isSome = true := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · rw [earlier_pairs_277_ten]
    simp
  · simp [SelectedTargets]
  · rw [earlier_pairs_277_eleven]
    simp
  · simp [SelectedTargets]
  · decide +kernel

#print axioms late_preds_277_thirteen
#print axioms late_preds_277_fourteen
#print axioms earlier_pairs_277_ten
#print axioms earlier_pairs_277_eleven
#print axioms finite_gap_control
end Direct196Overflow.AZeroTwelfthEarlierSelectorFinite
