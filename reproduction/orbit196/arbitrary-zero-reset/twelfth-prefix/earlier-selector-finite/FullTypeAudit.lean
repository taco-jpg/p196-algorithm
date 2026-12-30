import P196.Orbit196.ArbitraryZeroReset.TwelfthPrefix.EarlierSelectorFinite

namespace Direct196Overflow.AZeroTwelfthEarlierSelectorFiniteAudit
open Agent124.CodeCert SevenColumn.Certificate
open Direct196Overflow.AZeroTwelfthEarlierPrefixFinite
open Direct196Overflow.AZeroTwelfthEarlierSelectorFinite
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example :
    latePreds [2,7,7,13] = [] := by
  exact @Direct196Overflow.AZeroTwelfthEarlierSelectorFinite.late_preds_277_thirteen

#print axioms Direct196Overflow.AZeroTwelfthEarlierSelectorFinite.late_preds_277_thirteen

example :
    latePreds [2,7,7,14] = [] := by
  exact @Direct196Overflow.AZeroTwelfthEarlierSelectorFinite.late_preds_277_fourteen

#print axioms Direct196Overflow.AZeroTwelfthEarlierSelectorFinite.late_preds_277_fourteen

example :
    earlierPairs [2,7,7,10] =
      [([11,5,2,8],[5,12,10,13]),
       ([11,5,2,17],[5,12,10,18]),
       ([11,5,11,8],[5,12,15,3]),
       ([11,5,11,17],[5,12,15,8])] := by
  exact @Direct196Overflow.AZeroTwelfthEarlierSelectorFinite.earlier_pairs_277_ten

#print axioms Direct196Overflow.AZeroTwelfthEarlierSelectorFinite.earlier_pairs_277_ten

example :
    earlierPairs [2,7,7,11] =
      [([11,5,2,9],[5,12,10,14]),
       ([11,5,2,18],[5,12,10,18]),
       ([11,5,11,18],[5,12,15,8])] := by
  exact @Direct196Overflow.AZeroTwelfthEarlierSelectorFinite.earlier_pairs_277_eleven

#print axioms Direct196Overflow.AZeroTwelfthEarlierSelectorFinite.earlier_pairs_277_eleven

example :
    (([11,5,2,8],[5,12,10,13]) ∈ earlierPairs [2,7,7,10] ∧
      ¬ SelectedTargets [2,7,7,10]) ∧
    (([11,5,2,9],[5,12,10,14]) ∈ earlierPairs [2,7,7,11] ∧
      ¬ SelectedTargets [2,7,7,11]) ∧
    (lookupC Agent124.FwdW3.fset (wordCode [13,5,9])).isSome = true := by
  exact @Direct196Overflow.AZeroTwelfthEarlierSelectorFinite.finite_gap_control

#print axioms Direct196Overflow.AZeroTwelfthEarlierSelectorFinite.finite_gap_control

end Direct196Overflow.AZeroTwelfthEarlierSelectorFiniteAudit
