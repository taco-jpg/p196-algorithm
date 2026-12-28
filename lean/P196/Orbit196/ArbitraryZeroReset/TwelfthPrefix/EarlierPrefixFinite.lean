import P196.Prefixes.Framework.InverseEnumeration
import P196.Prefixes.Decimal196.ThreeDigitForwardInvariant.States.Tree

/-!
Three exact finite predecessor-pair equalities extracted from the earlier
source-only AZeroTwelfthEarlierPrefixCases. The inverse transducer and
forward tree are the already accepted definitions. No realizability or
whole P196 conclusion is asserted.
-/
namespace Direct196Overflow.AZeroTwelfthEarlierPrefixFinite

open Agent124.CodeCert SevenColumn.Certificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def latePreds (p : List Nat) : List (List Nat) :=
  (SevenColumn.prefixPredecessors p).filter (fun q =>
    (lookupC Agent124.FwdW3.fset (wordCode (q.take 3))).isSome)

def earlierPairs (p : List Nat) : List (List Nat × List Nat) :=
  (latePreds p).flatMap (fun q => (latePreds q).map (fun r => (q,r)))

theorem earlier_pairs_2417 :
    earlierPairs [2,4,17,14] =
      [([1,2,8,17],[10,1,7,9]),([1,2,8,17],[10,10,7,9])] := by
  decide +kernel

theorem earlier_pairs_277_nine :
    earlierPairs [2,7,7,9] =
      [([11,5,2,7],[5,12,10,13]),
       ([11,5,2,16],[5,12,10,17]),
       ([11,5,11,7],[5,12,15,3]),
       ([11,5,11,16],[5,12,15,7])] := by
  decide +kernel

theorem earlier_pairs_277_twelve :
    earlierPairs [2,7,7,12] =
      [([11,5,2,9],[5,12,10,14])] := by
  decide +kernel

#print axioms earlier_pairs_2417
#print axioms earlier_pairs_277_nine
#print axioms earlier_pairs_277_twelve
end Direct196Overflow.AZeroTwelfthEarlierPrefixFinite
