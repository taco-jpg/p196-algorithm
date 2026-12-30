import P196.Orbit196.ArbitraryZeroReset.TwelfthPrefix.EarlierPrefixFinite

set_option autoImplicit false
set_option Elab.async false
open Direct196Overflow.AZeroTwelfthEarlierPrefixFinite

example : earlierPairs [2,4,17,14] =
    [([1,2,8,17],[10,1,7,9]),([1,2,8,17],[10,10,7,9])] := earlier_pairs_2417

example : earlierPairs [2,7,7,9] =
    [([11,5,2,7],[5,12,10,13]),
     ([11,5,2,16],[5,12,10,17]),
     ([11,5,11,7],[5,12,15,3]),
     ([11,5,11,16],[5,12,15,7])] := earlier_pairs_277_nine

example : earlierPairs [2,7,7,12] =
    [([11,5,2,9],[5,12,10,14])] := earlier_pairs_277_twelve

#print axioms earlier_pairs_2417
#print axioms earlier_pairs_277_nine
#print axioms earlier_pairs_277_twelve
