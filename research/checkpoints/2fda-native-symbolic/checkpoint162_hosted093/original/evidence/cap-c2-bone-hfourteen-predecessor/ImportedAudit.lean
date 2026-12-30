import P196.Actual196C2BOneHFourteenPredecessor

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196SourceNineE8HighFourthCertificate
open Actual196SourceNineE8HighFourthObstruction
open Actual196C2BOneHFourteenPredecessorCertificate
open Actual196C2BOneHFourteenPredecessor

set_option autoImplicit false

example : ∀ (t L p r : Nat) (d : Nat → Nat) (_hL : 6≤L)
    (_hpbit : p<2) (_hrbit : r<2)
    (_hd : Canonical (orbit 196 t) d L)
    (_hp : wordPrefix (columnSum d L) 6=[9,14,2+9*p,5+9*r,4,9]),
    p=1 ∧ r=0 :=
  Actual196C2BOneHFourteenPredecessor.actual_nine_fourteen_lower_fourteen_bits

#check Actual196C2BOneHFourteenPredecessor.actual_nine_fourteen_lower_fourteen_bits
#print axioms Actual196C2BOneHFourteenPredecessor.actual_nine_fourteen_lower_fourteen_bits

example : ∀ (t L K : Nat) (d e : Nat → Nat)
    (_hL : 6≤L) (_hK : 6≤K)
    (_hd : Canonical (orbit 196 t) d L)
    (_he : Canonical (orbit 196 (t-1)) e K)
    (_hw : nextWidth (columnSum e K) K=L)
    (_hmap : ∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i)
    (_hp : wordPrefix (columnSum d L) 6=[10,4,7,7,9,14]),
    SameFixedLowerFourteenPredecessor t L d e K :=
  Actual196C2BOneHFourteenPredecessor.actual_fixed_lower_fourteen_same_predecessor

#check Actual196C2BOneHFourteenPredecessor.actual_fixed_lower_fourteen_same_predecessor
#print axioms Actual196C2BOneHFourteenPredecessor.actual_fixed_lower_fourteen_same_predecessor

example : ∀ (t L : Nat) (d : Nat → Nat) (_hL : 6≤L)
    (_hd : Canonical (orbit 196 t) d L)
    (_hp : wordPrefix (columnSum d L) 6=[10,4,7,7,9,14]),
    ∃ e K, SameFixedLowerFourteenPredecessor t L d e K :=
  Actual196C2BOneHFourteenPredecessor.actual_fixed_lower_fourteen_incoming

#check Actual196C2BOneHFourteenPredecessor.actual_fixed_lower_fourteen_incoming
#print axioms Actual196C2BOneHFourteenPredecessor.actual_fixed_lower_fourteen_incoming

#check @Actual196C2BOneHFourteenPredecessor.actual_nine_fourteen_lower_fourteen_bits
#check @Actual196C2BOneHFourteenPredecessor.actual_fixed_lower_fourteen_same_predecessor
#check @Actual196C2BOneHFourteenPredecessor.actual_fixed_lower_fourteen_incoming
