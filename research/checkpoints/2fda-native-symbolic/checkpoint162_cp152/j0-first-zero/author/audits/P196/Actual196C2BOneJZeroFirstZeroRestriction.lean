import P196.Actual196C2BOneJZeroFirstZeroRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow SevenColumn
open Actual196C2BOneJZeroFirstZeroCertificate
open Actual196SourceNineE8HighFourthObstruction
open Actual196TenThreeFourZeroFifthRestriction
open Actual196C2BOneJZeroFirstZeroRestriction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (_hL : 6≤L) (_hd : Canonical (orbit 196 t) d L)
    (_hp : wordPrefix (columnSum d L) 6=p)
    (_hmem : p ∈ firstZeroForbiddenRoots),
    False :=
  Actual196C2BOneJZeroFirstZeroRestriction.actual_first_zero_forbidden_impossible

example : ∀ (t L u v b c n k : Nat) (d : Nat → Nat)
    (_hL : 6≤L) (_hu : u<2) (_hv : v<2) (_hb : b<2)
    (_hc : c<2) (_hn : n<2) (_hk : k<2)
    (_hcb : c≤b) (_hcn : c≤n)
    (_hd : Canonical (orbit 196 t) d L)
    (_hp : wordPrefix (columnSum d L) 6=
      [10,3,4+9*b,9*c,5+u+9*n,2+2*u+v+9*k]),
    FirstZeroRemainingBits u v b c n k :=
  Actual196C2BOneJZeroFirstZeroRestriction.actual_first_zero_terminal_bits

#check Actual196C2BOneJZeroFirstZeroRestriction.actual_first_zero_forbidden_impossible
#print axioms Actual196C2BOneJZeroFirstZeroRestriction.actual_first_zero_forbidden_impossible
#check Actual196C2BOneJZeroFirstZeroRestriction.actual_first_zero_terminal_bits
#print axioms Actual196C2BOneJZeroFirstZeroRestriction.actual_first_zero_terminal_bits
