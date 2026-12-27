import P196.Direct196Nongrowth.GroupThreeXPrefixPredecessor

open DecimalDigits FoldedDecimal DecimalZeroGap
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 6 ≤ L)
    (hg : carry q L = 0)
    (hp : [nextColumns q L 0,nextColumns q L 1,nextColumns q L 2,nextColumns q L 3,nextColumns q L 4,nextColumns q L 5] = [10,5,12,11,4,9]) :
    [q 0,q 1,q 2,q 3,q 4,q 5] = [5,2,16,5,2,4] ∧
    [carry q 0,carry q 1,carry q 2,carry q 3,carry q 4,carry q 5,carry q 6] = [0,0,0,1,0,0,0] ∧
    [backCarry q L 0,backCarry q L 1,backCarry q L 2,backCarry q L 3,backCarry q L 4,backCarry q L 5,backCarry q L 6] = [0,0,1,0,0,0,1] :=
  @P196.Direct196Nongrowth.GroupThreeXPrefixPredecessor.nongrowing_predecessor_prefix q L ha hL hg hp

example
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 6 ≤ L)
    (hg : carry q L = 1)
    (hp : [nextColumns q L 0,nextColumns q L 1,nextColumns q L 2,nextColumns q L 3,nextColumns q L 4,nextColumns q L 5] = [10,5,12,11,4,9]) :
    backCarry q L 2 ≤ 1 ∧
    [q 0,q 1,q 2,q 3,q 4,q 5] = [9,15,6+9*backCarry q L 2,14,9,9] ∧
    [carry q 0,carry q 1,carry q 2,carry q 3,carry q 4,carry q 5,carry q 6] = [0,0,1,backCarry q L 2,1,1,1] ∧
    [backCarry q L 0,backCarry q L 1,backCarry q L 2,backCarry q L 3,backCarry q L 4,backCarry q L 5,backCarry q L 6] = [1,1,backCarry q L 2,1,0,0,0] ∧
    backOutput q L 5 = 9 :=
  @P196.Direct196Nongrowth.GroupThreeXPrefixPredecessor.growing_predecessor_prefix q L ha hL hg hp

#print axioms P196.Direct196Nongrowth.GroupThreeXPrefixPredecessor.nongrowing_predecessor_prefix
#print axioms P196.Direct196Nongrowth.GroupThreeXPrefixPredecessor.growing_predecessor_prefix
