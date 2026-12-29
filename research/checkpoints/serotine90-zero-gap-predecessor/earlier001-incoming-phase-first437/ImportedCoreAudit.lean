import P196.Direct196Nongrowth.Earlier001IncomingPhases

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (q : Nat → Nat) (N k : Nat)
    (hq : Admissible N q) (hN : 3 ≤ N)
    (hGrow : carry q N = 1) (hk : k = 1 ∨ k = 2)
    (h0 : nextColumns q N 0 = k)
    (h1 : nextColumns q N 1 = k+2) :
    nextColumns q N 2 ≤ 12 := by
  exact P196.Direct196Nongrowth.Earlier001IncomingPhases.physical_small_head_plus_two_third_le_twelve q N k hq hN hGrow hk h0 h1

example
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) :
    ¬ Prefix (nextColumns q N) (nextWidth q N) 1 3 13 := by
  exact P196.Direct196Nongrowth.Earlier001IncomingPhases.no_output_prefix_one_three_thirteen q N hq

example
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q)
    (hZero : carry q N = 0)
    (hp : Prefix (nextColumns q N) (nextWidth q N) 2 7 7) :
    Prefix q N 1 3 13 := by
  exact P196.Direct196Nongrowth.Earlier001IncomingPhases.nongrowing_two_seven_seven_inverse q N hq hZero hp

example
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (u : Nat → Nat) (L : Nat) (hu : Canonical (orbit n t) u L) :
    ¬ Prefix (columnSum u L) L 1 3 13 := by
  exact P196.Direct196Nongrowth.Earlier001IncomingPhases.numeric_after_one_no_one_three_thirteen n t hn ht u L hu

example
    (n t : Nat) (hn : 0 < n) (ht : 2 ≤ t)
    (a u : Nat → Nat) (N L : Nat)
    (ha : Canonical (orbit n (t-1)) a N)
    (hu : Canonical (orbit n t) u L)
    (hWord : Prefix (columnSum u L) L 2 7 7) :
    carry (columnSum a N) N = 1 ∧ L = N+1 ∧
    nextWidth (columnSum a N) N = L ∧
    ∀ i, i < L →
      nextColumns (columnSum a N) N i = columnSum u L i := by
  exact P196.Direct196Nongrowth.Earlier001IncomingPhases.canonical_two_seven_seven_incoming_growth n t hn ht a u N L ha hu hWord

example
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (a u : Nat → Nat) (N L : Nat)
    (ha : Canonical (orbit n (t-1)) a N)
    (hu : Canonical (orbit n t) u L)
    (z : Nat) (hz : z = 14 ∨ z = 17)
    (hWord : Prefix (columnSum u L) L 2 4 z) :
    carry (columnSum a N) N = 0 ∧ L = N ∧
    nextWidth (columnSum a N) N = L ∧
    ∀ i, i < L →
      nextColumns (columnSum a N) N i = columnSum u L i := by
  exact P196.Direct196Nongrowth.Earlier001IncomingPhases.canonical_two_four_high_incoming_nongrowth n t hn ht a u N L ha hu z hz hWord

#print axioms P196.Direct196Nongrowth.Earlier001IncomingPhases.physical_small_head_plus_two_third_le_twelve
#print axioms P196.Direct196Nongrowth.Earlier001IncomingPhases.no_output_prefix_one_three_thirteen
#print axioms P196.Direct196Nongrowth.Earlier001IncomingPhases.nongrowing_two_seven_seven_inverse
#print axioms P196.Direct196Nongrowth.Earlier001IncomingPhases.numeric_after_one_no_one_three_thirteen
#print axioms P196.Direct196Nongrowth.Earlier001IncomingPhases.canonical_two_seven_seven_incoming_growth
#print axioms P196.Direct196Nongrowth.Earlier001IncomingPhases.canonical_two_four_high_incoming_nongrowth
