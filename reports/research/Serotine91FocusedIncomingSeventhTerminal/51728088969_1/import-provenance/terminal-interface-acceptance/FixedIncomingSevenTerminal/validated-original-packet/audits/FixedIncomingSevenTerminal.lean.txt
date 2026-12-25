import P196.Direct196Nongrowth.FixedIncomingSevenTerminal

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

example
    (ps : List (List Nat)) (states : List (List Nat)) (n t : Nat)
    (d : Nat → Nat → Nat) (W : Nat → Nat)
    (hc : ∀ i : Nat, i ≤ ps.length →
      Canonical (orbit n (t+i)) (d i) (W i))
    (hw : ∀ i : Nat, i ≤ ps.length → 7 ≤ W i)
    (hp : ∀ i : Nat, i < ps.length →
      [columnSum (d (i+1)) (W (i+1)) 0,columnSum (d (i+1)) (W (i+1)) 1,columnSum (d (i+1)) (W (i+1)) 2,columnSum (d (i+1)) (W (i+1)) 3,columnSum (d (i+1)) (W (i+1)) 4,columnSum (d (i+1)) (W (i+1)) 5] = ps[i]!)
    (hs : [columnSum (d 0) (W 0) 0,columnSum (d 0) (W 0) 1,columnSum (d 0) (W 0) 2,columnSum (d 0) (W 0) 3,columnSum (d 0) (W 0) 4,columnSum (d 0) (W 0) 5,columnSum (d 0) (W 0) 6] ∈ states) :
    [columnSum (d ps.length) (W ps.length) 0,columnSum (d ps.length) (W ps.length) 1,columnSum (d ps.length) (W ps.length) 2,columnSum (d ps.length) (W ps.length) 3,columnSum (d ps.length) (W ps.length) 4,columnSum (d ps.length) (W ps.length) 5,columnSum (d ps.length) (W ps.length) 6] ∈ P196.Direct196Nongrowth.FixedIncomingSevenLiftCuts.walk states ps :=
  P196.Direct196Nongrowth.FixedIncomingSevenTerminal.walk_contains_numeric ps states n t d W hc hw hp hs

example
    (n t : Nat) (ps : List (List Nat)) (hne : ps ≠ [])
    (d : Nat → Nat → Nat) (W : Nat → Nat)
    (hc : ∀ i : Nat, i < ps.length →
      Canonical (orbit n (t+i)) (d i) (W i))
    (hw : ∀ i : Nat, i < ps.length → 7 ≤ W i)
    (hp : ∀ i : Nat, i < ps.length →
      [columnSum (d i) (W i) 0,columnSum (d i) (W i) 1,columnSum (d i) (W i) 2,columnSum (d i) (W i) 3,columnSum (d i) (W i) 4,columnSum (d i) (W i) 5] = ps[i]!) :
    [columnSum (d (ps.length-1)) (W (ps.length-1)) 0,columnSum (d (ps.length-1)) (W (ps.length-1)) 1,columnSum (d (ps.length-1)) (W (ps.length-1)) 2,columnSum (d (ps.length-1)) (W (ps.length-1)) 3,columnSum (d (ps.length-1)) (W (ps.length-1)) 4,columnSum (d (ps.length-1)) (W (ps.length-1)) 5,columnSum (d (ps.length-1)) (W (ps.length-1)) 6] ∈ P196.Direct196Nongrowth.FixedIncomingSevenLiftCuts.lifted ps :=
  P196.Direct196Nongrowth.FixedIncomingSevenTerminal.numeric_terminal_membership n t ps hne d W hc hw hp

#print axioms P196.Direct196Nongrowth.FixedIncomingSevenTerminal.walk_contains_numeric
#print axioms P196.Direct196Nongrowth.FixedIncomingSevenTerminal.numeric_terminal_membership
