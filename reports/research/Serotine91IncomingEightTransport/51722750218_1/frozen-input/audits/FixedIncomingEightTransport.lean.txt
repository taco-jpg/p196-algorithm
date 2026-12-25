import P196.Direct196Nongrowth.FixedIncomingEightTransport

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

example
    (n t : Nat) (ps : List (List Nat)) (hne : ps ≠ [])
    (d : Nat → Nat → Nat) (W : Nat → Nat)
    (hc : ∀ i : Nat, i < ps.length →
      Canonical (orbit n (t+i)) (d i) (W i))
    (hw : ∀ i : Nat, i < ps.length → 8 ≤ W i)
    (hp : ∀ i : Nat, i < ps.length →
      [columnSum (d i) (W i) 0,columnSum (d i) (W i) 1,columnSum (d i) (W i) 2,columnSum (d i) (W i) 3,columnSum (d i) (W i) 4,columnSum (d i) (W i) 5] = ps[i]!) :
    [columnSum (d (ps.length-1)) (W (ps.length-1)) 0,columnSum (d (ps.length-1)) (W (ps.length-1)) 1,columnSum (d (ps.length-1)) (W (ps.length-1)) 2,columnSum (d (ps.length-1)) (W (ps.length-1)) 3,columnSum (d (ps.length-1)) (W (ps.length-1)) 4,columnSum (d (ps.length-1)) (W (ps.length-1)) 5,columnSum (d (ps.length-1)) (W (ps.length-1)) 6,columnSum (d (ps.length-1)) (W (ps.length-1)) 7] ∈ P196.Direct196Nongrowth.FixedIncomingEightTransport.liftedEight ps :=
  P196.Direct196Nongrowth.FixedIncomingEightTransport.numeric_terminal_membership8 n t ps hne d W hc hw hp

#print axioms P196.Direct196Nongrowth.FixedIncomingEightTransport.numeric_terminal_membership8
