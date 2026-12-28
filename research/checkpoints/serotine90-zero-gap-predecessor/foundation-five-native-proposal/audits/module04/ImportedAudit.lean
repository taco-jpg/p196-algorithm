import P196.Direct196Nongrowth.SevenMidpointLocalWitness
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open P196.Direct196Nongrowth.SevenMidpointLocalWitness
set_option autoImplicit false
set_option Elab.async false

example :
    (∀ k : Fin 9, Canonical (trace k) (digits k) (width k)) ∧
    (∀ k : Fin 9, ∀ i : Fin (width k),
      columnSum (digits k) (width k) i=columns k i) ∧
    (∀ k : Fin 9, carry (columns k) (width k)=terminal k) ∧
    (∀ i : Fin (width 7), columns 7 i≤9) ∧
    (∀ k : Fin 7, ∃ i : Fin (width k), 10≤columns k i) ∧
    columns 0 14=17 ∧ columns 0 15=17 ∧
    columns 1 14=7 ∧ width 1=31 ∧
    columns 4 0=11 ∧ columns 4 1=0 ∧ columns 4 2=10 ∧
    columns 5 14=16 ∧ columns 5 15=11 ∧ columns 5 16=11 ∧
    columns 6 14=13 ∧ columns 6 15=4 ∧ columns 6 16=4 :=
  seven_midpoint_local_rows

example :
    (∀ k : Fin 8, step (trace k)=trace (k.val+1)) ∧
    (∀ k : Fin 9, orbit (trace 0) k=trace k) ∧
    (∀ k : Fin 8, ¬ Palindrome (trace k)) ∧
    Palindrome (trace 8) ∧ trace 0≠196 :=
  seven_midpoint_local_orbit

#print axioms seven_midpoint_local_rows
#print axioms seven_midpoint_local_orbit
