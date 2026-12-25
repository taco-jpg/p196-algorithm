import P196.Direct196Overflow.AZeroThirdHold

namespace Direct196Overflow.AZeroThirdHold
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Agent107.FoldedTransducer
open N152CarrySeparation.NeutralRunInverse
open X07AdaptiveZeros.RegularInverseLanguage
set_option autoImplicit false
set_option Elab.async false

-- Frozen complete expected type for Direct196Overflow.AZeroThirdHold.third_hold_transitions_impossible
example : ∀ (a b c d e : Nat → Nat) (pb pc pd pe : Nat → State) (p : Nat)
    (_hbg : ∀ i, i < 5 → (pb i).overflow = 0)
    (_hcg : ∀ i, i < 5 → (pc i).overflow = 0)
    (_hdg : ∀ i, i < 5 → (pd i).overflow = 0)
    (_heg : ∀ i, i < 5 → (pe i).overflow = 1)
    (_hbt : ∀ i, i < 5 → Transition (pb i) (b i) (pb (i+1)))
    (_hct : ∀ i, i < 5 → Transition (pc i) (c i) (pc (i+1)))
    (_hdt : ∀ i, i < 5 → Transition (pd i) (d i) (pd (i+1)))
    (_het : ∀ i, i < 5 → Transition (pe i) (e i) (pe (i+1)))
    (_hbe : ∀ i, i < 5 → emit (pb i) (b i) (pb (i+1)).high = a i)
    (_hce : ∀ i, i < 5 → emit (pc i) (c i) (pc (i+1)).high = b i)
    (_hde : ∀ i, i < 5 → emit (pd i) (d i) (pd (i+1)).high = c i)
    (_hee : ∀ i, i < 5 → emit (pe i) (e i) (pe (i+1)).high = d i)
    (_hb0l : (pb 0).low = 1) (_hb0h : (pb 0).high = 1)
    (_hc0l : (pc 0).low = 0) (_hc0h : (pc 0).high = 0)
    (_hd0l : (pd 0).low = 0) (_hd0h : (pd 0).high = 0)
    (_hp : p = 2 ∨ p = 11) (_he0h : (pe 0).high ≤ 1)
    (_he0l : (pe 0).low = p / 10)
    (_he0d : (pe 0).delay.toNat = (p + (pe 0).high) % 10)
    (_ha0 : a 0 = 9)
    (_hshape : (a 1 = 14 ∧ a 2 = 14) ∨
      (a 1 = 9 ∧
        ((a 2 = 14 ∧ a 3 = 14 ∧ (a 4 = 9 ∨ a 4 = 4)) ∨
         (a 2 = 9 ∧ (a 3 = 9 ∨ a 3 = 14))))),
    False := @Direct196Overflow.AZeroThirdHold.third_hold_transitions_impossible
#check Direct196Overflow.AZeroThirdHold.third_hold_transitions_impossible
#print axioms Direct196Overflow.AZeroThirdHold.third_hold_transitions_impossible

-- Frozen complete expected type for Direct196Overflow.AZeroThirdHold.actual_long_initial_route_prefix
example : ∀ (t L n finish : Nat) (d : Nat → Nat)
    (_ht : 105 ≤ t) (_hL : 19 ≤ L)
    (_hcan : Canonical (orbit 196 t) d L)
    (_h0 : columnSum d L 0 = 8) (_h1 : columnSum d L 1 = 4)
    (_hr : Route 1 (interval (columnSum d L) 2 (n + 7)) finish),
    wordPrefix (columnSum d L) 6 = [8,4,9,9,14,14] := @Direct196Overflow.AZeroThirdHold.actual_long_initial_route_prefix
#check Direct196Overflow.AZeroThirdHold.actual_long_initial_route_prefix
#print axioms Direct196Overflow.AZeroThirdHold.actual_long_initial_route_prefix

-- Frozen complete expected type for Direct196Overflow.AZeroThirdHold.previous_sixteen_nines_route_prefix
example : ∀ (t L n : Nat) (d : Nat → Nat)
    (_ht : 106 ≤ t) (_hL : 19 ≤ L) (_hfit : n + 9 ≤ L)
    (_hcan : Canonical (orbit 196 t) d L)
    (_h0 : columnSum d L 0 = 16)
    (_hnine : ∀ j, j < n + 8 → columnSum d L (j + 1) = 9),
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e L ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      wordPrefix (columnSum e L) 6 = [8,4,9,9,14,14] ∧
      Route 1 (interval (columnSum e L) 2 (n + 7))
        (state (DecimalDigits.carry (columnSum e L) (2 + (n + 7)))
          (DecimalDigits.carry (columnSum e L) (L - (2 + (n + 7))))) ∧
      ∀ i, i < L →
        nextColumns (columnSum e L) L i = columnSum d L i := @Direct196Overflow.AZeroThirdHold.previous_sixteen_nines_route_prefix
#check Direct196Overflow.AZeroThirdHold.previous_sixteen_nines_route_prefix
#print axioms Direct196Overflow.AZeroThirdHold.previous_sixteen_nines_route_prefix

end Direct196Overflow.AZeroThirdHold
