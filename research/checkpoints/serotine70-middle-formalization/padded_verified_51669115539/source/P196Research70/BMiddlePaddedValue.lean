import P196Research13.BMiddleActual
import P196Research70.CanonicalIntervalValue

/-!
Pending formalization of the fixed-width digit/value consequence of the
original researcher's MiddleHistory. The SAME actual predecessor is retained.
The middle may have leading zeroes; every reversal here keeps width c.
This file is excluded from the verified project until strict compilation,
same-object kernel replay, and an imported axiom audit have succeeded.
-/
namespace P196Research70.BMiddlePaddedValue

open Lychrel196 DecimalDigits FoldedDecimal
open P196Research13.BMiddleActual

set_option autoImplicit false
set_option Elab.async false

theorem padded_digit_join (t m c : Nat) (d : Nat → Nat)
    (ht : 0 < t)
    (hcan : Canonical (orbit 196 t) d (2 * (m + 4) + c))
    (h : MiddleHistory t m c d) :
    ∀ i, i < c → d (m + 4 + i) =
      output (fun j => columnSum h.source (2 * (m + 4) + c) (m + 4 + j)) i := by
  have hnext : Canonical (step (orbit 196 (t - 1))) d (2 * (m + 4) + c) := by
    change Canonical (orbit 196 (t - 1 + 1)) d (2 * (m + 4) + c)
    simpa only [show t - 1 + 1 = t by omega] using hcan
  exact P196Research70.CanonicalIntervalValue.canonical_interval_digit_join
    (orbit 196 (t - 1)) (2 * (m + 4) + c) (m + 4) c h.source d
    h.canonical_source hnext (by omega) h.full_carry h.left_boundary

theorem padded_value_join (t m c : Nat) (d : Nat → Nat)
    (ht : 0 < t)
    (hcan : Canonical (orbit 196 t) d (2 * (m + 4) + c))
    (h : MiddleHistory t m c d) :
    value (fun i => d (m + 4 + i)) c =
      value (fun i => h.source (m + 4 + i)) c +
        value (reflected (fun i => h.source (m + 4 + i)) c) c := by
  have hnext : Canonical (step (orbit 196 (t - 1))) d (2 * (m + 4) + c) := by
    change Canonical (orbit 196 (t - 1 + 1)) d (2 * (m + 4) + c)
    simpa only [show t - 1 + 1 = t by omega] using hcan
  have hvalue := P196Research70.CanonicalIntervalValue.canonical_interval_value_join
    (orbit 196 (t - 1)) (2 * (m + 4) + c) (m + 4) c h.source d
    h.canonical_source hnext (by omega) h.full_carry h.left_boundary h.right_boundary
  calc
    value (fun i => d (m + 4 + i)) c =
        value (fun i => columnSum h.source (2 * (m + 4) + c) (m + 4 + i)) c := hvalue
    _ = value (columnSum (fun i => h.source (m + 4 + i)) c) c :=
      value_congr _ _ c (fun i hi => h.same_middle_input i hi)
    _ = value (fun i => h.source (m + 4 + i)) c +
        value (reflected (fun i => h.source (m + 4 + i)) c) c :=
      value_add _ _ c

theorem actual_B_padded_middle_contract (t m c : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hc : 1 ≤ c)
    (hcan : Canonical (orbit 196 t) d (2 * (m + 4) + c))
    (hp : SevenColumnProjection.wordPrefix
      (columnSum d (2 * (m + 4) + c)) (m + 4) =
        Direct196Overflow.ZeroGapB.target m 11) :
    ∃ h : MiddleHistory t m c d,
      (∀ i, i < c → d (m + 4 + i) =
        output (fun j => columnSum h.source (2 * (m + 4) + c) (m + 4 + j)) i) ∧
      value (fun i => d (m + 4 + i)) c =
        value (fun i => h.source (m + 4 + i)) c +
          value (reflected (fun i => h.source (m + 4 + i)) c) c := by
  obtain ⟨h⟩ := actual_B_middle_contract t m c d ht hc hcan hp
  exact ⟨h, padded_digit_join t m c d ht hcan h,
    padded_value_join t m c d ht hcan h⟩

#print axioms padded_digit_join
#print axioms padded_value_join
#print axioms actual_B_padded_middle_contract

end P196Research70.BMiddlePaddedValue
