import P196.Agent104P620Witness.ActualPrefix
import P196.Agent2SaturatedProfile.PrefixModel

/-!
Retained failed-method certificates for the X07 phase-16 outer prefixes.

Every step uses the existing `SevenColumnProjection.forwardPrefix`; the
three-column specialization is also identified with the existing saturation
`PrefixModel.advance`. The Boolean controls restrict incoming carries to 0/1.
The three explicit paths show why a prefix-only invariant closed under both
abstract incoming carries cannot separate these initial and target prefixes.
They make no assertion that the controls have a simultaneous ordinary-integer
lift, or that any actual X07 orbit returns to its source family.
-/

namespace X07AdaptiveZeros.PrefixCounterpaths

open SevenColumnProjection

set_option maxRecDepth 10000

/-- The existing general prefix transition agrees with PrefixModel at width 3. -/
theorem prefixModel_agrees (a b c e : Nat) :
    forwardPrefix [a, b, c] e =
      let next := (P196.Agent4.Saturation.advance ⟨a, b, c⟩ e).1
      [next.a, next.b, next.c] := by
  by_cases h : (a + (b + (c + e) / 10) / 10) / 10 = 0
  · simp [forwardPrefix, lowDigits, highDigits,
      P196.Agent4.Saturation.advance, h]
  · simp [forwardPrefix, lowDigits, highDigits,
      P196.Agent4.Saturation.advance, h]

/-- Iterate the existing transition with explicit binary inner carries. -/
def runPrefix : List Nat → List Bool → List Nat
  | prefix, [] => prefix
  | prefix, bit :: bits =>
      runPrefix (forwardPrefix prefix bit.toNat) bits

def controls3 : List Bool :=
  [false, false, true, false, false, true, false, false, true, true,
   false, true, true, true, false, true, false, true, true, false]

def controls4 : List Bool :=
  [false, false, false, false, false, true, true, false, false, false,
   true, true, false, false, false, true, false, false, true, false,
   true, false, true, false]

def controls5 : List Bool :=
  [false, false, false, false, false, true, false, false, false, true,
   true, false, false, true, false, false, false, false, false, false,
   true, false, true, false, true, false, true, false, true, true,
   true, true, false]

theorem prefix3_counterpath :
    runPrefix [8, 10, 10] controls3 = [1, 0, 9] := by
  decide

theorem prefix4_counterpath :
    runPrefix [8, 10, 10, 14] controls4 = [1, 0, 9, 9] := by
  decide

theorem prefix5_counterpath :
    runPrefix [8, 10, 10, 14, 12] controls5 = [1, 0, 9, 9, 9] := by
  decide

/-- Closure under every admitted binary input preserves every recorded path. -/
theorem runPrefix_invariant (I : List Nat → Prop)
    (hstep : ∀ prefix e, e ≤ 1 → I prefix → I (forwardPrefix prefix e))
    (prefix : List Nat) (bits : List Bool) (hinit : I prefix) :
    I (runPrefix prefix bits) := by
  induction bits generalizing prefix with
  | nil => exact hinit
  | cons bit bits ih =>
      apply ih
      apply hstep prefix bit.toNat
      · cases bit <;> decide
      · exact hinit

theorem prefix3_invariant_obstruction (I : List Nat → Prop)
    (hstep : ∀ prefix e, e ≤ 1 → I prefix → I (forwardPrefix prefix e))
    (hinit : I [8, 10, 10]) : I [1, 0, 9] := by
  rw [← prefix3_counterpath]
  exact runPrefix_invariant I hstep _ _ hinit

theorem prefix4_invariant_obstruction (I : List Nat → Prop)
    (hstep : ∀ prefix e, e ≤ 1 → I prefix → I (forwardPrefix prefix e))
    (hinit : I [8, 10, 10, 14]) : I [1, 0, 9, 9] := by
  rw [← prefix4_counterpath]
  exact runPrefix_invariant I hstep _ _ hinit

theorem prefix5_invariant_obstruction (I : List Nat → Prop)
    (hstep : ∀ prefix e, e ≤ 1 → I prefix → I (forwardPrefix prefix e))
    (hinit : I [8, 10, 10, 14, 12]) : I [1, 0, 9, 9, 9] := by
  rw [← prefix5_counterpath]
  exact runPrefix_invariant I hstep _ _ hinit

#print axioms prefixModel_agrees
#print axioms prefix3_counterpath
#print axioms prefix4_counterpath
#print axioms prefix5_counterpath
#print axioms runPrefix_invariant
#print axioms prefix3_invariant_obstruction
#print axioms prefix4_invariant_obstruction
#print axioms prefix5_invariant_obstruction

end X07AdaptiveZeros.PrefixCounterpaths
