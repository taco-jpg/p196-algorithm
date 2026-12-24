import P196.Direct196Overflow.ZeroGap196Strong
import P196.Direct196Overflow.ZeroGapBValue

/-!
# Exact ordinary values in the complete A exception

The fitting A prefix has length m+5, while this exception has width m+6.
The missing final coefficient is supplied by actual admissible reflection
before the word is evaluated. The value algebra reuses the unchanged
ZeroGapBValue helpers; the ordinary-time join reuses the actual predecessor
in ZeroGap196Strong.previous_A_prefix.
-/
namespace Direct196Overflow.ZeroGapAValue

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Overflow.ZeroGapBValue

set_option Elab.async false

theorem prefix_wordValue (q : Nat → Nat) (k : Nat) (w : List Nat)
    (hp : wordPrefix q k = w) (hlen : w.length = k) :
    value q k = wordValue w := by
  unfold wordValue
  rw [hlen]
  exact value_congr q (fun i => w.getD i 0) k
    (fun i hi => ZeroGapBWhole.prefix_value q k w hp i hi)

private theorem source_prefix_value (m : Nat) :
    wordValue (ZeroGapA.source m 10) = 605 + 105 * 10 ^ (m + 3) := by
  change wordValue (5 :: 10 :: 5 :: (List.replicate m 0 ++ [5,10])) =
    605 + 105 * 10 ^ (m + 3)
  rw [wordValue_cons, wordValue_cons, wordValue_cons, zero_prefix]
  rw [Nat.pow_add]
  change 5 + 10 * (10 + 10 * (5 + 10 * (10 ^ m * 105))) =
    605 + 105 * (10 ^ m * 1000)
  omega

private theorem target_prefix_value (m : Nat) :
    wordValue (ZeroGapA.target m 0) = 1111 + 11 * 10 ^ (m + 3) := by
  change wordValue (11 :: 0 :: 11 :: (List.replicate m 0 ++ [11,0])) =
    1111 + 11 * 10 ^ (m + 3)
  rw [wordValue_cons, wordValue_cons, wordValue_cons, zero_prefix]
  rw [Nat.pow_add]
  change 11 + 10 * (0 + 10 * (11 + 10 * (10 ^ m * 11))) =
    1111 + 11 * (10 ^ m * 1000)
  omega

private theorem reflected_last (q : Nat → Nat) (m v : Nat)
    (ha : Admissible (m + 6) q) (hzero : q 0 = v) :
    q (m + 5) = v := by
  have hs := ha.2.2.2.1 0 (by omega)
  have hi : m + 6 - 1 - 0 = m + 5 := by omega
  rw [hi] at hs
  exact hs.symm.trans hzero

/-- Evaluate the full preceding A word, recovering its last five from
actual reflection rather than assuming that the shorter prefix is complete. -/
theorem source_full_value (q : Nat → Nat) (m : Nat)
    (ha : Admissible (m + 6) q)
    (hp : wordPrefix q (m + 5) = ZeroGapA.source m 10) :
    value q (m + 6) = 605 * (10 ^ (m + 3) + 1) := by
  have hlen : (ZeroGapA.source m 10).length = m + 5 := by
    simp only [ZeroGapA.source, List.length_cons, List.length_append,
      List.length_replicate, List.length_nil] <;> omega
  have hv := (prefix_wordValue q (m + 5) (ZeroGapA.source m 10) hp hlen).trans
    (source_prefix_value m)
  have hzero : q 0 = 5 := by
    simpa [ZeroGapA.source] using
      ZeroGapBWhole.prefix_value q (m + 5) (ZeroGapA.source m 10) hp 0 (by omega)
  have hlast := reflected_last q m 5 ha hzero
  have hpower : 10 ^ (m + 5) = 10 ^ (m + 3) * 100 := by
    change 10 ^ ((m + 3) + 2) = 10 ^ (m + 3) * 10 ^ 2
    exact Nat.pow_add _ _ _
  change value q (m + 5) + q (m + 5) * 10 ^ (m + 5) =
    605 * (10 ^ (m + 3) + 1)
  rw [hv, hlast, hpower]
  omega

/-- Evaluate the full current A word, recovering its last eleven from
actual reflection at the stated full width. -/
theorem target_full_value (q : Nat → Nat) (m : Nat)
    (ha : Admissible (m + 6) q)
    (hp : wordPrefix q (m + 5) = ZeroGapA.target m 0) :
    value q (m + 6) = 1111 * (10 ^ (m + 3) + 1) := by
  have hlen : (ZeroGapA.target m 0).length = m + 5 := by
    simp only [ZeroGapA.target, List.length_cons, List.length_append,
      List.length_replicate, List.length_nil] <;> omega
  have hv := (prefix_wordValue q (m + 5) (ZeroGapA.target m 0) hp hlen).trans
    (target_prefix_value m)
  have hzero : q 0 = 11 := by
    simpa [ZeroGapA.target] using
      ZeroGapBWhole.prefix_value q (m + 5) (ZeroGapA.target m 0) hp 0 (by omega)
  have hlast := reflected_last q m 11 ha hzero
  have hpower : 10 ^ (m + 5) = 10 ^ (m + 3) * 100 := by
    change 10 ^ ((m + 3) + 2) = 10 ^ (m + 3) * 10 ^ 2
    exact Nat.pow_add _ _ _
  change value q (m + 5) + q (m + 5) * 10 ^ (m + 5) =
    1111 * (10 ^ (m + 3) + 1)
  rw [hv, hlast, hpower]
  omega

/-- The complete A exception at positive actual196 time is an explicit
ordinary family. Both values retain the same actual predecessor/current
chain, with no assumed centre or missing terminal coefficient. -/
theorem actual196_full_values (t m : Nat) (d : Nat → Nat)
    (ht : 0 < t)
    (hcan : Canonical (orbit 196 t) d (m + 6))
    (hp : wordPrefix (columnSum d (m + 6)) (m + 5) = ZeroGapA.target m 0) :
    orbit 196 t = 605 * (10 ^ (m + 3) + 1) ∧
    orbit 196 (t + 1) = 1111 * (10 ^ (m + 3) + 1) := by
  obtain ⟨e,hprev,_,hcases,_⟩ :=
    ZeroGap196Strong.previous_A_prefix t (m + 6) m 0 d ht hcan
      (Or.inl rfl) (by omega) hp
  have hsource : wordPrefix (columnSum e (m + 6)) (m + 5) =
      ZeroGapA.source m 10 := by
    rcases hcases with h | h
    · exact h.2
    · have hb := h.1
      omega
  have hpreviousStep := step_eq_word_value (orbit 196 (t - 1)) e
    (columnSum e (m + 6)) (m + 6) hprev (fun _ _ => rfl)
  change orbit 196 ((t - 1) + 1) =
    value (columnSum e (m + 6)) (m + 6) at hpreviousStep
  have htime : (t - 1) + 1 = t := by omega
  rw [htime] at hpreviousStep
  have hnext := step_eq_word_value (orbit 196 t) d
    (columnSum d (m + 6)) (m + 6) hcan (fun _ _ => rfl)
  change orbit 196 (t + 1) =
    value (columnSum d (m + 6)) (m + 6) at hnext
  exact ⟨hpreviousStep.trans (source_full_value (columnSum e (m + 6)) m
      (NormalizationBridge.canonical_admissible _ _ _ hprev) hsource),
    hnext.trans (target_full_value (columnSum d (m + 6)) m
      (NormalizationBridge.canonical_admissible _ _ _ hcan) hp)⟩

#print axioms prefix_wordValue
#print axioms source_full_value
#print axioms target_full_value
#print axioms actual196_full_values

end Direct196Overflow.ZeroGapAValue
