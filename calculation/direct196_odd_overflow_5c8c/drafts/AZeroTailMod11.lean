import P196.Direct196Overflow.AZeroTailResidue
import P196.Direct196Overflow.ZeroGapBValue
import P196.Agent2OverflowFibers.Agent2OverflowActual

/-!
The remaining minimum width of the mixed [5,14] A second-source tail is
incompatible with late actual196 divisibility11. Reflection completes one
and the same source word before its value is evaluated. Existing word
evaluation and modulus99 power lemmas are reused; no alternating-charge
theorem, inverse census or numerical orbit is reproved.
-/
namespace Direct196Overflow.AZeroTailMod11

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open ZeroGapBValue

set_option autoImplicit false
set_option Elab.async false

private theorem full_value_of_symmetric_prefix
    (q : Nat → Nat) (K k : Nat) (w p tail : List Nat)
    (ha : Admissible K q) (hhalf : K ≤ 2 * k)
    (hw : w.length = K) (hp : p.length = k)
    (hr : w.reverse = w) (happend : w = p ++ tail)
    (hprefix : wordPrefix q k = p) :
    value q K = wordValue w := by
  have hlo : ∀ i, i < k → q i = w.getD i 0 := by
    intro i hi
    have hq := ZeroGapBWhole.prefix_value q k p hprefix i hi
    have he : w.getD i 0 = p.getD i 0 := by
      rw [happend]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by rw [hp]; exact hi)]
    exact hq.trans he.symm
  unfold wordValue
  rw [hw]
  apply value_congr
  intro i hi
  by_cases hlow : i < k
  · exact hlo i hlow
  · have hj : K - 1 - i < k := by omega
    have hs := P196.Agent2.OverflowFibers.symmetric_getElemBang
      w hr i (by rw [hw]; exact hi)
    have hs' : w.getD (K - 1 - i) 0 = w.getD i 0 := by
      simpa only [List.getElem!_eq_getElem?_getD,
        List.getD_eq_getElem?_getD,hw] using hs
    exact (ha.2.2.2.1 i hi).trans ((hlo (K - 1 - i) hj).trans hs')

private def tail514Word (m : Nat) : List Nat :=
  [14,14] ++ List.replicate (m + 1) 0 ++ [5,14,5] ++
    List.replicate (m + 1) 0 ++ [14,14]

private theorem tail514_complete_value (q : Nat → Nat) (m : Nat)
    (ha : Admissible (2 * m + 9) q)
    (hp : wordPrefix q (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [5,14]) :
    value q (2 * m + 9) = wordValue (tail514Word m) := by
  apply full_value_of_symmetric_prefix q (2 * m + 9) (m + 5)
    (tail514Word m) (ZeroGapASecond.join [14,14,0] m 0 [5,14])
    ([5] ++ List.replicate (m + 1) 0 ++ [14,14]) ha (by omega)
  · simp only [tail514Word,List.length_append,List.length_cons,
      List.length_replicate,List.length_nil]
    omega
  · simp only [ZeroGapASecond.join,List.length_append,List.length_cons,
      List.length_replicate,List.length_nil]
    omega
  · simp [tail514Word,List.reverse_append,List.append_assoc]
  · simp [tail514Word,ZeroGapASecond.join,List.replicate_succ,List.append_assoc]
  · exact hp

private theorem ten_power_mod11_cases (k : Nat) :
    10 ^ k % 11 = 1 ∨ 10 ^ k % 11 = 10 := by
  have h := congrArg (fun n : Nat => n % 11) (AstraModular.ten_pow_mod99 k)
  rw [Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 99)] at h
  by_cases hk : k % 2 = 0
  · left
    simpa only [if_pos hk,Nat.reduceMod] using h
  · right
    simpa only [if_neg hk,Nat.reduceMod] using h

private theorem tail514_word_mod11 (m : Nat) :
    wordValue (tail514Word m) % 11 ≠ 0 := by
  have hcap : wordValue [14,14] = 154 := rfl
  change wordValue (14 :: 14 :: (List.replicate (m + 1) 0 ++
    (5 :: 14 :: 5 :: (List.replicate (m + 1) 0 ++ [14,14])))) % 11 ≠ 0
  rw [wordValue_cons,wordValue_cons,zero_prefix,wordValue_cons,
    wordValue_cons,wordValue_cons,zero_prefix,hcap]
  rcases ten_power_mod11_cases (m + 1) with h | h <;>
    simp only [Nat.add_mod,Nat.mul_mod,h,Nat.reduceMod,Nat.reduceMul,
      Nat.reduceAdd] <;> decide

/-- Both parity choices of the zero-block length leave a nonzero residue
modulo11 in this complete reflected boundary word. -/
theorem tail514_boundary_mod11 (q : Nat → Nat) (m : Nat)
    (ha : Admissible (2 * m + 9) q)
    (hp : wordPrefix q (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [5,14]) :
    value q (2 * m + 9) % 11 ≠ 0 := by
  rw [tail514_complete_value q m ha hp]
  exact tail514_word_mod11 m

/-- The SAME canonical late196 source cannot occupy the mixed-tail
minimum width. Its exact ordinary successor must be divisible11. -/
theorem actual_tail514_boundary_impossible (t m : Nat) (d : Nat → Nat)
    (ht : 5 ≤ t)
    (hcan : Canonical (orbit 196 t) d (2 * m + 9))
    (hp : wordPrefix (columnSum d (2 * m + 9)) (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [5,14]) : False := by
  have ha := NormalizationBridge.canonical_admissible _ _ _ hcan
  have hn := tail514_boundary_mod11 (columnSum d (2 * m + 9)) m ha hp
  have hs := step_eq_word_value (orbit 196 t) d
    (columnSum d (2 * m + 9)) (2 * m + 9) hcan (fun _ _ => rfl)
  change orbit 196 (t + 1) = value (columnSum d (2 * m + 9)) (2 * m + 9) at hs
  have hz := AstraModular.orbit_mod11_eq_zero_of_six_le 196 (t + 1)
    (by decide) (by omega)
  rw [hs] at hz
  exact hn hz

/-- All three non-even follower0 tails now require finalL at least2m+11,
with the original [14,14] row retained for its separate guarded bound. -/
theorem actual_zero_follower_widths (t L m : Nat) (d : Nat → Nat)
    (ht : 5 ≤ t)
    (hcan : Canonical (orbit 196 t) d (L - 1))
    (hbase : 2 * m + 9 ≤ L)
    (hp : wordPrefix (columnSum d (L - 1)) (m + 5) ∈
      ASecondZeroSurvivors.rowsZeroSurvivors m) :
    (wordPrefix (columnSum d (L - 1)) (m + 5) =
        ZeroGapASecond.join [14,14,0] m 0 [5,5] ∧ 2 * m + 11 ≤ L) ∨
    (wordPrefix (columnSum d (L - 1)) (m + 5) =
        ZeroGapASecond.join [14,14,0] m 0 [5,14] ∧ 2 * m + 11 ≤ L) ∨
    (wordPrefix (columnSum d (L - 1)) (m + 5) =
        ZeroGapASecond.join [14,14,0] m 0 [14,5] ∧ 2 * m + 11 ≤ L) ∨
    wordPrefix (columnSum d (L - 1)) (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [14,14] := by
  rcases AZeroTailResidue.actual_zero_follower_widths t L m d hcan hbase hp with
    h55 | h514 | h145 | h1414
  · exact Or.inl h55
  · obtain ⟨hrow,hl⟩ := h514
    have hne : L ≠ 2 * m + 10 := by
      intro hsmall
      have hK : L - 1 = 2 * m + 9 := by omega
      have hc : Canonical (orbit 196 t) d (2 * m + 9) := by
        simpa only [hK] using hcan
      have hrow' : wordPrefix (columnSum d (2 * m + 9)) (m + 5) =
          ZeroGapASecond.join [14,14,0] m 0 [5,14] := by
        simpa only [hK] using hrow
      exact actual_tail514_boundary_impossible t m d ht hc hrow'
    exact Or.inr (Or.inl ⟨hrow,by omega⟩)
  · exact Or.inr (Or.inr (Or.inl h145))
  · exact Or.inr (Or.inr (Or.inr h1414))

#print axioms tail514_boundary_mod11
#print axioms actual_tail514_boundary_impossible
#print axioms actual_zero_follower_widths

end Direct196Overflow.AZeroTailMod11
