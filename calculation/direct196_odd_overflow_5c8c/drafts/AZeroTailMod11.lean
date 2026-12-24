import P196.Direct196Overflow.AZeroTailResidue
import P196.Direct196Overflow.ZeroGapBValue
import P196.Agent2OverflowFibers.Agent2OverflowActual

/-!
The mixed [5,14] A second-source minimum width is incompatible with late
actual196 divisibility11. At the follower-eleven boundary, that same residue
forces centre8 and the actual outgoing coefficient is14, contradicting the
retained outgoing15. Reflection completes one and the same source word.
Existing word evaluation and modulus99 power lemmas are reused; no
alternating-charge theorem, inverse census or numerical orbit is reproved.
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

private def tail59Word (m c : Nat) : List Nat :=
  [14,14] ++ List.replicate (m + 1) 0 ++ [5,9,c,9,5] ++
    List.replicate (m + 1) 0 ++ [14,14]

private theorem tail59_complete_value (q : Nat → Nat) (m c : Nat)
    (ha : Admissible (2 * m + 11) q)
    (hp : wordPrefix q (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [5,9])
    (hc : q (m + 5) = c) :
    value q (2 * m + 11) = wordValue (tail59Word m c) := by
  have hp' : wordPrefix q (m + 6) =
      ZeroGapASecond.join [14,14,0] m 0 [5,9] ++ [c] := by
    rw [show m + 6 = (m + 5) + 1 by omega,wordPrefix_eq_range_map,
      List.range_succ,List.map_append]
    change (List.range (m + 5)).map q ++ [q (m + 5)] =
      ZeroGapASecond.join [14,14,0] m 0 [5,9] ++ [c]
    rw [← wordPrefix_eq_range_map,hp,hc]
  apply full_value_of_symmetric_prefix q (2 * m + 11) (m + 6)
    (tail59Word m c) (ZeroGapASecond.join [14,14,0] m 0 [5,9] ++ [c])
    ([9,5] ++ List.replicate (m + 1) 0 ++ [14,14]) ha (by omega)
  · simp only [tail59Word,List.length_append,List.length_cons,
      List.length_replicate,List.length_nil]
    omega
  · simp only [ZeroGapASecond.join,List.length_append,List.length_cons,
      List.length_replicate,List.length_nil]
    omega
  · simp [tail59Word,List.reverse_append,List.append_assoc]
  · simp [tail59Word,ZeroGapASecond.join,List.replicate_succ,List.append_assoc]
  · exact hp'

private theorem tail59_word_center (m c : Nat) (hc : c ≤ 18)
    (hz : wordValue (tail59Word m c) % 11 = 0) : c = 8 := by
  have hcap : wordValue [14,14] = 154 := rfl
  change wordValue (14 :: 14 :: (List.replicate (m + 1) 0 ++
    (5 :: 9 :: c :: 9 :: 5 :: (List.replicate (m + 1) 0 ++ [14,14])))) % 11 = 0 at hz
  rw [wordValue_cons,wordValue_cons,zero_prefix,wordValue_cons,wordValue_cons,
    wordValue_cons,wordValue_cons,wordValue_cons,zero_prefix,hcap] at hz
  rcases ten_power_mod11_cases (m + 1) with h | h <;>
    simp only [Nat.add_mod,Nat.mul_mod,h,Nat.reduceMod,Nat.reduceMul,
      Nat.reduceAdd,Nat.mul_zero,Nat.zero_mul,Nat.mul_one,Nat.one_mul,
      Nat.add_zero,Nat.zero_add,Nat.mod_mod] at hz <;> omega

/-- The complete reflected follower-eleven boundary has only centre8
compatible with modulus11 and the original coefficient bound. -/
theorem tail59_boundary_center (q : Nat → Nat) (m : Nat)
    (ha : Admissible (2 * m + 11) q)
    (hp : wordPrefix q (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [5,9])
    (hz : value q (2 * m + 11) % 11 = 0) : q (m + 5) = 8 := by
  have hv := tail59_complete_value q m (q (m + 5)) ha hp rfl
  rw [hv] at hz
  exact tail59_word_center m (q (m + 5))
    (ha.2.2.1 (m + 5) (by omega)) hz

/-- All carry ports are computed from the SAME complete source. Centre8
makes the outgoing follower14, so it cannot realize the required15. -/
theorem tail59_center_eight_output (q : Nat → Nat) (m : Nat)
    (ha : Admissible (2 * m + 11) q)
    (hp : wordPrefix q (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [5,9])
    (hc : q (m + 5) = 8) :
    nextColumns q (2 * m + 11) (m + 4) = 14 := by
  have h0 : q 0 = 14 := by
    simpa [ZeroGapASecond.join] using
      ZeroGapBWhole.prefix_value q (m + 5)
        (ZeroGapASecond.join [14,14,0] m 0 [5,9]) hp 0 (by omega)
  have hz : q (m + 2) = 0 := by
    have hv := ZeroGapBWhole.prefix_value q (m + 5)
      (ZeroGapASecond.join [14,14,0] m 0 [5,9]) hp (m + 2) (by omega)
    have hshape : ZeroGapASecond.join [14,14,0] m 0 [5,9] =
        [14,14] ++ List.replicate (m + 1) 0 ++ [5,9] := by
      simp [ZeroGapASecond.join,List.replicate_succ,List.append_assoc]
    rw [hshape] at hv
    have he : ([14,14] ++ List.replicate (m + 1) 0 ++ [5,9]).getD (m + 2) 0 = 0 := by
      change (List.replicate (m + 1) 0 ++ [5,9]).getD m 0 = 0
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp),
        List.getElem?_replicate_of_lt (by omega)]
    exact hv.trans he
  have h5 : q (m + 3) = 5 := by
    have hv := ZeroGapBWhole.prefix_value q (m + 5)
      (ZeroGapASecond.join [14,14,0] m 0 [5,9]) hp (m + 3) (by omega)
    have he : (ZeroGapASecond.join [14,14,0] m 0 [5,9]).getD (m + 3) 0 = 5 := by
      change (List.replicate m 0 ++ [5,9]).getD m 0 = 5
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp)]
      simp
    exact hv.trans he
  have h9 : q (m + 4) = 9 := by
    have hv := ZeroGapBWhole.prefix_value q (m + 5)
      (ZeroGapASecond.join [14,14,0] m 0 [5,9]) hp (m + 4) (by omega)
    have he : (ZeroGapASecond.join [14,14,0] m 0 [5,9]).getD (m + 4) 0 = 9 := by
      change (List.replicate m 0 ++ [5,9]).getD (m + 1) 0 = 9
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp)]
      rw [List.length_replicate,show m + 1 - m = 1 by omega] <;> simp
    exact hv.trans he
  have hb := carry_bounded q (2 * m + 11) ha.2.2.1 (m + 2) (by omega)
  have hc3 : DecimalDigits.carry q (m + 3) = 0 := by
    change (q (m + 2) + DecimalDigits.carry q (m + 2)) / 10 = 0
    rw [hz]
    omega
  have hc4 : DecimalDigits.carry q (m + 4) = 0 := by
    change (q (m + 3) + DecimalDigits.carry q (m + 3)) / 10 = 0
    rw [h5,hc3]
  have hc5 : DecimalDigits.carry q (m + 5) = 0 := by
    change (q (m + 4) + DecimalDigits.carry q (m + 4)) / 10 = 0
    rw [h9,hc4]
  have hc6 : DecimalDigits.carry q (m + 6) = 0 := by
    change (q (m + 5) + DecimalDigits.carry q (m + 5)) / 10 = 0
    rw [hc,hc5]
  have h9' : q (m + 6) = 9 := by
    have hs := ha.2.2.2.1 (m + 4) (by omega)
    rw [show 2 * m + 11 - 1 - (m + 4) = m + 6 by omega] at hs
    exact hs.symm.trans h9
  have hc7 : DecimalDigits.carry q (m + 7) = 0 := by
    change (q (m + 6) + DecimalDigits.carry q (m + 6)) / 10 = 0
    rw [h9',hc6]
  have h5' : q (m + 7) = 5 := by
    have hs := ha.2.2.2.1 (m + 3) (by omega)
    rw [show 2 * m + 11 - 1 - (m + 3) = m + 7 by omega] at hs
    exact hs.symm.trans h5
  have hg := OverflowNormalizationNine.outer_large_overflow q (2 * m + 11) ha (by omega)
  have hd : extended q (2 * m + 11) (m + 7) = 5 := by
    simp only [extended,if_pos (show m + 7 < 2 * m + 11 by omega),output,h5',hc7]
  have he := folded_emission_overflow q (2 * m + 11) (m + 4) (by omega) hg
  rw [h9,hc4,show 2 * m + 11 - (m + 4) = m + 7 by omega,hd] at he
  exact he

/-- This exclusion explicitly retains the actual outgoing coefficient15.
The source prefix alone is not substituted for that history premise. -/
theorem actual_tail59_next_boundary_impossible (t m : Nat) (d : Nat → Nat)
    (ht : 5 ≤ t)
    (hcan : Canonical (orbit 196 t) d (2 * m + 11))
    (hp : wordPrefix (columnSum d (2 * m + 11)) (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [5,9])
    (hnext : nextColumns (columnSum d (2 * m + 11)) (2 * m + 11) (m + 4) = 15) :
    False := by
  have ha := NormalizationBridge.canonical_admissible _ _ _ hcan
  have hs := step_eq_word_value (orbit 196 t) d
    (columnSum d (2 * m + 11)) (2 * m + 11) hcan (fun _ _ => rfl)
  change orbit 196 (t + 1) = value (columnSum d (2 * m + 11)) (2 * m + 11) at hs
  have hz := AstraModular.orbit_mod11_eq_zero_of_six_le 196 (t + 1)
    (by decide) (by omega)
  rw [hs] at hz
  have hc := tail59_boundary_center (columnSum d (2 * m + 11)) m ha hp hz
  have he := tail59_center_eight_output (columnSum d (2 * m + 11)) m ha hp hc
  exact (by decide : (14 : Nat) ≠ 15) (he.symm.trans hnext)

/-- With the retained outgoing15, the sole follower-eleven row requires
finalL at least2m+13. The same canonical second source is used throughout. -/
theorem actual_eleven_follower_width (t L m : Nat) (d : Nat → Nat)
    (ht : 5 ≤ t)
    (hcan : Canonical (orbit 196 t) d (L - 1))
    (hbase : 2 * m + 10 ≤ L)
    (hp : wordPrefix (columnSum d (L - 1)) (m + 5) ∈
      ASecondZeroSurvivors.rowsElevenSurvivors m)
    (hnext : nextColumns (columnSum d (L - 1)) (L - 1) (m + 4) = 15) :
    2 * m + 13 ≤ L := by
  have hl := AZeroTailResidue.actual_eleven_follower_width t L m d hcan hbase hp
  have hrow : wordPrefix (columnSum d (L - 1)) (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [5,9] := by
    rw [(ASecondZeroSurvivors.zero_survivors_explicit m).2] at hp
    simpa only [List.mem_singleton] using hp
  have hne : L ≠ 2 * m + 12 := by
    intro hsmall
    have hK : L - 1 = 2 * m + 11 := by omega
    have hc : Canonical (orbit 196 t) d (2 * m + 11) := by
      simpa only [hK] using hcan
    have hp' : wordPrefix (columnSum d (2 * m + 11)) (m + 5) =
        ZeroGapASecond.join [14,14,0] m 0 [5,9] := by
      simpa only [hK] using hrow
    have hn' : nextColumns (columnSum d (2 * m + 11)) (2 * m + 11) (m + 4) = 15 := by
      simpa only [hK] using hnext
    exact actual_tail59_next_boundary_impossible t m d ht hc hp' hn'
  omega

/-- Public reuse of the existing complete symmetric-prefix value lemma. -/
theorem symmetric_prefix_value
    (q : Nat → Nat) (K k : Nat) (w p tail : List Nat)
    (ha : Admissible K q) (hhalf : K ≤ 2 * k)
    (hw : w.length = K) (hp : p.length = k)
    (hr : w.reverse = w) (happend : w = p ++ tail)
    (hprefix : wordPrefix q k = p) :
    value q K = wordValue w :=
  full_value_of_symmetric_prefix q K k w p tail ha hhalf hw hp hr happend hprefix

/-- Public reuse of the existing modulus99-to11 power alternatives. -/
theorem ten_power_mod11_alternatives (k : Nat) :
    10 ^ k % 11 = 1 ∨ 10 ^ k % 11 = 10 :=
  ten_power_mod11_cases k

#print axioms tail514_boundary_mod11
#print axioms actual_tail514_boundary_impossible
#print axioms actual_zero_follower_widths
#print axioms tail59_boundary_center
#print axioms tail59_center_eight_output
#print axioms actual_tail59_next_boundary_impossible
#print axioms actual_eleven_follower_width

#print axioms symmetric_prefix_value
#print axioms ten_power_mod11_alternatives

end Direct196Overflow.AZeroTailMod11
