import P196.Direct196Overflow.AZeroTailMod11
import P196.Direct196Overflow.AZeroRunActual

/-!
Future, excluded continuation beyond the frozen first sharp frontier.
The odd second-source boundary is treated on one actual carry history.
Complete reflected word values reuse the existing exported support proofs.
This source is pending compilation; no new trajectory is evaluated.
-/
namespace Direct196Overflow.AZeroOddBoundary

open Lychrel196 DecimalDigits DecimalMass FoldedDecimal SevenColumnProjection
open ZeroGapBValue

set_option autoImplicit false
set_option Elab.async false

private def oddTailWord (m a b c : Nat) : List Nat :=
  [14,14] ++ List.replicate (m + 1) 0 ++ [a,b,c,b,a] ++
    List.replicate (m + 1) 0 ++ [14,14]

private theorem odd_tail_complete_value (q : Nat → Nat) (m a b c : Nat)
    (ha : Admissible (2 * m + 11) q)
    (hp : wordPrefix q (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [a,b])
    (hc : q (m + 5) = c) :
    value q (2 * m + 11) = wordValue (oddTailWord m a b c) := by
  have hp' : wordPrefix q (m + 6) =
      ZeroGapASecond.join [14,14,0] m 0 [a,b] ++ [c] := by
    rw [show m + 6 = (m + 5) + 1 by omega,wordPrefix_eq_range_map,
      List.range_succ,List.map_append]
    change (List.range (m + 5)).map q ++ [q (m + 5)] =
      ZeroGapASecond.join [14,14,0] m 0 [a,b] ++ [c]
    rw [← wordPrefix_eq_range_map,hp,hc]
  apply AZeroTailMod11.symmetric_prefix_value q (2 * m + 11) (m + 6)
    (oddTailWord m a b c)
    (ZeroGapASecond.join [14,14,0] m 0 [a,b] ++ [c])
    ([b,a] ++ List.replicate (m + 1) 0 ++ [14,14]) ha (by omega)
  · simp only [oddTailWord,List.length_append,List.length_cons,
      List.length_replicate,List.length_nil]
    omega
  · simp only [ZeroGapASecond.join,List.length_append,List.length_cons,
      List.length_replicate,List.length_nil]
    omega
  · simp [oddTailWord,List.reverse_append,List.append_assoc]
  · simp [oddTailWord,ZeroGapASecond.join,List.replicate_succ,List.append_assoc]
  · exact hp'

private theorem odd_word_centres (m a b c : Nat)
    (hc : c ≤ 18) (heven : c % 2 = 0)
    (hab : (a = 5 ∧ b = 5) ∨ (a = 5 ∧ b = 14) ∨ (a = 14 ∧ b = 5))
    (hz : wordValue (oddTailWord m a b c) % 11 = 0) :
    (a = 5 ∧ b = 5 ∧ c = 0) ∨
    (a = 5 ∧ b = 14 ∧ c = 18) ∨
    (a = 14 ∧ b = 5 ∧ c = 4) := by
  have hcap : wordValue [14,14] = 154 := rfl
  change wordValue (14 :: 14 :: (List.replicate (m + 1) 0 ++
    (a :: b :: c :: b :: a :: (List.replicate (m + 1) 0 ++ [14,14])))) % 11 = 0 at hz
  rw [wordValue_cons,wordValue_cons,zero_prefix,wordValue_cons,wordValue_cons,
    wordValue_cons,wordValue_cons,wordValue_cons,zero_prefix,hcap] at hz
  rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · left
    refine ⟨rfl,rfl,?_⟩
    rcases AZeroTailMod11.ten_power_mod11_alternatives (m + 1) with h | h <;>
      simp only [Nat.add_mod,Nat.mul_mod,h,Nat.reduceMod,Nat.reduceMul,
        Nat.reduceAdd,Nat.mul_zero,Nat.zero_mul,Nat.mul_one,Nat.one_mul,
        Nat.add_zero,Nat.zero_add,Nat.mod_mod] at hz <;> omega
  · right
    left
    refine ⟨rfl,rfl,?_⟩
    rcases AZeroTailMod11.ten_power_mod11_alternatives (m + 1) with h | h <;>
      simp only [Nat.add_mod,Nat.mul_mod,h,Nat.reduceMod,Nat.reduceMul,
        Nat.reduceAdd,Nat.mul_zero,Nat.zero_mul,Nat.mul_one,Nat.one_mul,
        Nat.add_zero,Nat.zero_add,Nat.mod_mod] at hz <;> omega
  · right
    right
    refine ⟨rfl,rfl,?_⟩
    rcases AZeroTailMod11.ten_power_mod11_alternatives (m + 1) with h | h <;>
      simp only [Nat.add_mod,Nat.mul_mod,h,Nat.reduceMod,Nat.reduceMul,
        Nat.reduceAdd,Nat.mul_zero,Nat.zero_mul,Nat.mul_one,Nat.one_mul,
        Nat.add_zero,Nat.zero_add,Nat.mod_mod] at hz <;> omega

private theorem odd_tail_centres (q : Nat → Nat) (m a b : Nat)
    (ha : Admissible (2 * m + 11) q)
    (hp : wordPrefix q (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [a,b])
    (hab : (a = 5 ∧ b = 5) ∨ (a = 5 ∧ b = 14) ∨ (a = 14 ∧ b = 5))
    (hz : value q (2 * m + 11) % 11 = 0) :
    (a = 5 ∧ b = 5 ∧ q (m + 5) = 0) ∨
    (a = 5 ∧ b = 14 ∧ q (m + 5) = 18) ∨
    (a = 14 ∧ b = 5 ∧ q (m + 5) = 4) := by
  have hv := odd_tail_complete_value q m a b (q (m + 5)) ha hp rfl
  rw [hv] at hz
  exact odd_word_centres m a b (q (m + 5))
    (ha.2.2.1 (m + 5) (by omega))
    (ha.2.2.2.2 (m + 5) (by omega) (by omega)) hab hz

private theorem tail_entries (q : Nat → Nat) (m a b : Nat)
    (hp : wordPrefix q (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [a,b]) :
    q (m + 2) = 0 ∧ q (m + 3) = a ∧ q (m + 4) = b := by
  have hz : q (m + 2) = 0 := by
    have hv := ZeroGapBWhole.prefix_value q (m + 5)
      (ZeroGapASecond.join [14,14,0] m 0 [a,b]) hp (m + 2) (by omega)
    have hs : ZeroGapASecond.join [14,14,0] m 0 [a,b] =
        [14,14] ++ List.replicate (m + 1) 0 ++ [a,b] := by
      simp [ZeroGapASecond.join,List.replicate_succ,List.append_assoc]
    rw [hs] at hv
    have he : ([14,14] ++ List.replicate (m + 1) 0 ++ [a,b]).getD (m + 2) 0 = 0 := by
      change (List.replicate (m + 1) 0 ++ [a,b]).getD m 0 = 0
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp),
        List.getElem?_replicate_of_lt (by omega)]
    exact hv.trans he
  have ha : q (m + 3) = a := by
    have hv := ZeroGapBWhole.prefix_value q (m + 5)
      (ZeroGapASecond.join [14,14,0] m 0 [a,b]) hp (m + 3) (by omega)
    have he : (ZeroGapASecond.join [14,14,0] m 0 [a,b]).getD (m + 3) 0 = a := by
      change (List.replicate m 0 ++ [a,b]).getD m 0 = a
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
      simp
    exact hv.trans he
  have hb : q (m + 4) = b := by
    have hv := ZeroGapBWhole.prefix_value q (m + 5)
      (ZeroGapASecond.join [14,14,0] m 0 [a,b]) hp (m + 4) (by omega)
    have he : (ZeroGapASecond.join [14,14,0] m 0 [a,b]).getD (m + 4) 0 = b := by
      change (List.replicate m 0 ++ [a,b]).getD (m + 1) 0 = b
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
      rw [List.length_replicate,show m + 1 - m = 1 by omega] <;> simp
    exact hv.trans he
  exact ⟨hz,ha,hb⟩

private theorem tail_low_carries (q : Nat → Nat) (m a b : Nat)
    (ha : Admissible (2 * m + 11) q)
    (hp : wordPrefix q (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [a,b])
    (haChoice : a = 5 ∨ a = 14) (hbChoice : b = 5 ∨ b = 14) :
    DecimalDigits.carry q (m + 3) = 0 ∧
    DecimalDigits.carry q (m + 4) = a / 10 ∧
    DecimalDigits.carry q (m + 5) = b / 10 := by
  obtain ⟨hz,hA,hB⟩ := tail_entries q m a b hp
  have hb := carry_bounded q (2 * m + 11) ha.2.2.1 (m + 2) (by omega)
  have hc3 : DecimalDigits.carry q (m + 3) = 0 := by
    change (q (m + 2) + DecimalDigits.carry q (m + 2)) / 10 = 0
    rw [hz]
    omega
  have hc4 : DecimalDigits.carry q (m + 4) = a / 10 := by
    change (q (m + 3) + DecimalDigits.carry q (m + 3)) / 10 = a / 10
    rw [hA,hc3,Nat.add_zero]
  refine ⟨hc3,hc4,?_⟩
  change (q (m + 4) + DecimalDigits.carry q (m + 4)) / 10 = b / 10
  rw [hB,hc4]
  rcases haChoice with rfl | rfl <;> rcases hbChoice with rfl | rfl <;> decide

private theorem odd_tail_next_center (q : Nat → Nat) (m a b c : Nat)
    (ha : Admissible (2 * m + 11) q)
    (hg : DecimalDigits.carry q (2 * m + 11) = 1)
    (hp : wordPrefix q (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [a,b])
    (haChoice : a = 5 ∨ a = 14) (hbChoice : b = 5 ∨ b = 14)
    (hc : q (m + 5) = c) :
    nextColumns q (2 * m + 11) (m + 5) =
      (c + b / 10) % 10 + (b + (c + b / 10) / 10) % 10 := by
  have hB := (tail_entries q m a b hp).2.2
  have hc5 := (tail_low_carries q m a b ha hp haChoice hbChoice).2.2
  have hc6 : DecimalDigits.carry q (m + 6) = (c + b / 10) / 10 := by
    change (q (m + 5) + DecimalDigits.carry q (m + 5)) / 10 =
      (c + b / 10) / 10
    rw [hc,hc5]
  have hmirror : q (m + 6) = b := by
    have hs := ha.2.2.2.1 (m + 6) (by omega)
    rw [show 2 * m + 11 - 1 - (m + 6) = m + 4 by omega] at hs
    exact hs.trans hB
  have he := folded_emission_overflow q (2 * m + 11) (m + 5) (by omega) hg
  rw [hc,hc5,show 2 * m + 11 - (m + 5) = m + 6 by omega] at he
  simpa only [extended,if_pos (show m + 6 < 2 * m + 11 by omega),
    output,hmirror,hc6] using he

private theorem even_next_center (r : Nat → Nat) (m : Nat)
    (ha : Admissible (2 * m + 12) r)
    (hg : DecimalDigits.carry r (2 * m + 12) = 0)
    (h5 : r (m + 3) = 5) (h10 : r (m + 4) = 10) :
    nextColumns r (2 * m + 12) (m + 5) =
      (r (m + 5) + 1) % 10 +
        (r (m + 5) + (r (m + 5) + 1) / 10) % 10 := by
  have hb := carry_bounded r (2 * m + 12) ha.2.2.1 (m + 3) (by omega)
  have hc4 : DecimalDigits.carry r (m + 4) = 0 := by
    change (r (m + 3) + DecimalDigits.carry r (m + 3)) / 10 = 0
    rw [h5]
    omega
  have hc5 : DecimalDigits.carry r (m + 5) = 1 := by
    change (r (m + 4) + DecimalDigits.carry r (m + 4)) / 10 = 1
    rw [h10,hc4]
  have hc6 : DecimalDigits.carry r (m + 6) = (r (m + 5) + 1) / 10 := by
    change (r (m + 5) + DecimalDigits.carry r (m + 5)) / 10 =
      (r (m + 5) + 1) / 10
    rw [hc5]
  have he := folded_emission_no_overflow r (2 * m + 12) (m + 5)
    (by omega) ha.2.2.2.1 hg
  simpa only [show 2 * m + 12 - 1 - (m + 5) = m + 6 by omega,hc5,hc6] using he

/-- A genuine odd nongrowth source cannot emit zero,5,5,zero at
these last four low-half positions when the first source coefficient
there is also zero. The midpoint parity is the physical source parity. -/
theorem nongrowth_tail55_zero_impossible (g : Nat → Nat) (m : Nat)
    (ha : Admissible (2 * m + 11) g)
    (hg : DecimalDigits.carry g (2 * m + 11) = 0)
    (hsourceZero : g (m + 2) = 0)
    (hz : nextColumns g (2 * m + 11) (m + 2) = 0)
    (hA : nextColumns g (2 * m + 11) (m + 3) = 5)
    (hB : nextColumns g (2 * m + 11) (m + 4) = 5)
    (hC : nextColumns g (2 * m + 11) (m + 5) = 0) : False := by
  have hb2 := carry_bounded g (2 * m + 11) ha.2.2.1 (m + 2) (by omega)
  have hb8 := carry_bounded g (2 * m + 11) ha.2.2.1 (m + 8) (by omega)
  have hez := folded_emission_no_overflow g (2 * m + 11) (m + 2)
    (by omega) ha.2.2.2.1 hg
  rw [hz,hsourceZero,show 2 * m + 11 - 1 - (m + 2) = m + 8 by omega] at hez
  simp only [Nat.zero_add] at hez
  have hc8 : DecimalDigits.carry g (m + 8) = 0 := by omega
  have hc3 : DecimalDigits.carry g (m + 3) = 0 := by
    change (g (m + 2) + DecimalDigits.carry g (m + 2)) / 10 = 0
    rw [hsourceZero]
    omega
  have hb7 := carry_bounded g (2 * m + 11) ha.2.2.1 (m + 7) (by omega)
  have hfa := (folded_carry_transition g (2 * m + 11) (m + 3)
    (by omega) ha.2.2.2.1).2
  rw [show 2 * m + 11 - (m + 3) = m + 8 by omega,
    show 2 * m + 11 - 1 - (m + 3) = m + 7 by omega,hc8] at hfa
  have hsmall : g (m + 3) < 10 := by omega
  have hc4 : DecimalDigits.carry g (m + 4) = 0 := by
    change (g (m + 3) + DecimalDigits.carry g (m + 3)) / 10 = 0
    rw [hc3,Nat.add_zero]
    exact Nat.div_eq_of_lt hsmall
  have hea := next_column_no_overflow g (2 * m + 11) (m + 3)
    (by omega) ha.2.2.2.1 hg
  rw [hA,show 2 * m + 11 - (m + 3) = m + 8 by omega,
    show 2 * m + 11 - 1 - (m + 3) = m + 7 by omega] at hea
  change 5 + 10 * (DecimalDigits.carry g (m + 4) +
      DecimalDigits.carry g (m + 8)) =
    2 * g (m + 3) + DecimalDigits.carry g (m + 3) +
      DecimalDigits.carry g (m + 7) at hea
  rw [hc3,hc4,hc8] at hea
  have hc7 : DecimalDigits.carry g (m + 7) = 1 := by omega
  have hb5 := carry_bounded g (2 * m + 11) ha.2.2.1 (m + 5) (by omega)
  have hb6 := carry_bounded g (2 * m + 11) ha.2.2.1 (m + 6) (by omega)
  have hfb := (folded_carry_transition g (2 * m + 11) (m + 4)
    (by omega) ha.2.2.2.1).2
  rw [show 2 * m + 11 - (m + 4) = m + 7 by omega,
    show 2 * m + 11 - 1 - (m + 4) = m + 6 by omega,hc7] at hfb
  have heb := next_column_no_overflow g (2 * m + 11) (m + 4)
    (by omega) ha.2.2.2.1 hg
  rw [hB,show 2 * m + 11 - (m + 4) = m + 7 by omega,
    show 2 * m + 11 - 1 - (m + 4) = m + 6 by omega] at heb
  change 5 + 10 * (DecimalDigits.carry g (m + 5) +
      DecimalDigits.carry g (m + 7)) =
    2 * g (m + 4) + DecimalDigits.carry g (m + 4) +
      DecimalDigits.carry g (m + 6) at heb
  rw [hc4,hc7] at heb
  have hc5 : DecimalDigits.carry g (m + 5) = 1 := by
    by_cases hzero : DecimalDigits.carry g (m + 5) = 0
    · rw [hzero] at heb
      have hvalue : g (m + 4) = 7 := by omega
      rw [hvalue] at hfb
      omega
    · omega
  have hec := folded_emission_no_overflow g (2 * m + 11) (m + 5)
    (by omega) ha.2.2.2.1 hg
  rw [hC,show 2 * m + 11 - 1 - (m + 5) = m + 5 by omega,hc5] at hec
  have hcenterBound := ha.2.2.1 (m + 5) (by omega)
  have hcenterEven := ha.2.2.2.2 (m + 5) (by omega) (by omega)
  omega


#print axioms nongrowth_tail55_zero_impossible
end Direct196Overflow.AZeroOddBoundary
