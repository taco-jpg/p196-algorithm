import P196.Direct196Overflow.AZeroTailMod11
import P196.Direct196Overflow.AZeroRunActual
import P196.Direct196Overflow.AZeroOddBoundaryMass
import P196.Direct196Overflow.EvenPrefixWidth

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

private theorem decimal_cons_mod11_congr (a x y : Nat)
    (h : x % 11 = y % 11) :
    (a + 10 * x) % 11 = (a + 10 * y) % 11 := by
  calc
    (a + 10 * x) % 11 =
        (a % 11 + ((10 % 11) * (x % 11)) % 11) % 11 := by
      rw [Nat.add_mod,Nat.mul_mod]
    _ = (a % 11 + ((10 % 11) * (y % 11)) % 11) % 11 := by rw [h]
    _ = (a + 10 * y) % 11 := by
      symm
      rw [Nat.add_mod,Nat.mul_mod]

private theorem product_mod11_congr (x y u v : Nat)
    (hxy : x % 11 = y % 11) (huv : u % 11 = v % 11) :
    (x * u) % 11 = (y * v) % 11 := by
  calc
    (x * u) % 11 = ((x % 11) * (u % 11)) % 11 := Nat.mul_mod _ _ _
    _ = ((y % 11) * (v % 11)) % 11 := by rw [hxy,huv]
    _ = (y * v) % 11 := (Nat.mul_mod _ _ _).symm

private theorem odd_word_mod11_reduction (m a b c r : Nat)
    (hr : 10 ^ (m + 1) % 11 = r % 11) :
    wordValue (oddTailWord m a b c) % 11 =
      (14 + 10 * (14 + 10 *
        (r * (a + 10 * (b + 10 * (c + 10 * (b + 10 * a))))))) % 11 := by
  have hcap : wordValue [14,14] = 154 := rfl
  have hzero : (10 ^ (m + 1) * 154) % 11 = 0 % 11 := by
    rw [Nat.mul_mod] <;>
      simp only [Nat.reduceMod,Nat.mul_zero,Nat.zero_mod]
  have hA := decimal_cons_mod11_congr a (10 ^ (m + 1) * 154) 0 hzero
  simp only [Nat.mul_zero,Nat.add_zero] at hA
  have hB := decimal_cons_mod11_congr b _ _ hA
  have hC := decimal_cons_mod11_congr c _ _ hB
  have hB' := decimal_cons_mod11_congr b _ _ hC
  have hA' := decimal_cons_mod11_congr a _ _ hB'
  have hmiddle := product_mod11_congr (10 ^ (m + 1)) r _ _ hr hA'
  have hhead1 := decimal_cons_mod11_congr 14 _ _ hmiddle
  have hhead0 := decimal_cons_mod11_congr 14 _ _ hhead1
  simp only [oddTailWord,List.append_assoc,List.cons_append,List.nil_append]
  rw [wordValue_cons,wordValue_cons,zero_prefix,wordValue_cons,wordValue_cons,
    wordValue_cons,wordValue_cons,wordValue_cons,zero_prefix,hcap]
  exact hhead0

private theorem odd_word_centres (m a b c : Nat)
    (hc : c ≤ 18) (heven : c % 2 = 0)
    (hab : (a = 5 ∧ b = 5) ∨ (a = 5 ∧ b = 14) ∨ (a = 14 ∧ b = 5))
    (hz : wordValue (oddTailWord m a b c) % 11 = 0) :
    (a = 5 ∧ b = 5 ∧ c = 0) ∨
    (a = 5 ∧ b = 14 ∧ c = 18) ∨
    (a = 14 ∧ b = 5 ∧ c = 4) := by
  rcases AZeroTailMod11.ten_power_mod11_alternatives (m + 1) with h | h
  · have hreduce := odd_word_mod11_reduction m a b c 1
      (by simpa only [Nat.reduceMod] using h)
    rw [hreduce] at hz
    have hlinear :
        14 + 10 * (14 + 10 *
          (1 * (a + 10 * (b + 10 * (c + 10 * (b + 10 * a)))))) =
        154 + 100 * (10001 * a + 1010 * b) + 10000 * c := by omega
    rw [hlinear] at hz
    rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · left
      refine ⟨rfl,rfl,?_⟩
      simp only [Nat.reduceMul,Nat.reduceAdd] at hz
      rw [Nat.add_mod,Nat.mul_mod] at hz
      simp only [Nat.reduceMod,Nat.one_mul,Nat.zero_add,Nat.mod_mod] at hz
      omega
    · right
      left
      refine ⟨rfl,rfl,?_⟩
      simp only [Nat.reduceMul,Nat.reduceAdd] at hz
      rw [Nat.add_mod,Nat.mul_mod] at hz
      simp only [Nat.reduceMod,Nat.one_mul,Nat.zero_add,Nat.mod_mod] at hz
      omega
    · right
      right
      refine ⟨rfl,rfl,?_⟩
      simp only [Nat.reduceMul,Nat.reduceAdd] at hz
      rw [Nat.add_mod,Nat.mul_mod] at hz
      simp only [Nat.reduceMod,Nat.one_mul,Nat.zero_add,Nat.mod_mod] at hz
      omega
  · have hreduce := odd_word_mod11_reduction m a b c 10
      (by simpa only [Nat.reduceMod] using h)
    rw [hreduce] at hz
    have hlinear :
        14 + 10 * (14 + 10 *
          (10 * (a + 10 * (b + 10 * (c + 10 * (b + 10 * a)))))) =
        154 + 1000 * (10001 * a + 1010 * b) + 100000 * c := by omega
    rw [hlinear] at hz
    rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · left
      refine ⟨rfl,rfl,?_⟩
      simp only [Nat.reduceMul,Nat.reduceAdd] at hz
      rw [Nat.add_mod,Nat.mul_mod] at hz
      simp only [Nat.reduceMod,Nat.one_mul,Nat.zero_add,Nat.mod_mod] at hz
      omega
    · right
      left
      refine ⟨rfl,rfl,?_⟩
      simp only [Nat.reduceMul,Nat.reduceAdd] at hz
      rw [Nat.add_mod,Nat.mul_mod] at hz
      simp only [Nat.reduceMod,Nat.one_mul,Nat.zero_add,Nat.mod_mod] at hz
      omega
    · right
      right
      refine ⟨rfl,rfl,?_⟩
      simp only [Nat.reduceMul,Nat.reduceAdd] at hz
      rw [Nat.add_mod,Nat.mul_mod] at hz
      simp only [Nat.reduceMod,Nat.one_mul,Nat.zero_add,Nat.mod_mod] at hz
      omega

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
        List.getElem?_replicate_of_lt (by omega),Option.getD_some]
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


private theorem zero_run_prefix (q : Nat → Nat) (m a b : Nat)
    (hp : wordPrefix q (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [a,b]) :
    wordPrefix q (m + 3) = [14,14] ++ List.replicate (m + 1) 0 := by
  have hcut := congrArg (List.take (m + 3)) hp
  rw [wordPrefix_eq_range_map,← List.map_take,List.take_range,
    Nat.min_eq_left (by omega : m + 3 ≤ m + 5),
    ← wordPrefix_eq_range_map] at hcut
  have he : (ZeroGapASecond.join [14,14,0] m 0 [a,b]).take (m + 3) =
      [14,14] ++ List.replicate (m + 1) 0 := by
    change 14 :: 14 :: 0 :: (List.replicate m 0 ++ [a,b]).take m =
      [14,14] ++ List.replicate (m + 1) 0
    rw [List.take_append_of_le_length (by simp)]
    simp [List.replicate_succ]
  exact hcut.trans he

private theorem actual_paired_value_mod11 (t L : Nat) (d : Nat → Nat)
    (ht : 5 ≤ t) (hcan : Canonical (orbit 196 t) d L) :
    value (columnSum d L) L % 11 = 0 := by
  have hs := step_eq_word_value (orbit 196 t) d (columnSum d L) L
    hcan (fun _ _ => rfl)
  change orbit 196 (t + 1) = value (columnSum d L) L at hs
  have hz := AstraModular.orbit_mod11_eq_zero_of_six_le 196 (t + 1)
    (by decide) (by omega)
  rw [hs] at hz
  exact hz

/-- The odd-width55 boundary already contradicts an actual predecessor.
The reused zero-run theorem supplies that SAME predecessor with carry0;
no independent middle inlet or alternative realization is assumed. -/
theorem actual_tail55_odd_boundary_impossible (t m : Nat) (d : Nat → Nat)
    (ht : 102 ≤ t)
    (hcan : Canonical (orbit 196 t) d (2 * m + 11))
    (hp : wordPrefix (columnSum d (2 * m + 11)) (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [5,5]) : False := by
  let q := columnSum d (2 * m + 11)
  have ha : Admissible (2 * m + 11) q :=
    NormalizationBridge.canonical_admissible _ _ _ hcan
  have hm : value q (2 * m + 11) % 11 = 0 :=
    actual_paired_value_mod11 t (2 * m + 11) d (by omega) hcan
  have hcCases := odd_tail_centres q m 5 5 ha hp
    (Or.inl ⟨rfl,rfl⟩) hm
  have hc : q (m + 5) = 0 := by
    rcases hcCases with hc0 | hc18 | hc4
    · exact hc0.2.2
    · omega
    · omega
  have hshort : wordPrefix (columnSum d (2 * m + 11)) ((m + 1) + 2) =
      [14,14] ++ List.replicate (m + 1) 0 := by
    simpa only [show m + 1 + 2 = m + 3 by omega] using
      zero_run_prefix q m 5 5 hp
  obtain ⟨g,h,hg,hcg,hpg,_,_,_,hcols,_⟩ :=
    AZeroRunActual.actual_fourteens_zero_predecessors
      t (2 * m + 11) (m + 1) d ht (by omega) (by omega) hcan hshort
  have hag : Admissible (2 * m + 11) (columnSum g (2 * m + 11)) :=
    NormalizationBridge.canonical_admissible _ _ _ hg
  have hgzero : columnSum g (2 * m + 11) (m + 2) = 0 := by
    have hv := ZeroGapBWhole.prefix_value (columnSum g (2 * m + 11))
      ((m + 1) + 2) ([7,7] ++ List.replicate (m + 1) 0)
      hpg (m + 2) (by omega)
    change columnSum g (2 * m + 11) (m + 2) =
      (List.replicate (m + 1) 0).getD m 0 at hv
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_replicate_of_lt (show m < m + 1 by omega),Option.getD_some] using hv
  obtain ⟨hz,hA,hB⟩ := tail_entries q m 5 5 hp
  exact nongrowth_tail55_zero_impossible (columnSum g (2 * m + 11)) m
    hag hcg hgzero
    ((hcols (m + 2) (by omega)).trans hz)
    ((hcols (m + 3) (by omega)).trans hA)
    ((hcols (m + 4) (by omega)).trans hB)
    ((hcols (m + 5) (by omega)).trans hc)


private theorem canonical_step_columns
    (u K L : Nat) (f e : Nat → Nat)
    (hf : Canonical (orbit 196 u) f K)
    (he : Canonical (orbit 196 (u + 1)) e L) :
    ∀ i, i < L →
      nextColumns (columnSum f K) K i = columnSum e L i := by
  obtain ⟨g,hg,hrep⟩ := FoldedDecimal.representation_next
    (orbit 196 u) f (columnSum f K) K hf (fun _ _ => rfl)
  change Canonical (orbit 196 (u + 1)) g
    (nextWidth (columnSum f K) K) at hg
  obtain ⟨hW,hdigits⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique hg he
  rw [hW] at hrep hdigits
  intro i hi
  rw [← hrep i hi]
  simp only [columnSum,reflected]
  rw [hdigits i hi,hdigits (L - 1 - i) (by omega)]

private theorem source_tail (r : Nat → Nat) (m a : Nat)
    (hp : wordPrefix r (m + 5) = ZeroGapA.source m a) :
    r (m + 3) = 5 ∧ r (m + 4) = a := by
  constructor
  · have hv := ZeroGapBWhole.prefix_value r (m + 5)
      (ZeroGapA.source m a) hp (m + 3) (by omega)
    have he : (ZeroGapA.source m a).getD (m + 3) 0 = 5 := by
      change (List.replicate m 0 ++ [5,a]).getD m 0 = 5
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
      simp
    exact hv.trans he
  · have hv := ZeroGapBWhole.prefix_value r (m + 5)
      (ZeroGapA.source m a) hp (m + 4) (by omega)
    have he : (ZeroGapA.source m a).getD (m + 4) 0 = a := by
      change (List.replicate m 0 ++ [5,a]).getD (m + 1) 0 = a
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
      rw [List.length_replicate,show m + 1 - m = 1 by omega] <;> simp
    exact hv.trans he


/-- At final width2m+12, none of the three non-even follower-zero
tails is compatible with the SAME actual f -> e -> d history and a
binary current profile. The55 case uses one further actual predecessor. -/
theorem actual_three_tail_boundary_impossible
    (t m a b : Nat) (d e f : Nat → Nat) (ht : 105 ≤ t)
    (hcan : Canonical (orbit 196 t) d (2 * m + 12))
    (he : Canonical (orbit 196 (t - 1)) e (2 * m + 12))
    (hf : Canonical (orbit 196 (t - 2)) f (2 * m + 11))
    (hce : DecimalDigits.carry (columnSum e (2 * m + 12)) (2 * m + 12) = 0)
    (hcf : DecimalDigits.carry (columnSum f (2 * m + 11)) (2 * m + 11) = 1)
    (hp : wordPrefix (columnSum d (2 * m + 12)) (m + 5) = ZeroGapA.target m 0)
    (hsource : wordPrefix (columnSum e (2 * m + 12)) (m + 5) = ZeroGapA.source m 10)
    (hrow : wordPrefix (columnSum f (2 * m + 11)) (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [a,b])
    (hab : (a = 5 ∧ b = 5) ∨ (a = 5 ∧ b = 14) ∨ (a = 14 ∧ b = 5))
    (hbinary : ∀ i, i < 2 * m + 12 →
      columnSum d (2 * m + 12) i = 0 ∨ columnSum d (2 * m + 12) i = 11) :
    False := by
  let q := columnSum f (2 * m + 11)
  let r := columnSum e (2 * m + 12)
  let s := columnSum d (2 * m + 12)
  have haq : Admissible (2 * m + 11) q :=
    NormalizationBridge.canonical_admissible _ _ _ hf
  have har : Admissible (2 * m + 12) r :=
    NormalizationBridge.canonical_admissible _ _ _ he
  have heStep : Canonical (orbit 196 ((t - 2) + 1)) e (2 * m + 12) := by
    simpa only [show (t - 2) + 1 = t - 1 by omega] using he
  have hdStep : Canonical (orbit 196 ((t - 1) + 1)) d (2 * m + 12) := by
    simpa only [show (t - 1) + 1 = t by omega] using hcan
  have hcols : ∀ i, i < 2 * m + 12 →
      nextColumns q (2 * m + 11) i = r i :=
    canonical_step_columns (t - 2) (2 * m + 11) (2 * m + 12) f e hf heStep
  have hafter : ∀ i, i < 2 * m + 12 →
      nextColumns r (2 * m + 12) i = s i :=
    canonical_step_columns (t - 1) (2 * m + 12) (2 * m + 12) e d he hdStep
  obtain ⟨hr5,hr10⟩ := source_tail r m 10 hsource
  have hm : value q (2 * m + 11) % 11 = 0 :=
    actual_paired_value_mod11 (t - 2) (2 * m + 11) f (by omega) hf
  rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact actual_tail55_odd_boundary_impossible (t - 2) m f (by omega) hf hrow
  · have hcases := odd_tail_centres q m 5 14 haq hrow
      (Or.inr (Or.inl ⟨rfl,rfl⟩)) hm
    have hc18 : q (m + 5) = 18 := by
      rcases hcases with h0 | h18 | h4 <;> omega
    have hqc := odd_tail_next_center q m 5 14 18 haq hcf hrow
      (Or.inl rfl) (Or.inr rfl) hc18
    have hqc14 : nextColumns q (2 * m + 11) (m + 5) = 14 := by
      simpa only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using hqc
    have hrc : r (m + 5) = 14 :=
      (hcols (m + 5) (by omega)).symm.trans hqc14
    have hrcNext := even_next_center r m har hce hr5 hr10
    rw [hrc] at hrcNext
    have hrc10 : nextColumns r (2 * m + 12) (m + 5) = 10 := by
      simpa only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using hrcNext
    have hsc : s (m + 5) = 10 :=
      (hafter (m + 5) (by omega)).symm.trans hrc10
    have hbin : s (m + 5) = 0 ∨ s (m + 5) = 11 :=
      hbinary (m + 5) (by omega)
    rcases hbin with h0 | h11 <;> omega
  · have hcases := odd_tail_centres q m 14 5 haq hrow
      (Or.inr (Or.inr ⟨rfl,rfl⟩)) hm
    have hc4 : q (m + 5) = 4 := by
      rcases hcases with h0 | h18 | h4 <;> omega
    have hqc := odd_tail_next_center q m 14 5 4 haq hcf hrow
      (Or.inr rfl) (Or.inl rfl) hc4
    have hqc9 : nextColumns q (2 * m + 11) (m + 5) = 9 := by
      simpa only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using hqc
    have hrc : r (m + 5) = 9 :=
      (hcols (m + 5) (by omega)).symm.trans hqc9
    have hrcNext := even_next_center r m har hce hr5 hr10
    rw [hrc] at hrcNext
    have hrc0 : nextColumns r (2 * m + 12) (m + 5) = 0 := by
      simpa only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using hrcNext
    have hsc : s (m + 5) = 0 :=
      (hafter (m + 5) (by omega)).symm.trans hrc0
    exact AZeroOddBoundaryMass.actual_zero_center_boundary_impossible
      t m d hcan hp hsc


/-- Uniform next A width bound, preserving the SAME supplied current
row and both canonical predecessors. The existing all-even14,14 bound
is reused; the other three tails consume the new odd-boundary exclusion.
This is a conditional first-hit frontier refinement, not global avoidance. -/
theorem actual_zero_follower_thirteen_width
    (t L m : Nat) (d e f : Nat → Nat) (ht : 105 ≤ t)
    (hcan : Canonical (orbit 196 t) d L)
    (he : Canonical (orbit 196 (t - 1)) e L)
    (hf : Canonical (orbit 196 (t - 2)) f (L - 1))
    (hce : DecimalDigits.carry (columnSum e L) L = 0)
    (hcf : DecimalDigits.carry (columnSum f (L - 1)) (L - 1) = 1)
    (hp : wordPrefix (columnSum d L) (m + 5) = ZeroGapA.target m 0)
    (hsource : wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 10)
    (hrow : wordPrefix (columnSum f (L - 1)) (m + 5) ∈
      ASecondZeroSurvivors.rowsZeroSurvivors m)
    (hbase : 2 * m + 12 ≤ L)
    (hc : DecimalDigits.carry (columnSum d L) L = 1)
    (hfirst : ∀ u, u ≤ t → ¬ Palindrome (orbit 196 u))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    2 * m + 13 ≤ L := by
  by_cases hlarge : 2 * m + 13 ≤ L
  · exact hlarge
  · have hL : L = 2 * m + 12 := by omega
    subst L
    have hK : (2 * m + 12) - 1 = 2 * m + 11 := by omega
    rw [hK] at hf hcf hrow
    have hpalStep : Palindrome (step (value d (2 * m + 12))) := by
      rw [hcan.2.2.2]
      exact hpal
    have hbinary : ∀ i, i < 2 * m + 12 →
        columnSum d (2 * m + 12) i = 0 ∨ columnSum d (2 * m + 12) i = 11 :=
      ((DecimalDigits.step_palindrome_iff_overflow d (2 * m + 12)
        hcan.1 hcan.2.1 hcan.2.2.1 hc).mp hpalStep).2
    rw [(ASecondZeroSurvivors.zero_survivors_explicit m).1] at hrow
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_singleton,
      List.not_mem_nil,or_false] at hrow
    rcases hrow with h55 | h514 | h145 | h1414
    · exact False.elim (actual_three_tail_boundary_impossible t m 5 5 d e f ht
        hcan he hf hce hcf hp hsource h55 (Or.inl ⟨rfl,rfl⟩) hbinary)
    · exact False.elim (actual_three_tail_boundary_impossible t m 5 14 d e f ht
        hcan he hf hce hcf hp hsource h514 (Or.inr (Or.inl ⟨rfl,rfl⟩)) hbinary)
    · exact False.elim (actual_three_tail_boundary_impossible t m 14 5 d e f ht
        hcan he hf hce hcf hp hsource h145 (Or.inr (Or.inr ⟨rfl,rfl⟩)) hbinary)
    · have hzeroFourteen :
          wordPrefix (columnSum f (2 * m + 11)) (m + 5) =
            ZeroGapAFull.zeroFourteen m := by
        simpa [ZeroGapASecond.join,ZeroGapAFull.zeroFourteen,List.replicate_succ] using h1414
      apply EvenPrefixWidth.first_hit_zeroFourteen_predecessor_width
        t (2 * m + 12) m f (by omega)
      · simpa only [hK] using hf
      · simpa only [hK] using hzeroFourteen
      · exact hfirst

end Direct196Overflow.AZeroOddBoundary

#print axioms Direct196Overflow.AZeroOddBoundary.nongrowth_tail55_zero_impossible
#print axioms Direct196Overflow.AZeroOddBoundary.actual_tail55_odd_boundary_impossible
#print axioms Direct196Overflow.AZeroOddBoundary.actual_three_tail_boundary_impossible
#print axioms Direct196Overflow.AZeroOddBoundary.actual_zero_follower_thirteen_width
