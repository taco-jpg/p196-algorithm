import P196.Direct196Overflow.ZeroGap196

/-! Exact ordinary values of the complete B branch. This draft uses the
public ZeroGapBWhole.prefix_value export. No prefix-only word is treated
as a complete word, and no arbitrary predecessor is assumed. -/
namespace Direct196Overflow.ZeroGapBValue

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection

set_option Elab.async false

def wordValue (w : List Nat) : Nat :=
  value (fun i => w.getD i 0) w.length

theorem wordValue_cons (a : Nat) (w : List Nat) :
    wordValue (a :: w) = a + 10 * wordValue w := by
  unfold wordValue
  rw [List.length_cons, value_shift] <;> rfl

theorem zero_prefix (m : Nat) (w : List Nat) :
    wordValue (List.replicate m 0 ++ w) = 10 ^ m * wordValue w := by
  induction m with
  | zero =>
      simp only [List.replicate_zero, List.nil_append, Nat.pow_zero, Nat.one_mul]
  | succ m ih =>
      rw [List.replicate_succ, List.cons_append, wordValue_cons, ih, Nat.pow_succ]
      simp only [Nat.zero_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem nine_prefix (m : Nat) (w : List Nat) :
    wordValue (List.replicate m 9 ++ w) + 1 =
      10 ^ m * (wordValue w + 1) := by
  induction m with
  | zero =>
      simp only [List.replicate_zero, List.nil_append, Nat.pow_zero, Nat.one_mul]
  | succ m ih =>
      rw [List.replicate_succ, List.cons_append, wordValue_cons, Nat.pow_succ]
      calc
        9 + 10 * wordValue (List.replicate m 9 ++ w) + 1 =
            10 * (wordValue (List.replicate m 9 ++ w) + 1) := by omega
        _ = 10 * (10 ^ m * (wordValue w + 1)) := by rw [ih]
        _ = (10 ^ m * 10) * (wordValue w + 1) := by
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

private theorem shifted_power (m : Nat) :
    10 ^ (m + 2) = 100 * 10 ^ m := by
  rw [Nat.pow_add]
  change 10 ^ m * 100 = 100 * 10 ^ m
  exact Nat.mul_comm _ _

private theorem source_wordValue (m : Nat) :
    wordValue (ZeroGapB.source m) = 66 * 10 ^ (m + 2) + 55 := by
  have hrun := nine_prefix m [15,5]
  change wordValue (List.replicate m 9 ++ [15,5]) + 1 = 10 ^ m * 66 at hrun
  change wordValue (5 :: 15 :: (List.replicate m 9 ++ [15,5])) =
    66 * 10 ^ (m + 2) + 55
  rw [wordValue_cons, wordValue_cons, shifted_power]
  omega

private theorem target_wordValue (m : Nat) :
    wordValue (ZeroGapB.target m 11) = 121 * (10 ^ (m + 2) + 1) := by
  change wordValue (11 :: 11 :: (List.replicate m 0 ++ [11,11])) =
    121 * (10 ^ (m + 2) + 1)
  rw [wordValue_cons, wordValue_cons, zero_prefix, shifted_power]
  change 11 + 10 * (11 + 10 * (10 ^ m * 121)) =
    121 * (100 * 10 ^ m + 1)
  omega

theorem source_value (q : Nat → Nat) (m : Nat)
    (hp : wordPrefix q (m + 4) = ZeroGapB.source m) :
    value q (m + 4) = 66 * 10 ^ (m + 2) + 55 := by
  have hlen : (ZeroGapB.source m).length = m + 4 := by
    simp only [ZeroGapB.source, List.length_cons, List.length_append,
      List.length_replicate, List.length_nil] <;> omega
  calc
    value q (m + 4) =
        value (fun i => (ZeroGapB.source m).getD i 0) (m + 4) :=
      value_congr q (fun i => (ZeroGapB.source m).getD i 0) (m + 4)
        (fun i hi => ZeroGapBWhole.prefix_value q (m + 4)
          (ZeroGapB.source m) hp i hi)
    _ = wordValue (ZeroGapB.source m) := by
      unfold wordValue
      rw [hlen]
    _ = 66 * 10 ^ (m + 2) + 55 := source_wordValue m

theorem target_value (q : Nat → Nat) (m : Nat)
    (hp : wordPrefix q (m + 4) = ZeroGapB.target m 11) :
    value q (m + 4) = 121 * (10 ^ (m + 2) + 1) := by
  have hlen : (ZeroGapB.target m 11).length = m + 4 := by
    simp only [ZeroGapB.target, List.length_cons, List.length_append,
      List.length_replicate, List.length_nil] <;> omega
  calc
    value q (m + 4) =
        value (fun i => (ZeroGapB.target m 11).getD i 0) (m + 4) :=
      value_congr q (fun i => (ZeroGapB.target m 11).getD i 0) (m + 4)
        (fun i hi => ZeroGapBWhole.prefix_value q (m + 4)
          (ZeroGapB.target m 11) hp i hi)
    _ = wordValue (ZeroGapB.target m 11) := by
      unfold wordValue
      rw [hlen]
    _ = 121 * (10 ^ (m + 2) + 1) := target_wordValue m

/-- Complete B at positive actual196 time gives this explicit even-gap
ordinary family, with the two equalities at their actual orbit times. -/
theorem actual196_full_values (t m : Nat) (d : Nat → Nat)
    (ht : 0 < t)
    (hcan : Canonical (orbit 196 t) d (m + 4))
    (hp : wordPrefix (columnSum d (m + 4)) (m + 4) = ZeroGapB.target m 11) :
    m % 2 = 0 ∧
    orbit 196 t = 66 * 10 ^ (m + 2) + 55 ∧
    orbit 196 (t + 1) = 121 * (10 ^ (m + 2) + 1) := by
  obtain ⟨_,e,hprev,_,hsource,hwidth⟩ :=
    ZeroGap196.previous_B_prefix t (m + 4) m 11 d ht hcan
      (Or.inr rfl) (Nat.le_refl _) hp
  have heven : m % 2 = 0 := by
    rcases hwidth with hfull | hwide
    · exact hfull.2
    · omega
  have hpreviousStep := step_eq_word_value (orbit 196 (t - 1)) e
    (columnSum e (m + 4)) (m + 4) hprev (fun _ _ => rfl)
  change orbit 196 ((t - 1) + 1) =
    value (columnSum e (m + 4)) (m + 4) at hpreviousStep
  have htime : (t - 1) + 1 = t := by omega
  rw [htime] at hpreviousStep
  have hnext := step_eq_word_value (orbit 196 t) d
    (columnSum d (m + 4)) (m + 4) hcan (fun _ _ => rfl)
  change orbit 196 (t + 1) =
    value (columnSum d (m + 4)) (m + 4) at hnext
  exact ⟨heven,
    hpreviousStep.trans (source_value (columnSum e (m + 4)) m hsource),
    hnext.trans (target_value (columnSum d (m + 4)) m hp)⟩

#print axioms wordValue_cons
#print axioms zero_prefix
#print axioms nine_prefix
#print axioms source_value
#print axioms target_value
#print axioms actual196_full_values

end Direct196Overflow.ZeroGapBValue
