import P196.Dynamics.RepunitQuotients.PalindromicSources.Realizations
import P196.Dynamics.RepunitQuotients.PalindromicSources.Prefix

/-! Every guarded realization of the literal signed word has the actual
four-pair doubling prefix used by the symbolic predecessor obstruction. -/

namespace PaperX07PalindromicSources

open Agent120.Neutral LatticeBand PaperX07Renewal
open X07GuardBridge PaperX07Predecessors DecimalQuantitativeMass

theorem four_front (A : List Nat) (hl : 4 ≤ A.length) :
    ∃ a b c d tail, A = [a, b, c, d] ++ tail := by
  cases A with
  | nil => simp at hl
  | cons a A =>
    cases A with
    | nil => simp at hl
    | cons b A =>
      cases A with
      | nil => simp at hl
      | cons c A =>
        cases A with
        | nil => simp at hl
        | cons d A => exact ⟨a, b, c, d, A, rfl⟩

/-- The numeric low/high four-digit blocks recover the literal four signed pairs. -/
theorem outer_literal (A : List Nat) (hl : 4 ≤ A.length)
    (ha : ∀ a ∈ A, a < 10) :
    (outer A.length (val 10 A)).toList = (signedDifferences A).take 4 := by
  obtain ⟨a, b, c, d, tail, hfront⟩ := four_front A hl
  obtain ⟨w, x, y, z, rest, hrev⟩ := four_front A.reverse (by simpa using hl)
  have hback : A = rest.reverse ++ [z, y, x, w] := by
    have h := congrArg List.reverse hrev
    simpa using h
  have ha4 : a < 10 ∧ b < 10 ∧ c < 10 ∧ d < 10 := by
    have hb := ha
    rw [hfront] at hb
    exact ⟨hb a (by simp), hb b (by simp), hb c (by simp), hb d (by simp)⟩
  have hb4 : w < 10 ∧ x < 10 ∧ y < 10 ∧ z < 10 := by
    have hb : ∀ b ∈ A.reverse, b < 10 := fun b h => ha b (List.mem_reverse.mp h)
    rw [hrev] at hb
    exact ⟨hb w (by simp), hb x (by simp), hb y (by simp), hb z (by simp)⟩
  have hlow : val 10 A % 10000 = a + 10 * b + 100 * c + 1000 * d := by
    rw [hfront, val_append]
    simp only [val_cons, val_nil, Nat.mul_zero, Nat.add_zero,
      List.length_cons, List.length_nil, Nat.reduceAdd, show 10 ^ 4 = 10000 by decide]
    omega
  have hrlen : rest.reverse.length = A.length - 4 := by
    have h := congrArg List.length hback
    simp only [List.length_append, List.length_cons, List.length_nil] at h
    omega
  have hrest : ∀ d ∈ rest.reverse, d < 10 := by
    intro d hd
    apply ha d
    rw [hback]
    exact List.mem_append_left _ hd
  have hrestval : val 10 rest.reverse < 10 ^ (A.length - 4) := by
    have h := comp_value rest.reverse hrest
    rw [hrlen] at h
    omega
  have hv : val 10 A = val 10 rest.reverse + 10 ^ (A.length - 4) * val 10 [z, y, x, w] := by
    calc
      _ = val 10 (rest.reverse ++ [z, y, x, w]) := congrArg (val 10) hback
      _ = _ := by rw [val_append, hrlen]
  have hhigh : val 10 A / 10 ^ (A.length - 4) = z + 10 * y + 100 * x + 1000 * w := by
    rw [hv, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt hrestval, Nat.zero_add]
    simp only [val_cons, val_nil, Nat.mul_zero, Nat.add_zero]
    omega
  have hd : (signedDifferences A).take 4 =
      [(a : Int) - w, (b : Int) - x, (c : Int) - y, (d : Int) - z] := by
    unfold signedDifferences
    rw [hrev, hfront]
    rfl
  rw [hd]
  unfold outer
  rw [hlow, hhigh]
  simp only [Prefix.toList, ofBlocks, Int.natCast_add, Int.natCast_mul]
  simp only [List.cons.injEq]
  exact ⟨by omega, by omega, by omega, by omega, True.intro⟩

theorem signed_word_prefix (counts : List Nat) (hne : counts ≠ []) :
    (signedWord counts).take 4 = doubling.toList := by
  cases counts with
  | nil => contradiction
  | cons a cs => rfl

theorem realization_exits_guard (counts A : List Nat) (hne : counts ≠ [])
    (hpal : counts.reverse = counts) (ha : ∀ a ∈ A, a < 10)
    (hd : signedDifferences A = signedWord counts)
    (hg : Guarded (width counts) (10 ^ width counts - val 10 A)) :
    10 ^ width counts < quotientStep (10 ^ width counts - val 10 A) := by
  have h := source_exits_guard counts hne hpal
  rw [← realization_first_sum counts A hne hpal ha hd,
    ← decimal_step_eq, guarded_step _ _ hg] at h
  exact Nat.lt_of_mul_lt_mul_left h

theorem realization_quotient_length (counts A : List Nat) (hne : counts ≠ [])
    (hpal : counts.reverse = counts) (ha : ∀ a ∈ A, a < 10)
    (hd : signedDifferences A = signedWord counts)
    (hg : Guarded (width counts) (10 ^ width counts - val 10 A)) :
    decimalLength (10 ^ width counts - val 10 A) = width counts :=
  PaperX07Rigidity.exit_full_width _ _ hg
    (Nat.le_of_lt (realization_exits_guard counts A hne hpal ha hd hg))

theorem repunit_times_successor (H : Nat) (hH : 0 < H) :
    (H - 1) * (H + 1) + 1 = H * H := by
  have h := congrArg (fun x => x * (H + 1)) (Nat.sub_add_cancel (show 1 ≤ H by omega))
  change (H - 1 + 1) * (H + 1) = H * (H + 1) at h
  rw [Nat.add_mul, Nat.one_mul] at h
  have hr : H * (H + 1) = H * H + H := by rw [Nat.mul_add, Nat.mul_one]
  rw [hr] at h
  omega

theorem realization_positive_difference (counts A : List Nat) (hne : counts ≠ [])
    (hpal : counts.reverse = counts) (ha : ∀ a ∈ A, a < 10)
    (hd : signedDifferences A = signedWord counts)
    (hg : Guarded (width counts) (10 ^ width counts - val 10 A)) :
    val 10 A < paddedReverse (width counts) (val 10 A) := by
  have hm := realization_quotient_length counts A hne hpal ha hd hg
  have hc := comp_value A ha
  rw [realization_length counts A hpal hd] at hc
  have hp : 0 < 10 ^ width counts := Nat.pow_pos (by decide)
  have hov := source_exit_bound counts hne hpal
  rw [← realization_first_sum counts A hne hpal ha hd,
    ← decimal_step_eq, guarded_step _ _ hg] at hov
  have hpow : 10 ^ (2 * width counts) = 10 ^ width counts * 10 ^ width counts := by
    rw [show 2 * width counts = width counts + width counts by omega, Nat.pow_add]
  rw [hpow] at hov
  have hstrict : 10 ^ width counts + 1 < quotientStep (10 ^ width counts - val 10 A) := by
    by_cases h : 10 ^ width counts + 1 < quotientStep (10 ^ width counts - val 10 A)
    · exact h
    · have hmul := Nat.mul_le_mul_left (10 ^ width counts - 1) (show
        quotientStep (10 ^ width counts - val 10 A) ≤ 10 ^ width counts + 1 by omega)
      have he := repunit_times_successor (10 ^ width counts) hp
      omega
  unfold quotientStep at hstrict
  rw [hm, show 10 ^ width counts - (10 ^ width counts - val 10 A) = val 10 A by omega] at hstrict
  omega

theorem realization_prefix (counts A : List Nat) (hne : counts ≠ [])
    (hpal : counts.reverse = counts) (ha : ∀ a ∈ A, a < 10)
    (hd : signedDifferences A = signedWord counts)
    (hg : Guarded (width counts) (10 ^ width counts - val 10 A)) :
    prefixOf (10 ^ width counts - val 10 A) = doubling := by
  have hl := realization_length counts A hpal hd
  have hw := width_ge counts hne
  have hc := comp_value A ha
  rw [hl] at hc
  have hm := realization_quotient_length counts A hne hpal ha hd hg
  have he : complementOf (10 ^ width counts - val 10 A) = val 10 A := by
    unfold complementOf
    rw [hm]
    omega
  have hp := outer_literal A (by omega) ha
  rw [hl, hd, signed_word_prefix counts hne] at hp
  unfold prefixOf
  rw [hm, he]
  cases hh : outer (width counts) (val 10 A) with
  | mk a b c d =>
    rw [hh] at hp
    simp only [Prefix.toList, doubling, List.cons.injEq] at hp
    rcases hp with ⟨rfl, rfl, rfl, rfl, _⟩
    rfl

#print axioms outer_literal
#print axioms realization_exits_guard
#print axioms realization_quotient_length
#print axioms realization_positive_difference
#print axioms realization_prefix

end PaperX07PalindromicSources
