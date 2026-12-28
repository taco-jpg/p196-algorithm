import FutureNineFrame

namespace P196.Research.FutureNineFirstExit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.FutureNineFrame
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

theorem frame_interval_or_first_exit
    (q : Nat → Nat) (L i n : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (hEnd : i + n < L) (hFrame : Frame q L i) :
    (Frame q L (i + n) ∧ ∀ k, k ≤ n → q (i + k) = 9) ∨
    (∃ k, 1 ≤ k ∧ k ≤ n ∧ (∀ r, r < k → q (i + r) = 9) ∧
      (q (i + k) = 14 ∨ q (i + k) = 15 ∨ q (i + k) = 16)) := by
  revert hEnd
  induction n with
  | zero =>
    intro hEnd
    refine Or.inl ⟨?_, ?_⟩
    · simpa only [Nat.add_zero] using hFrame
    · intro k hk
      have hk0 : k = 0 := by omega
      subst k
      simpa only [Nat.add_zero] using hFrame.1
  | succ n ih =>
    intro hEnd
    rcases ih (by omega) with ⟨hCurrent, hPrefix⟩ | hExit
    · have step := frame_next_support_and_nine_preservation q L (i + n)
        hq hB (by omega) hg hB0 hC0 hsmall hCurrent
      have support : q (i + (n + 1)) = 9 ∨ q (i + (n + 1)) = 14 ∨
          q (i + (n + 1)) = 15 ∨ q (i + (n + 1)) = 16 := by
        simpa only [Nat.add_assoc] using step.1
      by_cases hNine : q (i + (n + 1)) = 9
      · refine Or.inl ⟨?_, ?_⟩
        · have hn : q ((i + n) + 1) = 9 := by
            simpa only [Nat.add_assoc] using hNine
          simpa only [Nat.add_assoc] using step.2 hn
        · intro k hk
          by_cases hkn : k ≤ n
          · exact hPrefix k hkn
          · have heq : k = n + 1 := by omega
            subst k
            exact hNine
      · have values : q (i + (n + 1)) = 14 ∨
            q (i + (n + 1)) = 15 ∨ q (i + (n + 1)) = 16 := by
          rcases support with h | h | h | h
          · exact False.elim (hNine h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        refine Or.inr ⟨n + 1, by omega, by omega, ?_, values⟩
        intro r hr
        exact hPrefix r (by omega)
    · rcases hExit with ⟨k, hk1, hkn, hPrefix, hValues⟩
      exact Or.inr ⟨k, hk1, by omega, hPrefix, hValues⟩

theorem frame_at_last_column_impossible
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hL : 0 < L) :
    ¬ Frame q L (L - 1) := by
  intro hFrame
  have hLast : q (L - 1) = 9 := hFrame.1
  have hHigh : carry q (L - (L - 1)) = 1 := hFrame.2.2.1
  have hMirror := hq.2.2.2.1 0 hL
  have hZero : q 0 = 9 := by
    calc
      q 0 = q (L - 1) := by simpa only [Nat.sub_zero] using hMirror
      _ = 9 := hLast
  have hc0 : carry q 0 = 0 := rfl
  have hc1 : carry q 1 = 0 := by
    change (q 0 + carry q 0) / 10 = 0
    rw [hZero, hc0]
  have hind : L - (L - 1) = 1 := by omega
  rw [hind, hc1] at hHigh
  omega

theorem actual_frame_has_first_exit
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hi : i < L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (hFrame : Frame q L i) :
    ∃ j, i < j ∧ j < L ∧ (∀ k, i ≤ k → k < j → q k = 9) ∧
      (q j = 14 ∨ q j = 15 ∨ q j = 16) := by
  have hEnd : i + (L - 1 - i) < L := by omega
  rcases frame_interval_or_first_exit q L i (L - 1 - i)
      hq hB hg hB0 hC0 hsmall hEnd hFrame with ⟨hLast, _⟩ | hExit
  · have heq : i + (L - 1 - i) = L - 1 := by omega
    rw [heq] at hLast
    exact False.elim (frame_at_last_column_impossible q L hq (by omega) hLast)
  · rcases hExit with ⟨k, hk1, hkEnd, hPrefix, hValues⟩
    refine ⟨i + k, by omega, by omega, ?_, hValues⟩
    intro j hij hj
    have hIndex : i + (j - i) = j := by omega
    have hBefore : j - i < k := by omega
    simpa only [hIndex] using hPrefix (j - i) hBefore

theorem selected_history_has_first_exit
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hL : 26 ≤ L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (h20 : q 20 = 12) (h21 : q 21 = 10) (h22 : q 22 = 17)
    (h23 : q 23 = 1) (h24 : q 24 = 9) (h25 : q 25 = 9) :
    27 ≤ L ∧ ∃ j, 25 < j ∧ j < L ∧ (∀ k, 25 ≤ k → k < j → q k = 9) ∧
      (q j = 14 ∨ q j = 15 ∨ q j = 16) := by
  have hFrame := frame25_from_selected_history q L hq hB hL hg hB0 hC0 hsmall
    h20 h21 h22 h23 h24 h25
  obtain ⟨j, h25j, hjL, hPrefix, hValues⟩ :=
    actual_frame_has_first_exit q L 25 hq hB (by omega) hg hB0 hC0 hsmall hFrame
  exact ⟨by omega, j, h25j, hjL, hPrefix, hValues⟩

#print axioms frame_interval_or_first_exit
#print axioms frame_at_last_column_impossible
#print axioms actual_frame_has_first_exit
#print axioms selected_history_has_first_exit
end P196.Research.FutureNineFirstExit
