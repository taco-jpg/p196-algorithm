import P196.Direct196Nongrowth.LocalGrammar

/-! A complete overflowing source whose actual successor satisfies the
small-output grammar has a single initial nine followed by a high column.
The interior of the original word is arbitrary. -/

namespace Direct196Nongrowth

set_option Elab.async false
set_option maxHeartbeats 2000000

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns PaperBandBudgets

/-- The source of an overflowing edge into the exact small-output grammar
begins with nine followed by a coefficient at least ten. The proof follows
its actual maximal initial nine-run and both physical carry streams. -/
theorem overflow_before_small_grammar_prefix (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hgrammar : LocalSmallGrammar (nextColumns q L) (L + 1)) :
    1 < L ∧ q 0 = 9 ∧ 10 ≤ q 1 := by
  have houter := next_overflow_zero q L ha hg
  have hbound := ha.2.2.1 0 ha.1
  have hgrammarHead := hgrammar.1
  have hhead : q 0 = 9 := by
    rw [houter] at hgrammarHead
    omega
  have hnextHead : nextColumns q L 0 = 10 := by
    rw [houter, hhead] <;> decide
  obtain ⟨a, b, hr, ha0, h0b⟩ := maximal_run_exists q L 9 0 ha.1 hhead
  have haeq : a = 0 := by omega
  subst a
  have hbpos := hr.1
  have hbL := hr.2.1
  have hlow : carry q b = 0 := by
    have h := band_carry q L 0 b 9 ha hbpos hbL hr.2.2.1 b hbpos (Nat.le_refl b)
    rw [show carry q 0 = 0 from rfl,
      (run_nine_arithmetic 0 (by decide)).1] at h
    exact h
  have hbLt : b < L := by
    apply Classical.byContradiction
    intro hn
    have he : b = L := by omega
    have hz : carry q L = 0 := by simpa only [he] using hlow
    omega
  have hmirror : Band q (L - b) L 9 := by
    simpa only [Nat.sub_zero] using band_mirror q L 0 b 9 ha hbL hr.2.2.1
  have hhigh : carry q (L - b) = 1 := by
    have h := band_carry q L (L - b) L 9 ha (by omega) (Nat.le_refl L)
      hmirror L (by omega) (Nat.le_refl L)
    have hbit := carry_bounded q L ha.2.2.1 (L - b) (by omega)
    rw [(run_nine_arithmetic (carry q (L - b)) hbit).1, hg] at h
    exact h.symm
  have hnon : q b ≠ 9 := hr.2.2.2.2.resolve_left (by omega)
  have hreset := carry_reset q L (q b) (L - 1 - b) ha (by omega)
    (ha.2.2.2.1 b hbLt).symm hnon
  rw [show L - 1 - b + 1 = L - b by omega, hhigh] at hreset
  have hsourceHigh : 10 ≤ q b := by
    unfold kap at hreset
    split at hreset <;> omega
  have hsourceBound := ha.2.2.1 b hbLt
  have hlastNine : q (b - 1) = 9 := hr.2.2.1 (b - 1) (by omega) (by omega)
  have hnextLow : nextColumns q L b ≤ 8 := by
    rw [next_overflow_pos q L b ha hg hbpos hbLt, hlow, hlastNine, hhigh]
    omega
  have hnextNines : Band (nextColumns q L) 1 b 9 := by
    have h := nine_run_overflow q L 0 b ha hbpos hbL hr.2.2.1 hg
    rw [hhigh] at h
    change Band (nextColumns q L) 1 b 9 at h
    exact h
  have hbOne : b = 1 := by
    apply Classical.byContradiction
    intro hn
    have hbTwo : 2 ≤ b := by omega
    have hmiddle : nextColumns q L (b - 1) = 9 :=
      hnextNines (b - 1) (by omega) (by omega)
    have hleft : 9 ≤ nextColumns q L (b - 1 - 1) := by
      by_cases hz : b - 1 - 1 = 0
      · rw [hz, hnextHead] <;> decide
      · have hv := hnextNines (b - 1 - 1) (by omega) (by omega)
        omega
    have hlocal := hgrammar.2.2 (b - 1) (by omega) (by omega) hmiddle
    rw [show b - 1 + 1 = b by omega] at hlocal
    rcases hlocal with hzero | hlarge
    · omega
    · omega
  refine ⟨by omega, hhead, ?_⟩
  simpa only [hbOne] using hsourceHigh

#print axioms Direct196Nongrowth.overflow_before_small_grammar_prefix

end Direct196Nongrowth
