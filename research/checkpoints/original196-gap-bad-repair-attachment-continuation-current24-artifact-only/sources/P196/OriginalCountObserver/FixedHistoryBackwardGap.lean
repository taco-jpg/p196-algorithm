import P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart02

/-!
Every fixed full-value mod-eleven history language has a missing
same-depth predecessor. This rules out backward saturation of the whole
history language. It does not rule out a selector tied to the literal seed
or a paired full-signature lifting property, and supplies no safety claim.
-/
namespace P196.OriginalCountObserver.FixedHistoryBackwardGap

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard (V)
open Agent107.FoldedTransducer.FirstCountFourModEleven
open P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine

set_option autoImplicit false
set_option Elab.async false

private theorem ready_value_positive (w : Word) (hw : Ready w) :
    0 < V w := by
  have ha := ready_admissible hw
  have hs : columns w 0 = columns w (width w - 1) := by
    simpa only [Nat.sub_zero] using ha.2.2.2.1 0 ha.1
  have hlead : 0 < columns w (width w - 1) := by
    have hh := ha.2.1
    omega
  exact value_positive (columns w) (width w) ha.1 hlead

private theorem reverse_positive (n : Nat) (hn : 0 < n) :
    0 < Lychrel196.reverse10 n := by
  obtain ⟨d, L, hL, hd, hlead, hv⟩ := canonical_exists n hn
  rw [← hv, reverse10_value d L hd (Or.inr hlead)]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL)
  subst L
  rw [value_shift]
  have hh : 0 < reflected d k.succ 0 := by
    simpa [reflected] using hlead
  omega

private theorem ready_value_step_strict (w : Word) (hw : Ready w) :
    V w < V (stepWord w) := by
  rw [P196.OriginalArithmeticGuard.value_stepWord w hw]
  change V w < V w + Lychrel196.reverse10 (V w)
  have hp := reverse_positive (V w) (ready_value_positive w hw)
  omega

private theorem no_ready_backward_surjection
    (P : Word → Prop) (hne : ∃ w, P w)
    (hready : ∀ w, P w → Ready w) :
    ¬ (∀ w, P w → ∃ p, P p ∧ stepWord p = w) := by
  intro hback
  have hempty : ∀ m : Nat, ∀ w : Word, V w = m → P w → False := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
        intro w hvalue hw
        obtain ⟨p, hp, hstep⟩ := hback w hw
        have hlt := ready_value_step_strict p (hready p hp)
        rw [hstep, hvalue] at hlt
        exact ih (V p) hlt p rfl hp
  obtain ⟨w, hw⟩ := hne
  exact hempty (V w) w rfl hw

private theorem history_strict_at_depth (n : Nat) :
    ∃ w, ModElevenHistory n w ∧ ¬ ModElevenHistory (n + 1) w := by
  have hbase : ModElevenReady (⟨[1], none⟩ : Word) := by
    decide
  have hne : ∃ w, ModElevenHistory n w := by
    induction n with
    | zero => exact ⟨⟨[1], none⟩, hbase⟩
    | succ n ih =>
        obtain ⟨w, hw⟩ := ih
        exact ⟨stepWord w, w, history_ready n w hw, rfl, hw⟩
  classical
  apply Classical.byContradiction
  intro hnone
  apply no_ready_backward_surjection (ModElevenHistory n) hne
    (fun w hw => (history_ready n w hw).1)
  intro w hw
  have hnext : ModElevenHistory (n + 1) w := by
    apply Classical.byContradiction
    intro hnext
    exact hnone ⟨w, hw, hnext⟩
  obtain ⟨p, _, hstep, hp⟩ := hnext
  exact ⟨p, hp, hstep⟩

/-- At every fixed depth, including ten, the full history language contains
a word with no SAME-depth predecessor under the original stepWord.
The word is not asserted to be on the literal196 orbit or to share a
selected observer signature. No concrete trajectory is recomputed. -/
theorem fixed_depth_missing_parent (n : Nat) :
    ∃ w : Word, ModElevenHistory n w ∧
      ∀ p : Word, ModElevenHistory n p → stepWord p ≠ w := by
  obtain ⟨w, hw, hnext⟩ := history_strict_at_depth n
  refine ⟨w, hw, ?_⟩
  intro p hp hstep
  exact hnext ⟨p, history_ready n p hp, hstep, hp⟩

#print axioms fixed_depth_missing_parent

end P196.OriginalCountObserver.FixedHistoryBackwardGap
