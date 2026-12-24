import P196.Boundaries.Scalar240.OuterColumns.OuterSecond53
import P196.Boundaries.Scalar240.Terminal53.Terminal53Discharge

/-!
Original-cap consumers of the accepted phase53 second-domain theorem.
The same-row boundary conversion and backward profile are imported unchanged.
No terminal-prefix, second-domain, or frozen-mask premise is added.
-/
namespace W20ScalarT240.PrefixWindow45.Terminal53Caps

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

private theorem actual_second_domain
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true) :
    ∀ k : Fin 3,
      (rows.getD (53+80*k.val) []).getD 1 0 = 10 ∨
        (rows.getD (53+80*k.val) []).getD 1 0 = 14 := by
  have hw4 := caps_width_four width rows hc
  have hw2 : 2 ≤ width := by omega
  exact W20ScalarT240.OuterSecond53.caps_second_domain width rows hw2 hc

/-- The full retained profile follows for every original accepted cap
at each independently indexed offset. -/
theorem caps_offset_terminal_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    Terminal53.TerminalOffsetProfile rows b := by
  exact Terminal53.caps_terminal_profile_of_second_domain width rows hc
    (actual_second_domain width rows hc) b hb

/-- The actual third coefficient at each phase51 row is odd. -/
theorem caps_phase51_third_odd
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    (rows.getD (b+51) []).getD 2 0 % 2 = 1 := by
  exact Terminal53.caps_phase51_odd_of_second_domain width rows hc
    (actual_second_domain width rows hc) b hb

#print axioms caps_offset_terminal_profile
#print axioms caps_phase51_third_odd
end W20ScalarT240.PrefixWindow45.Terminal53Caps
