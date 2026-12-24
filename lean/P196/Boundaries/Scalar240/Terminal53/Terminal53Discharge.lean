import P196.Boundaries.Scalar240.Terminal53.Terminal53Profile

/-!
Discharge preparation using the exact pending OuterSecond53 statement.
The unavailable accepted classification is an ordinary explicit hypothesis
about these same rows; no axiom or unverified classification import is used.
The existing Forward53 list supplies the complete two-prefix.
Source-only candidate; canonical compilation, replay, and audit are pending.
-/
namespace W20ScalarT240.PrefixWindow45.Terminal53

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

private def terminalBoundaryCheck : Bool :=
  (forwardDomain 53).all fun Q =>
    decide ((Q.getD 1 0 = 10 ∨ Q.getD 1 0 = 14) →
      Q ∈ ([[12,10], [12,14]] : List (List Nat)))

private theorem checked_terminal_boundary : terminalBoundaryCheck = true := by
  decide +kernel

private theorem terminal_boundary_of_second_domain
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (hsecond : ∀ k : Fin 3,
      (rows.getD (53+80*k.val) []).getD 1 0 = 10 ∨
        (rows.getD (53+80*k.val) []).getD 1 0 = 14)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    (rows.getD (b+53) []).take 2 ∈
      ([[12,10], [12,14]] : List (List Nat)) := by
  have hF := (caps_offset_forward_profile width rows
    (caps_width_four width rows hc) hc b hb) 53 (by decide) (by decide)
  change (rows.getD (b+53) []).take 2 ∈ forwardDomain 53 at hF
  have hs : (rows.getD (b+53) []).getD 1 0 = 10 ∨
      (rows.getD (b+53) []).getD 1 0 = 14 := by
    rcases hb with rfl | rfl | rfl
    · simpa using hsecond (⟨0, by decide⟩ : Fin 3)
    · simpa using hsecond (⟨1, by decide⟩ : Fin 3)
    · simpa using hsecond (⟨2, by decide⟩ : Fin 3)
  have hp : ((rows.getD (b+53) []).take 2).getD 1 0 = 10 ∨
      ((rows.getD (b+53) []).take 2).getD 1 0 = 14 := by
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (show (1 : Nat) < 2 by decide)] using hs
  have h := List.all_eq_true.mp checked_terminal_boundary
    ((rows.getD (b+53) []).take 2) hF
  exact (of_decide_eq_true h) hp

/-- The exact second-domain premise discharges the terminal two-prefix
hypothesis for the SAME actual rows. It remains an explicit dependency here. -/
theorem caps_terminal_profile_of_second_domain
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (hsecond : ∀ k : Fin 3,
      (rows.getD (53+80*k.val) []).getD 1 0 = 10 ∨
        (rows.getD (53+80*k.val) []).getD 1 0 = 14)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    TerminalOffsetProfile rows b := by
  exact caps_offset_terminal_profile width rows hc b hb
    (terminal_boundary_of_second_domain width rows hc hsecond b hb)

/-- Odd actual third coefficient at phase51 follows from the same exact
second-domain premise. No claim about representative carries is used. -/
theorem caps_phase51_odd_of_second_domain
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (hsecond : ∀ k : Fin 3,
      (rows.getD (53+80*k.val) []).getD 1 0 = 10 ∨
        (rows.getD (53+80*k.val) []).getD 1 0 = 14)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    (rows.getD (b+51) []).getD 2 0 % 2 = 1 := by
  exact caps_phase51_third_odd_of_terminal width rows hc b hb
    (terminal_boundary_of_second_domain width rows hc hsecond b hb)

#print axioms caps_terminal_profile_of_second_domain
#print axioms caps_phase51_odd_of_second_domain
end W20ScalarT240.PrefixWindow45.Terminal53
