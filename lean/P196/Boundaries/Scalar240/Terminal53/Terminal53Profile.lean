import P196.Boundaries.Scalar240.Terminal53.Terminal53Finite
import P196.Boundaries.Scalar240.WidthBounds.WidthFour

/-!
Actual-row backward application of the Terminal53Finite certificate.
The terminal two-prefix restriction is an explicit hypothesis. Its derivation
from capsB belongs to the separate phase53 classification, not this module.
The same actual source, high suffix carry, and cropped target are retained.
Source-only candidate; canonical compilation, replay, and audit are pending.
-/
namespace W20ScalarT240.PrefixWindow45.Terminal53

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- All nine observed prefixes at one independently indexed original offset. -/
def TerminalOffsetProfile (rows : List (List Nat)) (b : Nat) : Prop :=
  ∀ s : Nat, 45 ≤ s → s ≤ 53 →
    (rows.getD (b+s) []).take (profileWidth s) ∈ terminalDomain s

/-- The same eight clock identities used by the private retained-width helper
in PrefixWindowEdges. No source-domain or transition enumeration is repeated. -/
private theorem terminal_profile_width_step (s : Nat)
    (hs0 : 45 ≤ s) (hs1 : s ≤ 52) :
    profileWidth (s+1) = profileWidth s - advance s := by
  have hs : s = 45 ∨ s = 46 ∨ s = 47 ∨ s = 48 ∨
      s = 49 ∨ s = 50 ∨ s = 51 ∨ s = 52 := by omega
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Backward induction from the SAME actual row b+53. The original cap
supplies each full retained tuple, including its actual high suffix carry.
No relation between the three unknown 80-step laps is assumed. -/
theorem caps_offset_terminal_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160)
    (hterminal : (rows.getD (b+53) []).take 2 ∈
      ([[12,10], [12,14]] : List (List Nat))) :
    TerminalOffsetProfile rows b := by
  have hw4 := caps_width_four width rows hc
  have hback : ∀ n : Nat, n ≤ 8 →
      (rows.getD (b+(53-n)) []).take (profileWidth (53-n)) ∈
        terminalDomain (53-n) := by
    intro n
    induction n with
    | zero =>
        intro hn
        change (rows.getD (b+53) []).take 2 ∈
          ([[12,10], [12,14]] : List (List Nat))
        exact hterminal
    | succ n ih =>
        intro hn
        let s : Nat := 52-n
        have hs0 : 45 ≤ s := by
          dsimp only [s]
          omega
        have hs1 : s ≤ 52 := by
          dsimp only [s]
          omega
        have hprev : 53-(n+1) = s := by
          dsimp only [s]
          omega
        have hnext : s+1 = 53-n := by
          dsimp only [s]
          omega
        have hZ :
            (rows.getD (b+(s+1)) []).take (profileWidth (s+1)) ∈
              terminalDomain (s+1) := by
          simpa only [hnext] using ih (by omega)
        have he := caps_retained_edge_mem width rows hw4 hc b hb s hs0 hs1
        rw [← terminal_profile_width_step s hs0 hs1] at he
        have hQ := terminal_previous s hs0 hs1 _ _ _ he hZ
        simpa only [hprev] using hQ
  intro s hs0 hs1
  have h := hback (53-s) (by omega)
  have heq : 53-(53-s) = s := by omega
  simpa only [heq] using h

private theorem terminal51_third_odd (Q : List Nat)
    (hQ : Q ∈ terminalDomain 51) :
    Q.getD 2 0 % 2 = 1 := by
  have hall : (terminalDomain 51).all
      (fun P => decide (P.getD 2 0 % 2 = 1)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall Q hQ)

/-- The seven imported phase51 tuples all have an odd third coefficient.
The terminal premise remains explicit; no actual phase53 classification is
asserted or assumed as an axiom. -/
theorem caps_phase51_third_odd_of_terminal
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160)
    (hterminal : (rows.getD (b+53) []).take 2 ∈
      ([[12,10], [12,14]] : List (List Nat))) :
    (rows.getD (b+51) []).getD 2 0 % 2 = 1 := by
  have hp := caps_offset_terminal_profile width rows hc b hb hterminal
  have hm := hp 51 (by decide) (by decide)
  change (rows.getD (b+51) []).take 3 ∈ terminalDomain 51 at hm
  have ho := terminal51_third_odd ((rows.getD (b+51) []).take 3) hm
  simpa only [List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt (show (2 : Nat) < 3 by decide)] using ho

#print axioms caps_offset_terminal_profile
#print axioms caps_phase51_third_odd_of_terminal
end W20ScalarT240.PrefixWindow45.Terminal53
