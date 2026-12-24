import P196.N228ClosingPrefix173SixthCoupled.First228
import P196.N228ClosingPrefix173SixthSix.ShortWidth

namespace N228ClosingPrefix173SixthCoupled
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N228ClosingPrefix173 N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000

private theorem terminal_included (w x y : Nat) (h : N228ClosingPrefix173SixthSix.TerminalAllowed w x y) :
    Allowed w x y := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide

/-- Six physical cells use their actual border; longer words use the seven-cell proof. -/
theorem literal_closing_prefix1736_sixth_all_widths
    (P Z T : List Nat) (w x y : Nat)
    (hw : w=0 ∨ w=1 ∨ w=2 ∨ w=10 ∨ w=11)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::3::6::w::x::y::T)) :
    Allowed w x y := by
  cases T with
  | nil =>
    exact terminal_included w x y
      (N228ClosingPrefix173SixthSix.literal_closing_prefix1736_width_six P Z w x y hw h74 h75)
  | cons t T =>
    exact literal_closing_prefix1736_sixth P Z (t::T) w x y hw h74 h75 (by simp)

/-- Each original root satisfies the535-tuple relation without a width premise. -/
theorem first228_prefix1736_sixth_all_widths (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (w x y : Nat) (T : List Nat)
    (hroot : Q (76*k.val)=[17,3,6,w,x,y]++T)
    (hw : w=0 ∨ w=1 ∨ w=2 ∨ w=10 ∨ w=11) :
    Allowed w x y := by
  obtain ⟨P,Z,h74,h75⟩ := sixth_six_actual_pair Q h k
  rw [hroot] at h75
  exact literal_closing_prefix1736_sixth_all_widths P Z T w x y hw h74 h75

#print axioms literal_closing_prefix1736_sixth_all_widths
#print axioms first228_prefix1736_sixth_all_widths
end N228ClosingPrefix173SixthCoupled
