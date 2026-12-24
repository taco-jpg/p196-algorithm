import P196.UniformCapLeftTailDynamics.Phase227ClosingWidth
import P196.UniformCapLeftTailDynamics.ClosingFamilyWidthSix

/-! Combine the symbolic small-prefix obstruction with the complete
width-six root-family exclusion. Width counts the actual free cap cells,
not the two attached uniform collar cells. No returning cap is constructed. -/
namespace UniformCapLeftTailDynamics
open N76UniformCapGluing N76UniformCapAccounting

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

/-- This actual root/opening triple branch requires at least seven free
cap coefficients, using the same closing prefix and the genuine return. -/
theorem returning_left_closing_width_ge_seven
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 P1 : List Nat)
    (hs0 : Q 0=P0++[6,6,2]) (hs1 : Q 1=P1++[6,12,8]) :
    7≤(Q 0).length := by
  have h6 := returning_left_closing_width_ge_six Q h P0 P1 hs0 hs1
  have hn : (Q 0).length≠6 := by
    intro hw
    obtain ⟨_,T,_,hroot,_,_,_⟩ :=
      returning_left_closing_prefix_ports Q h P0 P1 hs0 hs1
    exact returning_left_no_width_six_closing_suffix Q h hw T hroot
  omega

theorem checked_left_closing_width_ge_seven
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P0 P1 : List Nat)
    (hs0 : rowFn rows 0=P0++[6,6,2])
    (hs1 : rowFn rows 1=P1++[6,12,8]) :
    7≤(rowFn rows 0).length := by
  exact returning_left_closing_width_ge_seven (rowFn rows)
    (returning_left_of_checked 0 rows h) P0 P1 hs0 hs1

#print axioms returning_left_closing_width_ge_seven
#print axioms checked_left_closing_width_ge_seven
end UniformCapLeftTailDynamics
