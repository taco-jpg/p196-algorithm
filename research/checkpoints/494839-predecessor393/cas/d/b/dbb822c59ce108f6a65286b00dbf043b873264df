import P196.W20ScalarT240.Terminal56SixTwelveFiveLowClosedAlgebra

namespace W20ScalarT240.Terminal56SixTwelveClosed
open Terminal76Boundary Terminal56SixTwelveFiveLowClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The SAME moving52 source cell, with its genuine low carry at cut5. -/
def incomingValue (w z f L : Nat) : Nat :=
  (z+(w+L)/10)%10+(w+(z+f)/10)%10

private theorem incoming_checked : ∀ k : Fin 2, ∀ z : Fin 19, ∀ f L : Fin 2,
    incomingValue (3+9*k.val) z.val f.val L.val=5 →
    z.val=2 ∨ z.val=11 := by
  decide +kernel

/-- The accepted two-value sixth52 cover is consumed without reproof. -/
theorem incoming_seventh_ports (w : Nat) (z : Fin 19) (f L : Fin 2)
    (hw : w=3 ∨ w=12)
    (image : incomingValue w z.val f.val L.val=5) :
    z.val=2 ∨ z.val=11 := by
  rcases hw with rfl | rfl
  · exact incoming_checked 0 z f L image
  · exact incoming_checked 1 z f L image

theorem incoming_high_digit_bound (z f : Nat)
    (hz : z=2 ∨ z=11) (hf : f≤1) : (z+f)%10≤3 := by
  have casesF : f=0 ∨ f=1 := by omega
  rcases hz with rfl | rfl <;> rcases casesF with rfl | rfl <;> decide

theorem moving_upper (lo hi : Nat) (hlo : lo<10) (hhi : hi≤3) :
    lo+hi≤12 := by omega

private theorem outgoing_checked : ∀ y : Fin 19, ∀ a b c : Fin 2,
    (y.val+a.val)/10=1 →
    ((early55 y a b).getD 6 0+c.val)/10=1 →
    13≤y.val := by
  decide +kernel

/-- The complementary high-cut source5 seventh-column gates require a
source53 seventh at least13; no future57 classifier is used. -/
theorem outgoing_seventh_lower (y : Fin 19) (a b c : Fin 2)
    (h53 : (y.val+a.val)/10=1)
    (h55 : ((early55 y a b).getD 6 0+c.val)/10=1) : 13≤y.val :=
  outgoing_checked y a b c h53 h55

#print axioms incoming_seventh_ports
#print axioms incoming_high_digit_bound
#print axioms moving_upper
#print axioms outgoing_seventh_lower

end W20ScalarT240.Terminal56SixTwelveClosed
