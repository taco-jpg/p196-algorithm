import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal73TwelveEightFourteenClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem fifth_four (c : Fin 2) (w y a : Nat) (hw : w=4 ∨ w=13) :
    (step 72 [7,13,8+9*c.val,w,4,y] a).getD 4 0=
      y%10+(4+(y+a)/10)%10 := by
  have cb := c.isLt
  have hc : c.val=0 ∨ c.val=1 := by omega
  rcases hc with hc | hc <;> rcases hw with hw | hw <;>
    rw [hc,hw] <;> rfl

theorem fifth_thirteen (c : Fin 2) (w y a : Nat) (hw : w=4 ∨ w=13) :
    (step 72 [7,13,8+9*c.val,w,13,y] a).getD 4 0=
      (y+1)%10+(13+(y+a)/10)%10 := by
  have cb := c.isLt
  have hc : c.val=0 ∨ c.val=1 := by omega
  rcases hc with hc | hc <;> rcases hw with hw | hw <;>
    rw [hc,hw] <;> rfl

/-- The sixth cell and its carry belong to the same phase72 row. -/
theorem fifth_fourteen_inverse (c : Fin 2) (w x y : Fin 19) (a : Fin 2)
    (hw : w.val=4 ∨ w.val=13) (hx : x.val=4 ∨ x.val=13)
    (image : (step 72 [7,13,8+9*c.val,w.val,x.val,y.val] a.val).getD 4 0=14) :
    x.val=4 ∧ y.val=9 ∧ a.val=1 := by
  have yb := y.isLt
  have ab := a.isLt
  have quotient : (y.val+a.val)/10=0 ∨ (y.val+a.val)/10=1 := by omega
  rcases hx with h4 | h13
  · rw [h4,fifth_four c w.val y.val a.val hw] at image
    rcases quotient with h0 | h1
    · rw [h0] at image
      change y.val%10+4=14 at image
      omega
    · rw [h1] at image
      change y.val%10+5=14 at image
      exact ⟨h4,by omega,by omega⟩
  · rw [h13,fifth_thirteen c w.val y.val a.val hw] at image
    rcases quotient with h0 | h1
    · rw [h0] at image
      change (y.val+1)%10+3=14 at image
      omega
    · rw [h1] at image
      change (y.val+1)%10+4=14 at image
      omega

theorem low_four_nine (c : Fin 2) (w l : Nat)
    (hw : w=4 ∨ w=13) (hl : l≤1) :
    (norm [7,13,8+9*c.val,w,4,9] l).2=0 := by
  have cb := c.isLt
  have hc : c.val=0 ∨ c.val=1 := by omega
  have inlet : l=0 ∨ l=1 := by omega
  rcases hc with hc | hc <;> rcases hw with hw | hw <;>
    rcases inlet with inlet | inlet <;> rw [hc,hw,inlet] <;> rfl

/-- The actual width-five exit uses the original lap's scalar exterior. -/
theorem physical_last (base q0 q1 q2 q3 x : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    ((rawWindow 5 (base+72) [q0,q1,q2,q3,x]).drop 1).getD 4 0=
      scalarDigit (base+72)+(x+scalarCarry (base+72))%10 := by
  rcases hb with rfl | rfl | rfl <;> rfl

theorem physical_last_not_fourteen (base q0 q1 q2 q3 x : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hx : x=4 ∨ x=13) :
    ((rawWindow 5 (base+72) [q0,q1,q2,q3,x]).drop 1).getD 4 0≠14 := by
  rw [physical_last base q0 q1 q2 q3 x hb]
  rcases hb with rfl | rfl | rfl <;> rcases hx with rfl | rfl <;> decide

#print axioms fifth_four
#print axioms fifth_thirteen
#print axioms fifth_fourteen_inverse
#print axioms low_four_nine
#print axioms physical_last
#print axioms physical_last_not_fourteen
end W20ScalarT240.Terminal73TwelveEightFourteenClosed
