import P196.N228ClosingPrefix173SixthCoupled.Closing

namespace N228ClosingPrefix173SixthCoupled
open N228ClosingPrefix173
set_option Elab.async false
set_option maxHeartbeats 16000000

/-- The seven-cell relation holds at roots0,76,152 using their own incoming edges. -/
theorem first228_prefix1736_sixth (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (w x y : Nat) (T : List Nat)
    (hroot : Q (76*k.val)=[17,3,6,w,x,y]++T)
    (hw : w=0 ∨ w=1 ∨ w=2 ∨ w=10 ∨ w=11)
    (hwidth : 7≤(Q (76*k.val)).length) :
    Allowed w x y := by
  obtain ⟨P,Z,h74,h75⟩ := sixth_six_actual_pair Q h k
  rw [hroot] at h75 hwidth
  exact literal_closing_prefix1736_sixth P Z T w x y hw h74 h75 hwidth

#print axioms first228_prefix1736_sixth
end N228ClosingPrefix173SixthCoupled
