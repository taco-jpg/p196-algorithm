import P196.W20ScalarT240.Terminal77FourFifthFiveReturn
import P196.W20ScalarT240.Terminal0SixElevenNine

/-! The exact late32485 return contradicts the actual early-nine exclusion. -/
namespace W20ScalarT240.Terminal77FourFifthFiveExclusion
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false

theorem caps_phase77_32485_false_of_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (hentry : (rows.getD (base+77) []).take 5=[3,2,4,8,5])
    (hrequired : highCarryAt (rows.getD (base+79) [])
      (scalarCarry (base+79)) 4=0) : False := by
  have h := Terminal77FourFifthFiveReturn.caps_phase77_32485_nine_of_return
    width rows hc base hb hw hentry hrequired
  exact Terminal0SixElevenNine.caps_next_base_1736119_excluded
    width rows hc base hb hw h.2.2

theorem caps_phase76_12044_one_ten_false_of_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (d : Nat) (hd : d=1 ∨ d=10)
    (hentry : (rows.getD (base+76) []).take 6=[1,2,0,4,4,d])
    (hrequired : highCarryAt (rows.getD (base+79) [])
      (scalarCarry (base+79)) 4=0) : False := by
  have h := Terminal77FourFifthFiveReturn.caps_phase76_12044_one_ten_nine_of_return
    width rows hc base hb hw d hd hentry hrequired
  exact Terminal0SixElevenNine.caps_next_base_1736119_excluded
    width rows hc base hb (by omega) h.2.2

#print axioms caps_phase77_32485_false_of_return
#print axioms caps_phase76_12044_one_ten_false_of_return
end W20ScalarT240.Terminal77FourFifthFiveExclusion
