import P196.W20ScalarT240.Terminal49SevenTrapEntry
import P196.W20ScalarT240.Terminal57FourthActual
import P196.W20ScalarT240.Terminal56MovingTrapActual

namespace W20ScalarT240.Terminal49SevenExcluded
open ExceptionalPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

theorem caps_phase49_five_seven_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h49 : (rows.getD (base+49) []).getD 2 0=5)
    (h57 : (rows.getD (base+57) []).take 2=[8,7]) : False := by
  obtain ⟨i,q56,q57⟩ := Terminal49SevenTrapEntry.caps_phase49_seven_trap_entry
    width rows hc base hb h49 h57
  have future := Terminal57Fourth.caps_phase57_seven_fourth_selected
    width rows hc base hb q57
  have third57 : (rows.getD (base+57) []).getD 2 0=4 := by
    have value := congrArg (fun q : List Nat => q.getD 2 0) q57
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_take] using value
  exact Terminal56MovingTrap.caps_phase56_moving_fourth_excluded
    width rows hc base hb i q56 third57 future.1 future.2.1

theorem caps_phase49_five_not_seven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h49 : (rows.getD (base+49) []).getD 2 0=5) :
    (rows.getD (base+57) []).take 2≠[8,7] :=
  caps_phase49_five_seven_excluded width rows hc base hb h49

#print axioms caps_phase49_five_seven_excluded
#print axioms caps_phase49_five_not_seven
end W20ScalarT240.Terminal49SevenExcluded
