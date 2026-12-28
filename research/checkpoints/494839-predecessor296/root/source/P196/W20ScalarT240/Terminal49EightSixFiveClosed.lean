import P196.W20ScalarT240.Terminal49EightSixFiveActual
import P196.W20ScalarT240.Terminal56FourMovingTrapActual

namespace W20ScalarT240.Terminal49EightSixFiveClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The entire original49 fourth5 branch reaches the actual moving56 trap. -/
theorem caps_phase49_eight_six_five_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+49) []).take 4=[10,8,6,5]) : False := by
  obtain ⟨z,a,b,c,d,e,f,g,h,p⟩ :=
    Terminal49EightSixFive.caps_phase49_eight_six_five_profile width rows hc base hb hentry
  have q56 : (rows.getD (base+56) []).take 4=[14,12,4,0] :=
    p.q56.trans p.middle.2.2.2.2.2.2.1
  have q57 : (rows.getD (base+57) []).take 3=[8,7,4] :=
    p.q57.trans p.middle.2.2.2.2.2.2.2
  exact Terminal56FourMovingTrap.caps_phase56_four_zero_from_seven
    width rows hc base hb q56 q57

#print axioms caps_phase49_eight_six_five_excluded
end W20ScalarT240.Terminal49EightSixFiveClosed
