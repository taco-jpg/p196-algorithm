import P196.W20ScalarT240.Terminal61EightElevenFifteenSevenTwelveActual
import P196.W20ScalarT240.Terminal73TwelveEightTailClosedActual

namespace W20ScalarT240.Terminal61EightElevenFifteenSevenTwelveClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem profile_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (prior : Terminal61EightElevenFifteenSevenTwelve.ActualProfile width rows base) :
    False := by
  exact Terminal73TwelveEightTailClosed.caps_phase73_twelve_eight_excluded
    width rows hc base hb prior.q73

theorem caps_phase57_thirteen_eleven_seven_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hthirteen : (rows.getD (base+57) []).getD 3 0=13)
    (heleven : (rows.getD (base+61) []).getD 2 0=11)
    (hseven : (rows.getD (base+65) []).getD 2 0=7) : False := by
  have prior :=
    Terminal61EightElevenFifteenSevenTwelve.caps_phase57_thirteen_eleven_seven_twelve_profile
      width rows hc base hb hfive hthirteen heleven hseven
  exact profile_excluded width rows hc base hb prior

#print axioms profile_excluded
#print axioms caps_phase57_thirteen_eleven_seven_excluded
end W20ScalarT240.Terminal61EightElevenFifteenSevenTwelveClosed
