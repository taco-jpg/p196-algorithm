import P196.W20ScalarT240.Terminal61EightTwelveFifteenClosedActual
import P196.W20ScalarT240.Terminal57FiveElevenFutureActual

namespace W20ScalarT240.Terminal57FiveElevenClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem caps_phase57_five_eleven_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (heleven : (rows.getD (base+57) []).getD 3 0=11) : False := by
  obtain ⟨x,a,b,p⟩ := Terminal57FiveElevenFuture.caps_phase57_five_eleven_future_profile
    width rows hc base hb hfive heleven
  exact Terminal61EightTwelveFifteenClosed.caps_phase61_eight_twelve_fifteen_excluded
    width rows hc base hb p.q61

theorem caps_phase57_five_eleven_prefix_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+57) []).take 4=[8,9,5,11]) : False := by
  have h5 := congrArg (fun q : List Nat => q.getD 2 0) hentry
  have h11 := congrArg (fun q : List Nat => q.getD 3 0) hentry
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take] at h5 h11
  exact caps_phase57_five_eleven_excluded width rows hc base hb h5 h11

#print axioms caps_phase57_five_eleven_excluded
#print axioms caps_phase57_five_eleven_prefix_excluded
end W20ScalarT240.Terminal57FiveElevenClosed
