import P196.W20ScalarT240.Terminal77FourFifthFiveExclusion
import P196.W20ScalarT240.Terminal77FourEightDirect

/-! Actual late32485 and both D76 sixth1/10 branches use the existing return supplier. -/
namespace W20ScalarT240.Terminal77FourFifthFiveExclusionActual
open ColumnNormalization ExceptionalPrefix ActualPrefixForward LatePrefixTransport
open Terminal76Boundary Terminal77FourFifthFiveReturn
set_option autoImplicit false
set_option Elab.async false

theorem caps_phase77_32485_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (hentry : (rows.getD (base+77) []).take 5=[3,2,4,8,5]) : False := by
  have prefix4 : (rows.getD (base+77) []).take 4=[3,2,4,8] := by
    have h := congrArg (fun q : List Nat => q.take 4) hentry
    simpa only [List.take_take] using h
  have required := (Terminal77FourEightDirect.caps_phase77_3248_direct_cuts
    width rows hc base hb (by omega) prefix4).2.1
  exact Terminal77FourFifthFiveExclusion.caps_phase77_32485_false_of_return
    width rows hc base hb hw hentry required

theorem caps_phase76_12044_one_ten_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (d : Nat) (hd : d=1 ∨ d=10)
    (hentry : (rows.getD (base+76) []).take 6=[1,2,0,4,4,d]) : False := by
  let a := highCarryAt (rows.getD (base+76) []) (scalarCarry (base+76)) 6
  have e76 := caps_late_partial_edge width rows hc base hb
    76 (by decide) (by decide) 6 (by decide) hw
  have f76 := partial_edge_forward 76 _ _ a e76
  have q77 : (rows.getD (base+77) []).take 5=[3,2,4,8,5] := by
    have h := f76.2
    change (rows.getD (base+77) []).take 5=
      step 76 ((rows.getD (base+76) []).take 6) a at h
    rw [hentry,five_step76 d a hd f76.1] at h
    exact h
  exact caps_phase77_32485_excluded width rows hc base hb (by omega) q77

#print axioms caps_phase77_32485_excluded
#print axioms caps_phase76_12044_one_ten_excluded
end W20ScalarT240.Terminal77FourFifthFiveExclusionActual
