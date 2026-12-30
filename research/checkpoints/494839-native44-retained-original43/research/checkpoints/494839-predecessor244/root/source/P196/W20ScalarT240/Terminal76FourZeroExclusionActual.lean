import P196.W20ScalarT240.Terminal76FourZeroExclusion
import P196.W20ScalarT240.Terminal77FourEightDirect

/-! The existing phase77 fourth8 return supplies the required actual phase79 cut. -/
namespace W20ScalarT240.Terminal76FourZeroExclusionActual
open ColumnNormalization ExceptionalPrefix ActualPrefixForward LatePrefixTransport
open Terminal76Boundary Terminal76FifthFourZero
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem caps_phase76_120440_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (hentry : (rows.getD (base+76) []).take 6=[1,2,0,4,4,0]) :
    False := by
  let a := highCarryAt (rows.getD (base+76) []) (scalarCarry (base+76)) 6
  have e76 := caps_late_partial_edge width rows hc base hb
    76 (by decide) (by decide) 6 (by decide) (by omega)
  have f76 := partial_edge_forward 76 _ _ a e76
  have q77 : (rows.getD (base+77) []).take 5=[3,2,4,8,4] := by
    have h := f76.2
    change (rows.getD (base+77) []).take 5=
      step 76 ((rows.getD (base+76) []).take 6) a at h
    rw [hentry,zero_step76 a f76.1] at h
    exact h
  have prefix4 : (rows.getD (base+77) []).take 4=[3,2,4,8] := by
    have h := congrArg (fun q : List Nat => q.take 4) q77
    simpa only [List.take_take] using h
  have required := (Terminal77FourEightDirect.caps_phase77_3248_direct_cuts
    width rows hc base hb (by omega) prefix4).2.1
  exact Terminal76FourZeroExclusion.caps_phase76_120440_false_of_return width rows hc base hb hw hentry required

#print axioms caps_phase76_120440_excluded
end W20ScalarT240.Terminal76FourZeroExclusionActual
