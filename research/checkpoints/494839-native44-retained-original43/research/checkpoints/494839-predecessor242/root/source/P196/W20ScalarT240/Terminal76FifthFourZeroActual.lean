import P196.W20ScalarT240.Terminal76FifthFourZeroTransport
import P196.W20ScalarT240.Terminal77FourReturnRefined

/-! The existing phase77 fourth8 return supplies the required actual phase79 cut. -/
namespace W20ScalarT240.Terminal76FifthFourZero
open ColumnNormalization ExceptionalPrefix ActualPrefixForward LatePrefixTransport
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem caps_phase76_120440_next
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (hentry : (rows.getD (base+76) []).take 6=[1,2,0,4,4,0]) :
    ((rows.getD (base+76) []).getD 6 0=9 ∨
      (rows.getD (base+76) []).getD 6 0=18) ∧
    highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 5=1 := by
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
  have required := Terminal77FourReturnRefined.caps_phase77_four_eight_inlet_zero
    width rows hc base hb (by omega) prefix4
  exact caps_phase76_120440_next_of_return width rows hc base hb hw hentry required

#print axioms caps_phase76_120440_next
end W20ScalarT240.Terminal76FifthFourZero
