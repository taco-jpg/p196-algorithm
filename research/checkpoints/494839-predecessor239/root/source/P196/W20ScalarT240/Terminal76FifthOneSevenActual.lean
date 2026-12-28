import P196.W20ScalarT240.Terminal76FifthOneSevenAlgebra
import P196.W20ScalarT240.Terminal77FourFourthClosed

/-! A necessary return condition for the same actual prefix120417v.
No omitted carry is identified with a different time slice. -/
namespace W20ScalarT240.Terminal76FifthOneSeven
open ColumnNormalization ExceptionalPrefix ActualPrefixForward LatePrefixTransport
open Terminal76Boundary Terminal77FourFourthClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

theorem caps_phase76_120417_seventh_forced
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (v : Nat) (hv : v=2 ∨ v=3)
    (hentry : (rows.getD (base+76) []).take 7=[1,2,0,4,1,7,v]) :
    v=3 ∧
    highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 6=1 ∧
    highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 6=1 := by
  have entry4 : (rows.getD (base+76) []).take 4=[1,2,0,4] := by
    have h := congrArg (fun q : List Nat => q.take 4) hentry
    simpa only [List.take_take] using h
  have late := caps_phase76_zero_four_fifth_refined
    width rows hc base hb (by omega) entry4
  have required : highCarryAt (rows.getD (base+79) [])
      (scalarCarry (base+79)) 3=1 := late.2.2.1
  let c76 := actualInlet rows base 76 7
  let c77 := actualInlet rows base 77 6
  let c78 := actualInlet rows base 78 6
  let c79 := actualInlet rows base 79 6
  have e76 := caps_late_partial_edge width rows hc base hb
    76 (by decide) (by decide) 7 (by decide) hw
  have e77 := caps_late_partial_edge width rows hc base hb
    77 (by decide) (by decide) 6 (by decide) (by omega)
  have e78 := caps_late_partial_edge width rows hc base hb
    78 (by decide) (by decide) 6 (by decide) (by omega)
  have f76 := partial_edge_forward 76 _ _ c76 e76
  have f77 := partial_edge_forward 77 _ _ c77 e77
  have f78 := partial_edge_forward 78 _ _ c78 e78
  have q77 : (rows.getD (base+77) []).take 6=
      step 76 ((rows.getD (base+76) []).take 7) c76 := f76.2
  have q78 : (rows.getD (base+78) []).take 6=
      step 77 ((rows.getD (base+77) []).take 6) c77 := f77.2
  have q79 : (rows.getD (base+79) []).take 6=returnRow v c77 c78 := by
    have h := f78.2
    change (rows.getD (base+79) []).take 6=
      step 78 ((rows.getD (base+78) []).take 6) c78 at h
    rw [q78,q77,hentry,seven_return_steps v c76 c77 c78 hv f76.1 f77.1 f78.1] at h
    exact h
  have fourth : ((rows.getD (base+79) []).take 6).getD 3 0=9 :=
    congrArg (fun q : List Nat => q.getD 3 0) q79
  have fifth : ((rows.getD (base+79) []).take 6).getD 4 0=returnFifth v c77 :=
    congrArg (fun q : List Nat => q.getD 4 0) q79
  have sixth : ((rows.getD (base+79) []).take 6).getD 5 0=returnSixth v c77 c78 :=
    congrArg (fun q : List Nat => q.getD 5 0) q79
  rw [take_getD _ 6 3 (by decide)] at fourth
  rw [take_getD _ 6 4 (by decide)] at fifth
  rw [take_getD _ 6 5 (by decide)] at sixth
  have e79 := LatePrefixBoundary.caps_phase79_partial_edge
    width rows hc base hb 6 (by decide) (by omega)
  have cb79 := (partial_edge_forward 79 _ _ c79 e79).1
  have len79 := (caps_head_data width rows hc (base+79) (by omega)).source_length
  have rec5 : highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 5=
      (returnSixth v c77 c78+c79)/10 := by
    have h := highCarryAt_eq (rows.getD (base+79) [])
      (scalarCarry (base+79)) 5 (by omega)
    rw [sixth] at h
    exact h
  have rec4 : highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 4=
      (returnFifth v c77+
        highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 5)/10 := by
    have h := highCarryAt_eq (rows.getD (base+79) [])
      (scalarCarry (base+79)) 4 (by omega)
    rw [fifth] at h
    exact h
  have rec3 : 1=
      (9+highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 4)/10 := by
    have h := highCarryAt_eq (rows.getD (base+79) [])
      (scalarCarry (base+79)) 3 (by omega)
    rw [fourth,required] at h
    exact h
  exact seven_return_arithmetic v c77 c78 c79
    (highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 4)
    (highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 5)
    hv f77.1 f78.1 cb79 rec5 rec4 rec3

#print axioms caps_phase76_120417_seventh_forced
end W20ScalarT240.Terminal76FifthOneSeven
