import Lean
import P196.W20ScalarT240.Terminal61EightTwelveFifteenClosedAlgebra
import P196.W20ScalarT240.Terminal65SeventeenSixteenActual
import P196.W20ScalarT240.Terminal61EightFourthActual
import P196.W20ScalarT240.Terminal61EightHighFifthActual

namespace W20ScalarT240.Terminal61EightTwelveFifteenClosed
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev take_value := p196Sixteen65Value
private abbrev actual_cut := p196Sixteen65Cut
private abbrev phase_lt := p196Sixteen65PhaseLt

elab "p196Fifteen61Edge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenFourthActual
    `W20ScalarT240.Terminal65SeventeenFourth.actual_edge)
private abbrev actual_edge := p196Fifteen61Edge

elab "p196Fifteen61Extend" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenFourthActual
    `W20ScalarT240.Terminal65SeventeenFourth.take_succ_getD)
private abbrev take_succ_getD := p196Fifteen61Extend

elab "p196Fifteen61Forward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenFourthActual
    `W20ScalarT240.Terminal65SeventeenFourth.actual_forward)
private abbrev actual_forward := p196Fifteen61Forward

elab "p196Fifteen61NoMove64" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.no_move64)
private abbrev no_move64 := p196Fifteen61NoMove64

theorem caps_phase61_eight_twelve_fifteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+61) []).take 4=[7,8,12,15]) : False := by
  have hw5 := caps_width_five width rows hc
  have entry3 : (rows.getD (base+61) []).take 3=[7,8,12] := by
    have cropped := congrArg (List.take 3) hentry
    simpa only [List.take_take] using cropped
  obtain ⟨w,A,B,C,D,old⟩ := Terminal61EightFourth.caps_phase61_eight_fourth_profile
    width rows hc base hb 12 (Or.inr rfl) entry3
  have w15 : w.val=15 := old.wval.trans (take_value _ _ 4 3 (by decide) hentry)
  have selected := Terminal57FiveElevenFuture.fifteen_ports
    w.val A.val C.val D.val _ old.selection w15
  have cut61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4=1 :=
    old.acut.symm.trans selected.1
  have cut63 : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 4=1 :=
    old.ccut.symm.trans selected.2.1
  have third65 : (rows.getD (base+65) []).getD 2 0=16 := selected.2.2
  obtain ⟨w65,A65,B65,C65,D65,later⟩ :=
    Terminal65SeventeenSixteen.caps_phase65_third_sixteen_profile
      width rows hc base hb third65
  have futureValues := Terminal65SeventeenSixteen.selected_values
    w65.val A65.val C65.val _ later.selected
  rw [later.trace.wval] at futureValues
  have ports61 := edge_ports width (base+61) _ _
    (actual_edge width rows hc _ (phase_lt base 61 hb (by decide)))
  let x0 := (rows.getD (base+61) []).getD 4 0
  have raw61 : (rows.getD (base+61) []).take 5=[7,8,12,15,x0] := by
    calc
      _ = (rows.getD (base+61) []).take 4 ++ [x0] :=
        take_succ_getD _ 4 (by rw [ports61.1]; omega)
      _ = [7,8,12,15,x0] := by rw [hentry]; rfl
  have xb : x0≤18 := ports61.2.2.1 x0
    (List.mem_of_mem_take (by rw [raw61]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have q61 : (rows.getD (base+61) []).take 5=[7,8,12,15,x.val] := raw61
  obtain ⟨a,acut,out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 5 (by decide) hw5 5 (by decide)
  have q62 : (rows.getD (base+62) []).take 5=row62 x a := by
    change (rows.getD (base+62) []).take 5=
      (step 61 ((rows.getD (base+61) []).take 5) a.val).take 5 at out61
    simpa only [q61,row62] using out61
  obtain ⟨b,bcut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 5 (by decide) hw5 5 (by decide)
  have q63 : (rows.getD (base+63) []).take 5=row63 x a b := by
    change (rows.getD (base+63) []).take 5=
      (step 62 ((rows.getD (base+62) []).take 5) b.val).take 5 at out62
    simpa only [q62,row63] using out62
  obtain ⟨c,ccut,out63⟩ := actual_forward width rows hc base hb
    63 (by decide) 5 (by decide) hw5 5 (by decide)
  have q64 : (rows.getD (base+64) []).take 5=row64 x a b c := by
    change (rows.getD (base+64) []).take 5=
      (step 63 ((rows.getD (base+63) []).take 5) c.val).take 5 at out63
    simpa only [q63,row64] using out63
  obtain ⟨d,dcut,out64⟩ := actual_forward width rows hc base hb
    64 (by decide) 5 (by decide) hw5 4 (by decide)
  have q65 : (rows.getD (base+65) []).take 4=row65 x a b c d := by
    change (rows.getD (base+65) []).take 4=
      (step 64 ((rows.getD (base+64) []).take 5) d.val).take 4 at out64
    simpa only [q64,row65] using out64
  have rec61 := actual_cut width rows hc (base+61)
    (phase_lt base 61 hb (by decide)) 4 hw5 _ q61 a acut
  have first : (x.val+a.val)/10=1 := rec61.symm.trans cut61
  have rec63 := actual_cut width rows hc (base+63)
    (phase_lt base 63 hb (by decide)) 4 hw5 _ q63 c ccut
  have last : ((row63 x a b).getD 4 0+c.val)/10=1 := rec63.symm.trans cut63
  have modelThird : (row65 x a b c d).getD 2 0=16 :=
    (take_value _ _ 4 2 (by decide) q65).symm.trans third65
  rw [take_value _ _ 4 3 (by decide) q65] at futureValues
  have image := certificate x a b c d first last modelThird futureValues
  rcases image with ⟨source,cut63one,cut64zero,row64fixed,row65fixed⟩
  have q65fixed : (rows.getD (base+65) []).take 4=[5,17,16,8] :=
    q65.trans row65fixed
  have wEight : w65.val=8 := later.trace.wval.trans
    (take_value _ _ 4 3 (by decide) q65fixed)
  have eightPorts := Terminal65SeventeenSixteen.selected_eight
    w65.val A65.val C65.val _ later.selected wEight
  have trap := no_move64 width rows hc base hb hw5 (row64 x a b c) q64
    d A65 dcut later.trace.acut
  apply trap
  · rw [row64fixed]
    exact critical_low
  · exact cut64zero
  · exact eightPorts.1
  · rw [row64fixed,cut64zero]
    decide

#print axioms caps_phase61_eight_twelve_fifteen_excluded
end W20ScalarT240.Terminal61EightTwelveFifteenClosed
