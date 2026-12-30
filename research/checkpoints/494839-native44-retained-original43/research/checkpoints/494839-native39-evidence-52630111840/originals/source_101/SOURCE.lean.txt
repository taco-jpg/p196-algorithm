import P196.W20ScalarT240.Terminal61FourteenSixSevenActual
import P196.W20ScalarT240.Terminal56SixSixteenSixteenEightFutureActual

namespace W20ScalarT240.Terminal56SixSixteenSixteenEightCorrectedSixtyFive
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The corrected original-eight history and the generic61 continuation
are both retained. No historical original-eight consumer is imported. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (F G H : Fin 2) (x : Fin 19) (a b c d : Fin 2) : Prop where
  prior : Terminal56SixSixteenSixteenEightFuture.ActualProfile width rows base F G H
  xval : x.val=6+H.val
  continuation : Terminal61FourteenSixSeven.ActualProfile width rows base x a b c d
  Hzero : H.val=0
  cut60_six : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6=0
  q61 : (rows.getD (base+61) []).take 5=[7,6,8,14,6]
  cut61_five : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=0
  cut63_five : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5=0
  q65 : (rows.getD (base+65) []).take 4=[5,13,8,10]
  cut65_four : highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4=0

theorem caps_phase56_six_sixteen_sixteen_eight_corrected_sixty_five_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hEight : (rows.getD (base+55) []).getD 6 0=8) :
    ∃ F G H : Fin 2, ∃ x : Fin 19, ∃ a b c d : Fin 2,
      ActualProfile width rows base F G H x a b c d := by
  obtain ⟨F,G,H,prior⟩ :=
    Terminal56SixSixteenSixteenEightFuture.caps_phase56_six_sixteen_sixteen_eight_future_profile
      width rows hc base hb h56 h16 hSixteen hEight
  let x : Fin 19 := ⟨6+H.val,by have bound := H.isLt; omega⟩
  have xval : x.val=6+H.val := rfl
  have hx : x.val=6 ∨ x.val=7 := by
    have bound := H.isLt
    omega
  have entry61 : (rows.getD (base+61) []).take 5=[7,6,8,14,x.val] :=
    prior.q61
  obtain ⟨a,b,c,d,p⟩ := Terminal61FourteenSixSeven.caps_phase61_fourteen_six_seven_profile
    width rows hc base hb x hx entry61
  have Hzero : H.val=0 := by
    have six := p.xsix
    omega
  have q61 : (rows.getD (base+61) []).take 5=[7,6,8,14,6] := by
    simpa only [p.xsix] using p.q61
  exact ⟨F,G,H,x,a,b,c,d,{
    prior := prior
    xval := xval
    continuation := p
    Hzero := Hzero
    cut60_six := prior.Hcut.symm.trans Hzero
    q61 := q61
    cut61_five := p.acut.symm.trans p.azero
    cut63_five := p.ccut.symm.trans p.czero
    q65 := p.q65
    cut65_four := p.cut65_four }⟩

theorem caps_phase56_six_sixteen_sixteen_eight_corrected_sixty_five_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hEight : (rows.getD (base+55) []).getD 6 0=8) :
    highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6=0 ∧
      (rows.getD (base+61) []).take 5=[7,6,8,14,6] ∧
      highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=0 ∧
      highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5=0 ∧
      (rows.getD (base+65) []).take 4=[5,13,8,10] ∧
      highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4=0 := by
  obtain ⟨F,G,H,x,a,b,c,d,p⟩ :=
    caps_phase56_six_sixteen_sixteen_eight_corrected_sixty_five_profile
      width rows hc base hb h56 h16 hSixteen hEight
  exact ⟨p.cut60_six,p.q61,p.cut61_five,p.cut63_five,p.q65,p.cut65_four⟩

#print axioms caps_phase56_six_sixteen_sixteen_eight_corrected_sixty_five_profile
#print axioms caps_phase56_six_sixteen_sixteen_eight_corrected_sixty_five_values
end W20ScalarT240.Terminal56SixSixteenSixteenEightCorrectedSixtyFive
