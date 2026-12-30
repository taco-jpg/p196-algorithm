import P196.W20ScalarT240.Terminal65ThirteenEightFourteenSixNineFutureActual
import P196.W20ScalarT240.Terminal73FourteenFourthFutureActual

namespace W20ScalarT240.Terminal65ThirteenEightFourteenSixNineBoundary
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem eight_projection (a c e f g h : Fin 2)
    (zero69 : a.val=0 → e.val=0)
    (eight : (Terminal65ThirteenEightFourteenSixNineFuture.row73 a c e f g h).getD 3 0=8) :
    a.val=1 ∧ c.val=0 ∧ e.val=1 ∧ g.val=0 ∧
    Terminal65ThirteenEightFourteenSixNineFuture.row70 a c e=[5,1,3,4,7] ∧
    Terminal65ThirteenEightFourteenSixNineFuture.row71 a c e f=[13,6,4,7,11] ∧
    Terminal65ThirteenEightFourteenSixNineFuture.row72 a c e f g=[7,13,8,15,2] := by
  revert a c e f g h
  decide +kernel

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ∃ a b c d e f g h : Fin 2,
    Terminal65ThirteenEightFourteenSixNineFuture.ActualProfile
      width rows base a b c d e f g h
  boundary : ∃ a b c d e f g : Fin 2,
    Terminal73FourteenFourthFuture.ActualProfile width rows base a b c d e f g
  q65 : (rows.getD (base+65) []).take 6=[5,13,8,14,16,9]
  q66 : (rows.getD (base+66) []).take 6=[11,6,18,9,14,0]
  q67 : (rows.getD (base+67) []).take 6=[11,8,15,9,5,5]
  q68 : (rows.getD (base+68) []).take 6=[3,18,10,9,11,10]
  q69 : (rows.getD (base+69) []).take 5=[12,10,1,2,3]
  q70 : (rows.getD (base+70) []).take 5=[5,1,3,4,7]
  q71 : (rows.getD (base+71) []).take 5=[13,6,4,7,11]
  q72 : (rows.getD (base+72) []).take 5=[7,13,8,15,2]
  q73 : (rows.getD (base+73) []).take 4=[11,12,14,8]
  qnext : (rows.getD ((base+80)%240) []).take 3=[17,3,1]
  cut65five : highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 5=1
  cut65six : highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 6=1
  cut67six : highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 6=0
  cut69five : highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 5=1
  cut71five : highCarryAt (rows.getD (base+71) []) (scalarCarry (base+71)) 5=0

theorem caps_phase65_thirteen_eight_fourteen_six_nine_boundary_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+65) []).take 6=[5,13,8,14,16,9]) :
    ActualProfile width rows base := by
  obtain ⟨a,b,c,d,e,f,g,h,prior⟩ :=
    Terminal65ThirteenEightFourteenSixNineFuture.caps_phase65_thirteen_eight_fourteen_six_nine_profile
      width rows hc base hb entry
  obtain ⟨A,B,C,D,E,F,G,boundary⟩ :=
    Terminal73FourteenFourthFuture.caps_phase73_fourteen_fourth_profile
      width rows hc base hb prior.q73three prior.fourth73_lower prior.fourth73_upper
  have actualEight : (rows.getD (base+73) []).getD 3 0=8 :=
    p196SixtyFiveSixNineTakeValue _ [11,12,14,8] 4 3 (by decide) boundary.q73
  have value73 := p196SixtyFiveSixNineTakeValue _
    (Terminal65ThirteenEightFourteenSixNineFuture.row73 a c e f g h)
    4 3 (by decide) prior.q73
  have eight : (Terminal65ThirteenEightFourteenSixNineFuture.row73 a c e f g h).getD 3 0=8 :=
    value73.symm.trans actualEight
  obtain ⟨a1,c0,e1,g0,r70,r71,r72⟩ := eight_projection a c e f g h prior.zero69 eight
  have early :
      Terminal65ThirteenEightFourteenSixNineFuture.row66 a=[11,6,18,9,14,0] ∧
      Terminal65ThirteenEightFourteenSixNineFuture.row67 a b=[11,8,15,9,5,5] ∧
      Terminal65ThirteenEightFourteenSixNineFuture.row68 a b c=[3,18,10,9,11,10] := by
    rcases prior.selected with zero | one
    · have a0 := zero.1
      omega
    · exact ⟨one.2.1,one.2.2.1,by simpa only [c0,Nat.add_zero] using one.2.2.2⟩
  have ae : a=(1 : Fin 2) := Fin.ext a1
  have ce : c=(0 : Fin 2) := Fin.ext c0
  have q69 : (rows.getD (base+69) []).take 5=[12,10,1,2,3] := by
    have observed := prior.q69
    rw [ae,ce] at observed
    exact observed
  exact {
    prior := ⟨a,b,c,d,e,f,g,h,prior⟩
    boundary := ⟨A,B,C,D,E,F,G,boundary⟩
    q65 := entry
    q66 := prior.q66.trans early.1
    q67 := prior.q67.trans early.2.1
    q68 := prior.q68.trans early.2.2
    q69 := q69
    q70 := prior.q70.trans r70
    q71 := prior.q71.trans r71
    q72 := prior.q72.trans r72
    q73 := boundary.q73
    qnext := boundary.qnext
    cut65five := prior.cut65five.trans a1
    cut65six := prior.acut.symm.trans a1
    cut67six := prior.ccut.symm.trans c0
    cut69five := prior.ecut.symm.trans e1
    cut71five := prior.gcut.symm.trans g0 }

#print axioms eight_projection
#print axioms caps_phase65_thirteen_eight_fourteen_six_nine_boundary_profile
end W20ScalarT240.Terminal65ThirteenEightFourteenSixNineBoundary
