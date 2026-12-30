import P196.W20ScalarT240.Terminal61FourteenEightOneSeventhAlgebra
import P196.W20ScalarT240.Terminal65ThirteenEightTenSevenHighActual
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoOneNinthActual

namespace W20ScalarT240.Terminal61FourteenEightOneSeventh
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev actual_edge := p196SixFourTenEdge
private abbrev take_value := p196SixFourTenTakeValue
private abbrev actual_forward := p196TwoOneNinthForward
private abbrev actual_cut := p196TwoOneNinthCut
private abbrev actual_extend := p196TwoOneNinthExtend

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (y : Fin 19) (a b c d k : Fin 2) : Prop where
  prior65 : ∃ w : Fin 19, ∃ A B C D : Fin 2,
    Terminal65ThirteenEightTenFifth.ActualProfile rows base w A B C D
  width7 : 7≤width
  yval : y.val=(rows.getD (base+61) []).getD 6 0
  cut61_six : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 6=0
  acut : a.val=highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 7
  bcut : b.val=highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 7
  ccut : c.val=highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 7
  dcut : d.val=highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 7
  kcut : k.val=highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 6
  q61 : (rows.getD (base+61) []).take 7=[7,6,8,14,8,1,y.val]
  q62 : (rows.getD (base+62) []).take 7=row62 y a
  q63 : (rows.getD (base+63) []).take 7=row63 y a b
  q64 : (rows.getD (base+64) []).take 7=row64 y a b c
  q65 : (rows.getD (base+65) []).take 6=row65 y a b c d
  gate : Gate y a b c d k
  selected : Selected y.val a.val c.val ((row65 y a b c d).getD 4 0)
    ((row65 y a b c d).getD 5 0)

theorem caps_phase61_fourteen_eight_one_seventh_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (entry : (rows.getD (base+61) []).take 6=[7,6,8,14,8,1])
    (cut61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 6=0) :
    ∃ (y : Fin 19) (a b c d k : Fin 2),
      ActualProfile width rows base y a b c d k := by
  obtain ⟨y,yval,q61⟩ := actual_extend width rows hc (base+61) (by omega)
    6 hw7 [7,6,8,14,8,1] entry
  obtain ⟨a,acut,out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 7 (by decide) hw7 7 (by decide)
  have q62 : (rows.getD (base+62) []).take 7=row62 y a := by
    change (rows.getD (base+62) []).take 7=
      (step 61 ((rows.getD (base+61) []).take 7) a.val).take 7 at out61
    rw [q61] at out61
    exact out61
  obtain ⟨b,bcut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 7 (by decide) hw7 7 (by decide)
  have q63 : (rows.getD (base+63) []).take 7=row63 y a b := by
    change (rows.getD (base+63) []).take 7=
      (step 62 ((rows.getD (base+62) []).take 7) b.val).take 7 at out62
    rw [q62] at out62
    exact out62
  obtain ⟨c,ccut,out63⟩ := actual_forward width rows hc base hb
    63 (by decide) 7 (by decide) hw7 7 (by decide)
  have q64 : (rows.getD (base+64) []).take 7=row64 y a b c := by
    change (rows.getD (base+64) []).take 7=
      (step 63 ((rows.getD (base+63) []).take 7) c.val).take 7 at out63
    rw [q63] at out63
    exact out63
  obtain ⟨d,dcut,out64⟩ := actual_forward width rows hc base hb
    64 (by decide) 7 (by decide) hw7 6 (by decide)
  have q65 : (rows.getD (base+65) []).take 6=row65 y a b c d := by
    change (rows.getD (base+65) []).take 6=
      (step 64 ((rows.getD (base+64) []).take 7) d.val).take 6 at out64
    rw [q64] at out64
    exact out64
  have rec61 := actual_cut width rows hc (base+61) (by omega)
    6 hw7 _ q61 a acut
  have sourceGate : (y.val+a.val)/10=0 := rec61.symm.trans cut61
  have literal65 : (rows.getD (base+65) []).take 6=
      [5,13,8,10,(row65 y a b c d).getD 4 0,(row65 y a b c d).getD 5 0] :=
    q65.trans (row65_literal y a b c d sourceGate)
  have entry65 : (rows.getD (base+65) []).take 4=[5,13,8,10] := by
    simpa only [List.take_take,Nat.min_eq_left (by decide : 4≤6)]
      using congrArg (List.take 4) literal65
  obtain ⟨w,A,B,C,D,prior65⟩ :=
    Terminal65ThirteenEightTenFifth.caps_phase65_thirteen_eight_ten_fifth_profile
      width rows hc base hb entry65
  have ports65 := edge_ports width (base+65) _ _
    (actual_edge width rows hc (base+65) (by omega))
  let k : Fin 2 := ⟨highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 6,
    Nat.lt_succ_of_le (ports65.2.2.2.2.1 6)⟩
  have kcut : k.val=highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 6 := rfl
  have rec65 := actual_cut width rows hc (base+65) (by omega)
    5 (by omega) _ q65 k kcut
  have sevenGate : (row65 y a b c d).getD 4 0=7 →
      ((row65 y a b c d).getD 5 0+k.val)/10=1 := by
    intro seven
    have entrySeven : (rows.getD (base+65) []).take 5=[5,13,8,10,7] := by
      simpa only [List.take_take,Nat.min_eq_left (by decide : 5≤6),seven]
        using congrArg (List.take 5) literal65
    have high := Terminal65ThirteenEightTenSevenHigh.caps_phase65_thirteen_eight_ten_seven_cut5
      width rows hc base hb entrySeven
    exact rec65.symm.trans high
  have gate : Gate y a b c d k := ⟨sourceGate,sevenGate⟩
  exact ⟨y,a,b,c,d,k,{
    prior65 := ⟨w,A,B,C,D,prior65⟩
    width7 := hw7
    yval := yval
    cut61_six := cut61
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    kcut := kcut
    q61 := q61
    q62 := q62
    q63 := q63
    q64 := q64
    q65 := q65
    gate := gate
    selected := certificate y a b c d k gate }⟩

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ∃ z v : Fin 19, ∃ a b c d e f g h : Fin 2,
    Terminal56SixSixteenSixteenTwoOneNinth.ActualProfile
      width rows base z v a b c d e f g h
  future : ∃ y : Fin 19, ∃ a b c d k : Fin 2,
    ActualProfile width rows base y a b c d k
  seventh61 : (rows.getD (base+61) []).getD 6 0∈[0,5,6,7,8]
  seven_arm : (rows.getD (base+65) []).getD 4 0=7 →
    (rows.getD (base+61) []).getD 6 0=8 ∧
    highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 7=0 ∧
    highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 7=1 ∧
    (rows.getD (base+65) []).getD 5 0∈[11,12]

theorem caps_phase56_six_sixteen_sixteen_two_one_seventh_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hTwo : (rows.getD (base+55) []).getD 6 0=2)
    (hOne : (rows.getD (base+61) []).getD 5 0=1) :
    OriginalProfile width rows base := by
  obtain ⟨z,v,a0,b0,c0,d0,e0,f0,g0,h0,old⟩ :=
    Terminal56SixSixteenSixteenTwoOneNinth.caps_phase56_six_sixteen_sixteen_two_one_ninth_profile
      width rows hc base hb h56 h16 hSixteen hTwo hOne
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤10) old.width_ten
  have entry61 : (rows.getD (base+61) []).take 6=[7,6,8,14,8,1] := by
    have h := congrArg (List.take 6) (old.q61.trans old.late.2.2.2.2.2.2.1)
    simpa only [List.take_take,Nat.min_eq_left (by decide : 6≤7)] using h
  have ports61 := edge_ports width (base+61) _ _
    (actual_edge width rows hc (base+61) (by omega))
  have cut61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 6=0 := by
    have bound := ports61.2.2.2.2.1 6
    have notOne : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 6≠1 := by
      intro one
      have seven := old.prior.cut61_iff.mp one
      omega
    omega
  obtain ⟨y,a,b,c,d,k,future⟩ :=
    caps_phase61_fourteen_eight_one_seventh_profile
      width rows hc base hb hw7 entry61 cut61
  have uval := take_value _ _ 6 4 (by decide) future.q65
  have xval := take_value _ _ 6 5 (by decide) future.q65
  have actualSelection : Selected
      ((rows.getD (base+61) []).getD 6 0)
      (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 7)
      (highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 7)
      ((rows.getD (base+65) []).getD 4 0)
      ((rows.getD (base+65) []).getD 5 0) := by
    simpa only [future.yval,future.acut,future.ccut,←uval,←xval] using future.selected
  have seventh61 : (rows.getD (base+61) []).getD 6 0∈[0,5,6,7,8] := by
    have oldDomain := old.seventh61
    have newDomain := actualSelection.1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at oldDomain newDomain ⊢
    omega
  have seven_arm : (rows.getD (base+65) []).getD 4 0=7 →
      (rows.getD (base+61) []).getD 6 0=8 ∧
      highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 7=0 ∧
      highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 7=1 ∧
      (rows.getD (base+65) []).getD 5 0∈[11,12] := by
    intro high
    have oldDomain := old.seventh61
    have chosen := actualSelection.2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at oldDomain chosen ⊢
    omega
  exact {
    prior := ⟨z,v,a0,b0,c0,d0,e0,f0,g0,h0,old⟩
    future := ⟨y,a,b,c,d,k,future⟩
    seventh61 := seventh61
    seven_arm := seven_arm }

theorem caps_phase56_six_sixteen_sixteen_two_one_seventh_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hTwo : (rows.getD (base+55) []).getD 6 0=2)
    (hOne : (rows.getD (base+61) []).getD 5 0=1) :
    (rows.getD (base+61) []).getD 6 0∈[0,5,6,7,8] ∧
    ((rows.getD (base+65) []).getD 4 0=7 →
      (rows.getD (base+61) []).getD 6 0=8 ∧
      highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 7=0 ∧
      highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 7=1 ∧
      (rows.getD (base+65) []).getD 5 0∈[11,12]) := by
  have p := caps_phase56_six_sixteen_sixteen_two_one_seventh_profile
    width rows hc base hb h56 h16 hSixteen hTwo hOne
  exact ⟨p.seventh61,p.seven_arm⟩

#print axioms caps_phase61_fourteen_eight_one_seventh_profile
#print axioms caps_phase56_six_sixteen_sixteen_two_one_seventh_profile
#print axioms caps_phase56_six_sixteen_sixteen_two_one_seventh_values
end W20ScalarT240.Terminal61FourteenEightOneSeventh
