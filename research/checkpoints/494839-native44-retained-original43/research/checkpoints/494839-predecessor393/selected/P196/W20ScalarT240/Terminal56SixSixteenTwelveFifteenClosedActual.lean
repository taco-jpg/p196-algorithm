import Lean
import P196.W20ScalarT240.Terminal56SixSixteenTwelveFifteenClosedAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenTwelveFifteenBackwardActual
import P196.W20ScalarT240.ShiftedColumnTrap

namespace W20ScalarT240.Terminal56SixSixteenTwelveFifteenClosed
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
private abbrev actual_edge := p196TwelveHelper0
private abbrev phase_lt := p196TwelveHelper1
private abbrev actual_forward := p196TwelveHelper3
private abbrev take_value := p196TwelveHelper4
private abbrev take_succ_getD := p196TwelveHelper5
private abbrev actual_cut := p196TwelveHelper6
private abbrev actual_extend := p196TwelveFifteenExtend
elab "p196FifteenClosedShiftedCell" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.ShiftedColumnTrap
    `W20ScalarT240.ShiftedColumnTrap.shifted_cell)
private abbrev shifted_cell := p196FifteenClosedShiftedCell

theorem caps_phase56_six_sixteen_twelve_fifteen_profile_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n m l : Fin 19) (P Q R : Fin 2)
    (p : Terminal56SixSixteenTwelveFifteenBackward.ActualProfile
      width rows base n m l P Q R) : False := by
  obtain ⟨s,r,K,A,B,C,D,future⟩ := p.prior
  obtain ⟨c57,d58,e59,f60,prior⟩ := future.prior
  obtain ⟨j,x,a,b,c,A53,C54,y,t,z,history⟩ := prior.prior.prior
  have source := history.prior
  have hw9 : 9≤width := p.width_nine
  have hw8 : 8≤width := Nat.le_trans (by decide : 8≤9) hw9
  have tCases : t=2 ∨ t=11 := by
    have selected := p.preimages
    rw [←source.tval] at selected
    rcases selected with first | second
    · exact Or.inl first.2.2.1
    · exact Or.inr second.2.2.1
  have ports54 := edge_ports width (base+54) _ _
    (actual_edge width rows hc (base+54) (by omega))
  have q54eight : (rows.getD (base+54) []).take 8=
      Terminal56SixSixteenSixthSource.source54 j ++ [10,t,m.val] := by
    rw [take_succ_getD _ 7 (by rw [ports54.1]; omega),source.q54,←p.mval]
    simp only [List.append_assoc]
  obtain ⟨a54,a54cut,out54⟩ := actual_forward width rows hc base hb
    54 (by decide) 8 (by decide) hw8 8 (by decide)
  change (rows.getD (base+55) []).take 8=
    (step 54 ((rows.getD (base+54) []).take 8) a54.val).take 8 at out54
  rw [q54eight] at out54
  have eqQ : a54.val=Q.val := a54cut.trans p.Qcut.symm
  have value55 : (rows.getD (base+55) []).getD 7 0=11 :=
    take_value _ [7,6,3,5,8,6,3,11] 8 7 (by decide) p.q55
  have image54 : 11=(m.val+(t+1)/10)%10+
      (t+(m.val+Q.val)/10)%10 := by
    have cell := value55.symm.trans
      ((take_value _ _ 8 7 (by decide) out54).trans
        (Terminal56SixSixteenTwelveFifteenBackward.coordinate54 j t m.val a54.val))
    simpa only [eqQ] using cell
  have high54 : 8≤(m.val+Q.val)%10 :=
    eighth54_high_lower t m.val Q.val tCases
      (Nat.le_of_lt_succ m.isLt) (Nat.le_of_lt_succ Q.isLt) image54
  have edge54 := actual_edge width rows hc (base+54) (by omega)
  have next54 : (base+54+1)%240=base+55 := by omega
  rw [next54] at edge54
  have clock54 : clock (base+54)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advance54 : advance (base+54)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have ninth55 := shifted_cell width (base+54) _ _ edge54 clock54 advance54
    8 (by decide) (by omega)
  have high54digit : highDigitAt (rows.getD (base+54) [])
      (scalarCarry (base+54)) 7=(m.val+Q.val)%10 := by
    rw [highDigitAt_eq _ _ 7 (by rw [ports54.1]; omega),←p.mval,←p.Qcut]
  have lower55 : 8≤(rows.getD (base+55) []).getD 8 0 := by
    rw [ninth55]
    change 8≤lowDigitAt (rows.getD (base+54) [])
      (leftLow (base+54) (cut (base+54))) 8+
      highDigitAt (rows.getD (base+54) []) (scalarCarry (base+54)) 7
    rw [high54digit]
    omega
  obtain ⟨Z,Zval,q55nine⟩ := actual_extend width rows hc (base+55)
    (by omega) 8 hw9 _ p.q55
  change (rows.getD (base+55) []).take 9=[7,6,3,5,8,6,3,11,Z.val] at q55nine
  obtain ⟨V,Vval,q56nine⟩ := actual_extend width rows hc (base+56)
    (by omega) 8 hw9 _ p.q56
  change (rows.getD (base+56) []).take 9=[14,12,6,10,16,12,7,2,V.val] at q56nine
  obtain ⟨W,Wval,q57eight⟩ := actual_extend width rows hc (base+57)
    (by omega) 7 hw8 _ future.q57
  change (rows.getD (base+57) []).take 8=[8,9,7,8,10,10,9,W.val] at q57eight
  obtain ⟨a55,a55cut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 9 (by decide) hw9 9 (by decide)
  change (rows.getD (base+56) []).take 9=
    (step 55 ((rows.getD (base+55) []).take 9) a55.val).take 9 at out55
  rw [q55nine] at out55
  have image56 : V.val=(Z.val+1)%10+(Z.val+a55.val)%10 :=
    Vval.trans ((take_value _ _ 9 8 (by decide) out55).trans
      (coordinate55_ninth Z.val a55.val))
  have rec55 := actual_cut width rows hc (base+55) (by omega) 8 hw9
    [7,6,3,5,8,6,3,11,Z.val] q55nine a55 a55cut
  change highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 8=
    (Z.val+a55.val)/10 at rec55
  have gate55 : (Z.val+a55.val)/10=0 := rec55.symm.trans p.cut55_eight
  obtain ⟨b56,b56cut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 9 (by decide) hw9 8 (by decide)
  change (rows.getD (base+57) []).take 8=
    (step 56 ((rows.getD (base+56) []).take 9) b56.val).take 8 at out56
  rw [q56nine] at out56
  have image57 : W.val=V.val%10+(2+(V.val+b56.val)/10)%10 :=
    Wval.trans ((take_value _ _ 8 7 (by decide) out56).trans
      (coordinate56_eighth V.val b56.val))
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc (base+57) (by omega))
  let c57fresh : Fin 2 :=
    ⟨highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 8,
      Nat.lt_succ_of_le (ports57.2.2.2.2.1 8)⟩
  have c57cut : c57fresh.val=
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 8 := rfl
  have rec57 := actual_cut width rows hc (base+57) (by omega) 7 hw8
    [8,9,7,8,10,10,9,W.val] q57eight c57fresh c57cut
  change highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7=
    (W.val+c57fresh.val)/10 at rec57
  have gate57 : (W.val+c57fresh.val)/10=0 :=
    rec57.symm.trans future.cut57seven
  have lower : 8≤Z.val := by rw [Zval]; exact lower55
  exact low_ninth_pair_excluded Z.val a55.val V.val b56.val W.val c57fresh.val
    (Nat.le_of_lt_succ a55.isLt) (Nat.le_of_lt_succ b56.isLt)
    (Nat.le_of_lt_succ c57fresh.isLt) lower gate55 image56 image57 gate57

theorem caps_phase56_six_sixteen_twelve_fifteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (h61 : (rows.getD (base+61) []).getD 4 0=15) : False := by
  obtain ⟨n,m,l,P,Q,R,p⟩ :=
    Terminal56SixSixteenTwelveFifteenBackward.caps_phase56_six_sixteen_twelve_fifteen_backward_profile
      width rows hc base hb h56 h16 h12 h61
  exact caps_phase56_six_sixteen_twelve_fifteen_profile_excluded
    width rows hc base hb n m l P Q R p

#print axioms caps_phase56_six_sixteen_twelve_fifteen_profile_excluded
#print axioms caps_phase56_six_sixteen_twelve_fifteen_excluded
end W20ScalarT240.Terminal56SixSixteenTwelveFifteenClosed
