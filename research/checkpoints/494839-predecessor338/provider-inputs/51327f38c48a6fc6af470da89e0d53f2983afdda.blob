import P196.W20ScalarT240.Terminal25TwoEightClosedAlgebra
import P196.W20ScalarT240.Terminal25TwoNineClosedActual
import P196.W20ScalarT240.Terminal37TripleFutureActual
import P196.W20ScalarT240.MovingColumnDualTrap

namespace W20ScalarT240.Terminal25TwoEightClosed
open ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤37) : base+s<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hq : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun t : List Nat => t.getD i 0) hq
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem offset_three (x k : Nat) (lo : k≤x) (hi : x≤k+2) :
    x-k<3 ∧ x=k+(x-k) := by omega

private theorem one_of_nonzero (x : Nat) (hx : x≤1) (hn : x≠0) : x=1 := by omega

theorem caps_phase33_pair_three_cut_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (q33 : (rows.getD (base+33) []).take 2=[10,3]) :
    CutProfile ((rows.getD (base+33) []).getD 2 0)
      (highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 3) := by
  obtain ⟨u,v,x,a,b,c,d,h,p⟩ :=
    Terminal33TripleFuture.caps_phase33_triple_profile width rows hc base hb
  have old_second : (rows.getD (base+33) []).getD 1 0=1+4*u.val+2*v.val :=
    take_value _ _ 3 1 (by decide) p.q33
  have new_second : (rows.getD (base+33) []).getD 1 0=3 :=
    take_value _ _ 2 1 (by decide) q33
  have chosen := tail_cut_profile u.val v.val x.val a.val c.val h.val _ _ _
    (old_second.symm.trans new_second) p.reduced.2.2
  simpa only [p.xval,p.acut] using chosen

theorem caps_phase33_six_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (q33 : (rows.getD (base+33) []).take 3=[10,3,6]) :
    highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 3=1 ∧
    highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 3=1 ∧
    highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 2=0 := by
  obtain ⟨u,v,x,a,b,c,d,h,p⟩ :=
    Terminal33TripleFuture.caps_phase33_triple_profile width rows hc base hb
  have old_second : (rows.getD (base+33) []).getD 1 0=1+4*u.val+2*v.val :=
    take_value _ _ 3 1 (by decide) p.q33
  have new_second : (rows.getD (base+33) []).getD 1 0=3 :=
    take_value _ _ 3 1 (by decide) q33
  have third : x.val=6 := p.xval.trans (take_value _ _ 3 2 (by decide) q33)
  have tail := p.reduced.2.2
  rw [third] at tail
  have chosen := six_ports u.val v.val a.val c.val h.val _ _ _
    (old_second.symm.trans new_second) tail
  exact ⟨p.acut.symm.trans chosen.1,p.ccut.symm.trans chosen.2.1,
    p.hcut.symm.trans chosen.2.2⟩

theorem caps_phase33_six_thirteen_high_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (q33 : (rows.getD (base+33) []).take 4=[10,3,6,13])
    (cut33 : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4=1) :
    False := by
  have small33 : (rows.getD (base+33) []).take 3=[10,3,6] := by
    have crop := congrArg (List.take 3) q33
    simpa only [List.take_take] using crop
  have ports := caps_phase33_six_ports width rows hc base hb small33
  obtain ⟨a,acut,e33⟩ := caps_forward_prefix width rows hc base hb
    33 (by decide) 4 (by decide) (Nat.le_trans (by decide) hw) 4 (by decide)
  have q34 : (rows.getD (base+34) []).take 4=four34 a := by
    change (rows.getD (base+34) []).take 4=
      (step 33 ((rows.getD (base+33) []).take 4) a.val).take 4 at e33
    simpa only [q33,four34] using e33
  obtain ⟨b,bcut,e34⟩ := caps_forward_prefix width rows hc base hb
    34 (by decide) 4 (by decide) (Nat.le_trans (by decide) hw) 4 (by decide)
  have q35 : (rows.getD (base+35) []).take 4=four35 a b := by
    change (rows.getD (base+35) []).take 4=
      (step 34 ((rows.getD (base+34) []).take 4) b.val).take 4 at e34
    simpa only [q34,four35] using e34
  obtain ⟨c,ccut,e35⟩ := caps_forward_prefix width rows hc base hb
    35 (by decide) 4 (by decide) (Nat.le_trans (by decide) hw) 4 (by decide)
  have q36 : (rows.getD (base+36) []).take 4=four36 a b c := by
    change (rows.getD (base+36) []).take 4=
      (step 35 ((rows.getD (base+35) []).take 4) c.val).take 4 at e35
    simpa only [q35,four36] using e35
  obtain ⟨d,dcut,e36⟩ := caps_forward_prefix width rows hc base hb
    36 (by decide) 4 (by decide) (Nat.le_trans (by decide) hw) 3 (by decide)
  have q37 : (rows.getD (base+37) []).take 3=three37 a b c d := by
    change (rows.getD (base+37) []).take 3=
      (step 36 ((rows.getD (base+36) []).take 4) d.val).take 3 at e36
    simpa only [q36,three37] using e36
  have acut33 : a.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4 := acut
  have ae : a=(1:Fin 2) := Fin.ext (acut33.trans cut33)
  have value37 : (rows.getD (base+37) []).getD 2 0=6+c.val := by
    have value := take_value _ _ 3 2 (by decide) q37
    rw [ae] at value
    exact value.trans (high_thirteen_small b c d)
  have cover := Terminal37TripleFuture.caps_phase37_third_cover width rows hc base hb
  rw [ports.2.2,value37] at cover
  exact six_seven_not_cover c.val (Nat.le_of_lt_succ c.isLt) cover

theorem caps_phase29_fourteen_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (q29 : (rows.getD (base+29) []).take 5=[17,11,12,14,9]) : False := by
  obtain ⟨a,acut,e29⟩ := caps_forward_prefix width rows hc base hb
    29 (by decide) 5 (by decide) (Nat.le_trans (by decide) hw) 5 (by decide)
  have q30 : (rows.getD (base+30) []).take 5=five30 a := by
    change (rows.getD (base+30) []).take 5=
      (step 29 ((rows.getD (base+29) []).take 5) a.val).take 5 at e29
    simpa only [q29,five30] using e29
  obtain ⟨b,bcut,e30⟩ := caps_forward_prefix width rows hc base hb
    30 (by decide) 5 (by decide) (Nat.le_trans (by decide) hw) 5 (by decide)
  have q31 : (rows.getD (base+31) []).take 5=five31 a b := by
    change (rows.getD (base+31) []).take 5=
      (step 30 ((rows.getD (base+30) []).take 5) b.val).take 5 at e30
    simpa only [q30,five31] using e30
  obtain ⟨c,ccut,e31⟩ := caps_forward_prefix width rows hc base hb
    31 (by decide) 5 (by decide) (Nat.le_trans (by decide) hw) 5 (by decide)
  have q32 : (rows.getD (base+32) []).take 5=five32 a b c := by
    change (rows.getD (base+32) []).take 5=
      (step 31 ((rows.getD (base+31) []).take 5) c.val).take 5 at e31
    simpa only [q31,five32] using e31
  obtain ⟨d,dcut,e32⟩ := caps_forward_prefix width rows hc base hb
    32 (by decide) 5 (by decide) (Nat.le_trans (by decide) hw) 4 (by decide)
  have q33 : (rows.getD (base+33) []).take 4=four33 a b c d := by
    change (rows.getD (base+33) []).take 4=
      (step 32 ((rows.getD (base+32) []).take 5) d.val).take 4 at e32
    simpa only [q32,four33] using e32
  have ports31 := edge_ports width (base+31) _ _
    (actual_edge width rows hc (base+31) (phase_lt base 31 hb (by decide)))
  have ccut31 : c.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 5 := ccut
  have val31four : (rows.getD (base+31) []).getD 3 0=(five31 a b).getD 3 0 :=
    take_value _ _ 5 3 (by decide) q31
  have val31five : (rows.getD (base+31) []).getD 4 0=(five31 a b).getD 4 0 :=
    take_value _ _ 5 4 (by decide) q31
  have rec31four : highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 4=
      ((five31 a b).getD 4 0+c.val)/10 := by
    have rr := highCarryAt_eq (rows.getD (base+31) []) (scalarCarry (base+31)) 4
      (by rw [ports31.1]; exact Nat.lt_of_lt_of_le (by decide : 4<5) hw)
    rw [val31five,←ccut31] at rr
    exact rr
  have rec31three := highCarryAt_eq (rows.getD (base+31) []) (scalarCarry (base+31)) 3
    (by rw [ports31.1]; exact Nat.lt_of_lt_of_le (by decide : 3<5) hw)
  rw [val31four,rec31four] at rec31three
  have gate31 : ((five31 a b).getD 3 0+((five31 a b).getD 4 0+c.val)/10)/10=1 :=
    rec31three.symm.trans (Terminal29TripleFuture.caps_phase31_cut3_one width rows hc base hb)
  have pair33 : (rows.getD (base+33) []).take 2=[10,3] := by
    have crop := congrArg (List.take 2) q33
    simpa only [List.take_take,middle_nine_pair a b c d gate31] using crop
  have chosen := caps_phase33_pair_three_cut_profile width rows hc base hb pair33
  have ports33 := edge_ports width (base+33) _ _
    (actual_edge width rows hc (base+33) (phase_lt base 33 hb (by decide)))
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4,
    Nat.lt_succ_of_le (ports33.2.2.2.2.1 4)⟩
  have ecut : e.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4 := rfl
  have val33three : (rows.getD (base+33) []).getD 2 0=(four33 a b c d).getD 2 0 :=
    take_value _ _ 4 2 (by decide) q33
  have val33four : (rows.getD (base+33) []).getD 3 0=(four33 a b c d).getD 3 0 :=
    take_value _ _ 4 3 (by decide) q33
  have rec33 := highCarryAt_eq (rows.getD (base+33) []) (scalarCarry (base+33)) 3
    (by rw [ports33.1]; exact Nat.lt_of_lt_of_le (by decide : 3<5) hw)
  rw [val33four,←ecut] at rec33
  rw [val33three,rec33] at chosen
  exact middle_nine_excluded a b c d e gate31 chosen

theorem caps_phase29_eight_eleven_twelve_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (d e : Fin 2)
    (q29 : (rows.getD (base+29) []).take 6=[17,11,12,14,8,11+d.val])
    (cut29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 6=e.val)
    (notBoth : ¬(d.val=1 ∧ e.val=1)) : False := by
  obtain ⟨a,acut,e29⟩ := caps_forward_prefix width rows hc base hb
    29 (by decide) 6 (by decide) hw 6 (by decide)
  have acut29 : a.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 6 := acut
  have ae : a=e := Fin.ext (acut29.trans cut29)
  have q30 : (rows.getD (base+30) []).take 6=end30 d e := by
    change (rows.getD (base+30) []).take 6=
      (step 29 ((rows.getD (base+29) []).take 6) a.val).take 6 at e29
    simpa only [q29,ae,end30] using e29
  obtain ⟨f,fcut,e30⟩ := caps_forward_prefix width rows hc base hb
    30 (by decide) 6 (by decide) (Nat.le_trans (by decide) hw) 6 (by decide)
  have q31 : (rows.getD (base+31) []).take 6=end31 d e f := by
    change (rows.getD (base+31) []).take 6=
      (step 30 ((rows.getD (base+30) []).take 6) f.val).take 6 at e30
    simpa only [q30,end31] using e30
  obtain ⟨g,gcut,e31⟩ := caps_forward_prefix width rows hc base hb
    31 (by decide) 6 (by decide) (Nat.le_trans (by decide) hw) 6 (by decide)
  have q32 : (rows.getD (base+32) []).take 6=end32 d e f g := by
    change (rows.getD (base+32) []).take 6=
      (step 31 ((rows.getD (base+31) []).take 6) g.val).take 6 at e31
    simpa only [q31,end32] using e31
  obtain ⟨h,hcut,e32⟩ := caps_forward_prefix width rows hc base hb
    32 (by decide) 6 (by decide) (Nat.le_trans (by decide) hw) 5 (by decide)
  have q33 : (rows.getD (base+33) []).take 5=end33 d e f g h := by
    change (rows.getD (base+33) []).take 5=
      (step 32 ((rows.getD (base+32) []).take 6) h.val).take 5 at e32
    simpa only [q32,end33] using e32
  have selected := end_prefix d e f g h notBoth
  have q33four : (rows.getD (base+33) []).take 4=[10,3,6,13] := by
    have crop := congrArg (List.take 4) q33
    simpa only [List.take_take,selected.1] using crop
  have ports33 := edge_ports width (base+33) _ _
    (actual_edge width rows hc (base+33) (phase_lt base 33 hb (by decide)))
  have val33 : (rows.getD (base+33) []).getD 4 0=(end33 d e f g h).getD 4 0 :=
    take_value _ _ 5 4 (by decide) q33
  have lower : 11≤(rows.getD (base+33) []).getD 4 0 := by
    rw [val33]
    exact selected.2
  have rec33 := highCarryAt_eq (rows.getD (base+33) []) (scalarCarry (base+33)) 4
    (by rw [ports33.1]; exact Nat.lt_of_lt_of_le (by decide : 4<6) hw)
  have cut33 : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4=1 :=
    large_cut_one _ _ _ lower (ports33.2.2.2.2.1 4) rec33
  exact caps_phase33_six_thirteen_high_excluded width rows hc base hb
    (Nat.le_trans (by decide) hw) q33four cut33

private theorem moving24_phases (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+24)-1=base+23 ∧ (base+23+1)%240=base+24 ∧
    (base+24+1)%240=base+25 ∧ base+23<240 ∧ base+24<240 ∧
    clock ((base+24)-1)=0 ∧ advance ((base+24)-1)≠1 ∧
    clock (base+24)=1 ∧ advance (base+24)=1 := by
  rcases hb with rfl | rfl | rfl <;> decide

theorem caps_phase24_fifteen_nine_low_target_high
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (q24 : (rows.getD (base+24) []).take 8=[14,3,18,10,9,11,15,9])
    (cut24 : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 8=0) :
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 7=1 := by
  obtain ⟨prev,next23,next24,lt23,lt24,clockA,advanceA,clockB,advanceB⟩ :=
    moving24_phases base hb
  have edgeA0 := actual_edge width rows hc (base+23) lt23
  have edgeA : edgeB width ((base+24)-1) (rows.getD (base+23) [])
      (rows.getD (base+24) [])=true := by
    simpa only [prev,next23] using edgeA0
  have edgeB0 := actual_edge width rows hc (base+24) lt24
  have edgeB' : edgeB width (base+24) (rows.getD (base+24) [])
      (rows.getD (base+25) [])=true := by
    simpa only [next24] using edgeB0
  have lo : lowCarryAt (rows.getD (base+24) [])
      (leftLow (base+24) (cut (base+24))) 8=1 := by
    change (norm ((rows.getD (base+24) []).take 8)
      (leftLow (base+24) (cut (base+24)))).2=1
    rw [q24]
    exact low24 _ (leftLow_le_one _ _)
  have ports24 := edge_ports width (base+24) _ _ edgeB'
  have value24 : (rows.getD (base+24) []).getD 7 0=9 :=
    take_value _ _ 8 7 (by decide) q24
  have prevB : highDigitAt (rows.getD (base+24) []) (scalarCarry (base+24)) 7=9 := by
    rw [highDigitAt_eq _ _ 7
      (by rw [ports24.1]; exact Nat.lt_of_lt_of_le (by decide) hw)]
    change ((rows.getD (base+24) []).getD 7 0+
      highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 8)%10=9
    rw [value24,cut24]
  have ne : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 7≠0 := by
    intro hz
    have nextCut : highCarryAt (rows.getD (base+25) [])
        (scalarCarry ((base+24+1)%240)) (8-1)=0 := by
      simpa only [next24] using hz
    exact MovingColumnDualTrap.moving_no_dual_trap width (base+24)
      (rows.getD (base+23) []) (rows.getD (base+24) []) (rows.getD (base+25) [])
      edgeA edgeB' clockA advanceA clockB advanceB
      8 (by decide) hw lo cut24 nextCut prevB
  have ports25 := edge_ports width (base+25) _ _
    (actual_edge width rows hc (base+25) (phase_lt base 25 hb (by decide)))
  exact one_of_nonzero _ (ports25.2.2.2.2.1 7) ne

private theorem moving28_phases (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+28)-1=base+27 ∧ (base+27+1)%240=base+28 ∧
    (base+28+1)%240=base+29 ∧ base+27<240 ∧ base+28<240 ∧
    clock ((base+28)-1)=0 ∧ advance ((base+28)-1)≠1 ∧
    clock (base+28)=1 ∧ advance (base+28)=1 := by
  rcases hb with rfl | rfl | rfl <;> decide

theorem caps_phase28_two_nine_high_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (q28 : (rows.getD (base+28) []).take 7=[9,7,13,8,15,2,9])
    (cut28 : highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 7=1)
    (cut29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 6=1) :
    False := by
  obtain ⟨prev,next27,next28,lt27,lt28,clockA,advanceA,clockB,advanceB⟩ :=
    moving28_phases base hb
  have edgeA0 := actual_edge width rows hc (base+27) lt27
  have edgeA : edgeB width ((base+28)-1) (rows.getD (base+27) [])
      (rows.getD (base+28) [])=true := by
    simpa only [prev,next27] using edgeA0
  have edgeB0 := actual_edge width rows hc (base+28) lt28
  have edgeB' : edgeB width (base+28) (rows.getD (base+28) [])
      (rows.getD (base+29) [])=true := by
    simpa only [next28] using edgeB0
  have lo : lowCarryAt (rows.getD (base+28) [])
      (leftLow (base+28) (cut (base+28))) 7=0 := by
    change (norm ((rows.getD (base+28) []).take 7)
      (leftLow (base+28) (cut (base+28)))).2=0
    rw [q28]
    exact low28 _ (leftLow_le_one _ _)
  have ports28 := edge_ports width (base+28) _ _ edgeB'
  have value28 : (rows.getD (base+28) []).getD 6 0=9 :=
    take_value _ _ 7 6 (by decide) q28
  have prevB : highDigitAt (rows.getD (base+28) []) (scalarCarry (base+28)) 6=0 := by
    rw [highDigitAt_eq _ _ 6
      (by rw [ports28.1]; exact Nat.lt_of_lt_of_le (by decide) hw)]
    change ((rows.getD (base+28) []).getD 6 0+
      highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 7)%10=0
    rw [value28,cut28]
  have nextCut : highCarryAt (rows.getD (base+29) [])
      (scalarCarry ((base+28+1)%240)) (7-1)=1 := by
    simpa only [next28] using cut29
  exact MovingColumnTrap.moving_no_trap width (base+28)
    (rows.getD (base+27) []) (rows.getD (base+28) []) (rows.getD (base+29) [])
    edgeA edgeB' clockA advanceA clockB advanceB
    7 (by decide) hw lo cut28 nextCut prevB

theorem caps_low11_phase13_seven_eleven_nine_two_eight_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=9)
    (height : (rows.getD (base+25) []).getD 5 0=8) : False := by
  obtain ⟨hw,oldProfile,_selected⟩ :=
    Terminal25TwoSixth.caps_low11_phase13_seven_eleven_nine_two_refined
      width rows hc base hb k11 hentry hfifth hsixth hcut heighth
  obtain ⟨p,q,r,s,j,u,v,w,h,prior,rest⟩ := oldProfile
  have value25 : (rows.getD (base+25) []).getD 5 0=
      7+2*(Terminal13NineReturnTwo.mode p r).val+w.val :=
    take_value _ _ 6 5 (by decide) prior.q25fixed
  have modes := eight_mode (Terminal13NineReturnTwo.mode p r) w (value25.symm.trans height)
  have cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 7=1 :=
    prior.gcut.symm.trans modes.2
  have early21 := prior.early.q21.trans (Terminal13NineReturnTwo.early_rows p q r s).2.2.2
  have bounds := mode_zero_range p r s modes.1
  have offset := offset_three (Terminal13NineReturnTwo.eighth21 p r s) 11 bounds.1 bounds.2
  let N : Fin 3 := ⟨Terminal13NineReturnTwo.eighth21 p r s-11,offset.1⟩
  have eN : Terminal13NineReturnTwo.eighth21 p r s=11+N.val := offset.2
  have q21 : (rows.getD (base+21) []).take 8=[9,5,13,8,14,16,10,11+N.val] := by
    simpa only [modes.1,eN] using early21
  obtain ⟨j21,j21cut,e21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 8 (by decide) (Nat.le_trans (by decide) hw) 8 (by decide)
  have q22 : (rows.getD (base+22) []).take 8=eight22 N j21 := by
    change (rows.getD (base+22) []).take 8=
      (step 21 ((rows.getD (base+21) []).take 8) j21.val).take 8 at e21
    simpa only [q21,eight22] using e21
  obtain ⟨b22,b22cut,e22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 8 (by decide) (Nat.le_trans (by decide) hw) 8 (by decide)
  have q23 : (rows.getD (base+23) []).take 8=eight23 N j21 b22 := by
    change (rows.getD (base+23) []).take 8=
      (step 22 ((rows.getD (base+22) []).take 8) b22.val).take 8 at e22
    simpa only [q22,eight23] using e22
  obtain ⟨c23,c23cut,e23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 8 (by decide) (Nat.le_trans (by decide) hw) 8 (by decide)
  have q24 : (rows.getD (base+24) []).take 8=eight24 N j21 b22 c23 := by
    change (rows.getD (base+24) []).take 8=
      (step 23 ((rows.getD (base+23) []).take 8) c23.val).take 8 at e23
    simpa only [q23,eight24] using e23
  obtain ⟨d24,d24cut,e24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 8 (by decide) (Nat.le_trans (by decide) hw) 7 (by decide)
  have q25 : (rows.getD (base+25) []).take 7=seven25 N j21 b22 c23 d24 := by
    change (rows.getD (base+25) []).take 7=
      (step 24 ((rows.getD (base+24) []).take 8) d24.val).take 7 at e24
    simpa only [q24,seven25] using e24
  have ports23 := edge_ports width (base+23) _ _
    (actual_edge width rows hc (base+23) (phase_lt base 23 hb (by decide)))
  have ccut23 : c23.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 8 := c23cut
  have value23 : (rows.getD (base+23) []).getD 7 0=(eight23 N j21 b22).getD 7 0 :=
    take_value _ _ 8 7 (by decide) q23
  have rec23 := highCarryAt_eq (rows.getD (base+23) []) (scalarCarry (base+23)) 7
    (by rw [ports23.1]; exact Nat.lt_of_lt_of_le (by decide : 7<11) hw)
  rw [value23,←ccut23] at rec23
  have gate23 : ((eight23 N j21 b22).getD 7 0+c23.val)/10=1 := rec23.symm.trans cut23
  have up := incoming_eight N j21 b22 c23 d24 gate23
  have offsetR := offset_three ((seven25 N j21 b22 c23 d24).getD 6 0) 5 up.1 up.2.1
  let R : Fin 3 := ⟨(seven25 N j21 b22 c23 d24).getD 6 0-5,offsetR.1⟩
  have off : (seven25 N j21 b22 c23 d24).getD 6 0=5+R.val := offsetR.2
  have r25 : (rows.getD (base+25) []).take 7=[8,12,10,1,2,8,5+R.val] := by
    have fixed := q25.trans up.2.2.1
    simpa only [off] using fixed
  obtain ⟨a25,a25cut,e25⟩ := caps_forward_prefix width rows hc base hb
    25 (by decide) 7 (by decide) (Nat.le_trans (by decide) hw) 7 (by decide)
  have r26 : (rows.getD (base+26) []).take 7=seven26 R a25 := by
    change (rows.getD (base+26) []).take 7=
      (step 25 ((rows.getD (base+25) []).take 7) a25.val).take 7 at e25
    simpa only [r25,seven26] using e25
  obtain ⟨b26,b26cut,e26⟩ := caps_forward_prefix width rows hc base hb
    26 (by decide) 7 (by decide) (Nat.le_trans (by decide) hw) 7 (by decide)
  have r27 : (rows.getD (base+27) []).take 7=seven27 R a25 b26 := by
    change (rows.getD (base+27) []).take 7=
      (step 26 ((rows.getD (base+26) []).take 7) b26.val).take 7 at e26
    simpa only [r26,seven27] using e26
  obtain ⟨c27,c27cut,e27⟩ := caps_forward_prefix width rows hc base hb
    27 (by decide) 7 (by decide) (Nat.le_trans (by decide) hw) 7 (by decide)
  have r28 : (rows.getD (base+28) []).take 7=seven28 R a25 b26 c27 := by
    change (rows.getD (base+28) []).take 7=
      (step 27 ((rows.getD (base+27) []).take 7) c27.val).take 7 at e27
    simpa only [r27,seven28] using e27
  obtain ⟨d28,d28cut,e28⟩ := caps_forward_prefix width rows hc base hb
    28 (by decide) 7 (by decide) (Nat.le_trans (by decide) hw) 6 (by decide)
  have r29 : (rows.getD (base+29) []).take 6=six29 R a25 b26 c27 d28 := by
    change (rows.getD (base+29) []).take 6=
      (step 28 ((rows.getD (base+28) []).take 7) d28.val).take 6 at e28
    simpa only [r28,six29] using e28
  have q29five : (rows.getD (base+29) []).take 5=(six29 R a25 b26 c27 d28).take 5 := by
    have crop := congrArg (List.take 5) r29
    simpa only [List.take_take] using crop
  have alternatives := return_choice R a25 b26 c27 d28
  have low : (six29 R a25 b26 c27 d28).take 5=[17,11,12,14,8] := by
    rcases alternatives.1 with low | high
    · exact low
    · exact False.elim (caps_phase29_fourteen_nine_excluded width rows hc base hb
        (Nat.le_trans (by decide) hw) (q29five.trans high))
  have rzero : R.val=0 := alternatives.2 low
  have rz : R=(0:Fin 3) := Fin.ext rzero
  have valueFive : (seven25 N j21 b22 c23 d24).getD 6 0=5 :=
    off.trans (congrArg (fun x : Nat => 5+x) rzero)
  have incomingFixed := up.2.2.2 valueFive
  have fixed24 : (rows.getD (base+24) []).take 8=[14,3,18,10,9,11,15,9] :=
    q24.trans incomingFixed.2
  have cut24 : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 8=0 :=
    d24cut.symm.trans incomingFixed.1
  have cut25 := caps_phase24_fifteen_nine_low_target_high width rows hc base hb
    (Nat.le_trans (by decide) hw) fixed24 cut24
  have acut25 : a25.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 7 := a25cut
  have az : a25=(1:Fin 2) := Fin.ext (acut25.trans cut25)
  have fixed := return_one b26 c27 d28 (by simpa only [rz,az] using low)
  have fixed28 : (rows.getD (base+28) []).take 7=[9,7,13,8,15,2,9] := by
    have actual := r28
    rw [rz,az] at actual
    exact actual.trans fixed.2.1
  have fixed29 : (rows.getD (base+29) []).take 6=[17,11,12,14,8,11+d28.val] := by
    have actual := r29
    rw [rz,az] at actual
    exact actual.trans fixed.2.2
  have ports29 := edge_ports width (base+29) _ _
    (actual_edge width rows hc (base+29) (phase_lt base 29 hb (by decide)))
  let h29 : Fin 2 := ⟨highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 6,
    Nat.lt_succ_of_le (ports29.2.2.2.2.1 6)⟩
  have hcut29 : h29.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 6 := rfl
  have dcut28 : d28.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 7 := d28cut
  have notBoth : ¬(d28.val=1 ∧ h29.val=1) := by
    rintro ⟨hd,he⟩
    exact caps_phase28_two_nine_high_excluded width rows hc base hb
      (Nat.le_trans (by decide) hw) fixed28
      (dcut28.symm.trans hd) (hcut29.symm.trans he)
  exact caps_phase29_eight_eleven_twelve_excluded width rows hc base hb
    (Nat.le_trans (by decide) hw) d28 h29 fixed29 hcut29.symm notBoth

theorem caps_low11_phase13_seven_eleven_nine_two_seven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=9) :
    11≤width ∧ Terminal25TwoSixth.OriginalProfile rows base k11 ∧
    (rows.getD (base+25) []).getD 5 0=7 ∧
    ((rows.getD (base+29) []).getD 3 0=13 ∨ (rows.getD (base+29) []).getD 3 0=14) := by
  obtain ⟨hw,prior,remaining⟩ :=
    Terminal25TwoNineClosed.caps_low11_phase13_seven_eleven_nine_two_remaining
      width rows hc base hb k11 hentry hfifth hsixth hcut heighth
  rcases remaining with seven | eight
  · exact ⟨hw,prior,seven.1,seven.2⟩
  · exact False.elim (caps_low11_phase13_seven_eleven_nine_two_eight_excluded
      width rows hc base hb k11 hentry hfifth hsixth hcut heighth eight.1)

#print axioms caps_phase33_pair_three_cut_profile
#print axioms caps_phase33_six_ports
#print axioms caps_phase33_six_thirteen_high_excluded
#print axioms caps_phase29_fourteen_nine_excluded
#print axioms caps_phase29_eight_eleven_twelve_excluded
#print axioms caps_phase24_fifteen_nine_low_target_high
#print axioms caps_phase28_two_nine_high_excluded
#print axioms caps_low11_phase13_seven_eleven_nine_two_eight_excluded
#print axioms caps_low11_phase13_seven_eleven_nine_two_seven
end W20ScalarT240.Terminal25TwoEightClosed
