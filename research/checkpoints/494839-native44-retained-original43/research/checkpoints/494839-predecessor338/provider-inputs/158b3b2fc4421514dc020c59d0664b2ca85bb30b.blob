import P196.W20ScalarT240.Terminal25TwoNineClosedAlgebra
import P196.W20ScalarT240.Terminal25TwoSixthActual
import P196.W20ScalarT240.Terminal33TripleFutureActual
import P196.W20ScalarT240.Terminal37HighThird

namespace W20ScalarT240.Terminal25TwoNineClosed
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

private theorem packed_bound (a c : Fin 2) : 2*a.val+c.val<4 := by omega

private theorem nine_cut (a k : Nat) (h : Terminal25TwoSixth.Selected 9 a k) : a=1 := by
  rcases h with h | h | h
  · exact False.elim ((by decide : 9≠7) h.1)
  · exact False.elim ((by decide : 9≠8) h.1)
  · exact h.2.1

theorem caps_phase33_three_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+33) []).take 3=[10,3,3]) :
    highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 3=0 ∧
    highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 2=1 := by
  obtain ⟨u,v,x,a,b,c,d,h,p⟩ :=
    Terminal33TripleFuture.caps_phase33_triple_profile width rows hc base hb
  have old_second : (rows.getD (base+33) []).getD 1 0=1+4*u.val+2*v.val :=
    take_value _ _ 3 1 (by decide) p.q33
  have new_second : (rows.getD (base+33) []).getD 1 0=3 :=
    take_value _ _ 3 1 (by decide) hentry
  have third : x.val=3 := p.xval.trans (take_value _ _ 3 2 (by decide) hentry)
  have tail := p.reduced.2.2
  rw [third] at tail
  have ports := three_tail_ports u.val v.val a.val c.val h.val _ _ _
    (old_second.symm.trans new_second) tail
  exact ⟨p.acut.symm.trans ports.1,p.hcut.symm.trans ports.2⟩

theorem caps_phase33_three_eight_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (i : Fin 2)
    (q33 : (rows.getD (base+33) []).take 4=[10,3,3,8+i.val]) : False := by
  have q33three : (rows.getD (base+33) []).take 3=[10,3,3] := by
    have crop := congrArg (List.take 3) q33
    simpa only [List.take_take] using crop
  have old := caps_phase33_three_ports width rows hc base hb q33three
  obtain ⟨a,acut,e33⟩ := caps_forward_prefix width rows hc base hb
    33 (by decide) 4 (by decide) (Nat.le_trans (by decide) hw) 4 (by decide)
  have q34 : (rows.getD (base+34) []).take 4=four34 i a := by
    change (rows.getD (base+34) []).take 4=
      (step 33 ((rows.getD (base+33) []).take 4) a.val).take 4 at e33
    simpa only [q33,four34] using e33
  obtain ⟨b,bcut,e34⟩ := caps_forward_prefix width rows hc base hb
    34 (by decide) 4 (by decide) (Nat.le_trans (by decide) hw) 4 (by decide)
  have q35 : (rows.getD (base+35) []).take 4=four35 i a b := by
    change (rows.getD (base+35) []).take 4=
      (step 34 ((rows.getD (base+34) []).take 4) b.val).take 4 at e34
    simpa only [q34,four35] using e34
  obtain ⟨c,ccut,e35⟩ := caps_forward_prefix width rows hc base hb
    35 (by decide) 4 (by decide) (Nat.le_trans (by decide) hw) 4 (by decide)
  have q36 : (rows.getD (base+36) []).take 4=four36 i a b c := by
    change (rows.getD (base+36) []).take 4=
      (step 35 ((rows.getD (base+35) []).take 4) c.val).take 4 at e35
    simpa only [q35,four36] using e35
  obtain ⟨d,dcut,e36⟩ := caps_forward_prefix width rows hc base hb
    36 (by decide) 4 (by decide) (Nat.le_trans (by decide) hw) 3 (by decide)
  have q37 : (rows.getD (base+37) []).take 3=three37 i a b c d := by
    change (rows.getD (base+37) []).take 3=
      (step 36 ((rows.getD (base+36) []).take 4) d.val).take 3 at e36
    simpa only [q36,three37] using e36
  have ports33 := edge_ports width (base+33) _ _
    (actual_edge width rows hc (base+33) (phase_lt base 33 hb (by decide)))
  have value33 : (rows.getD (base+33) []).getD 3 0=8+i.val :=
    take_value _ _ 4 3 (by decide) q33
  have acut33 : a.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4 := acut
  have rec33 := highCarryAt_eq (rows.getD (base+33) []) (scalarCarry (base+33)) 3
    (by rw [ports33.1]; exact Nat.lt_of_lt_of_le (by decide : 3<4) hw)
  rw [value33,←acut33] at rec33
  have gate33 : (8+i.val+a.val)/10=0 := rec33.symm.trans old.1
  have actual13 := Terminal37HighThird.caps_phase37_high_third_thirteen
    width rows hc base hb old.2
  have value37 : (rows.getD (base+37) []).getD 2 0=(three37 i a b c d).getD 2 0 :=
    take_value _ _ 3 2 (by decide) q37
  exact four_excluded i a b c d gate33 (value37.symm.trans actual13)

theorem caps_phase29_six_low_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (r : Fin 4)
    (q29 : (rows.getD (base+29) []).take 6=[17,11,12,16,9,2+r.val]) : False := by
  obtain ⟨a,acut,e29⟩ := caps_forward_prefix width rows hc base hb
    29 (by decide) 6 (by decide) (Nat.le_trans (by decide) hw) 6 (by decide)
  have q30 : (rows.getD (base+30) []).take 6=six30 r a := by
    change (rows.getD (base+30) []).take 6=
      (step 29 ((rows.getD (base+29) []).take 6) a.val).take 6 at e29
    simpa only [q29,six30] using e29
  obtain ⟨b,bcut,e30⟩ := caps_forward_prefix width rows hc base hb
    30 (by decide) 6 (by decide) (Nat.le_trans (by decide) hw) 6 (by decide)
  have q31 : (rows.getD (base+31) []).take 6=six31 r a b := by
    change (rows.getD (base+31) []).take 6=
      (step 30 ((rows.getD (base+30) []).take 6) b.val).take 6 at e30
    simpa only [q30,six31] using e30
  obtain ⟨c,ccut,e31⟩ := caps_forward_prefix width rows hc base hb
    31 (by decide) 6 (by decide) (Nat.le_trans (by decide) hw) 6 (by decide)
  have q32 : (rows.getD (base+32) []).take 6=six32 r a b c := by
    change (rows.getD (base+32) []).take 6=
      (step 31 ((rows.getD (base+31) []).take 6) c.val).take 6 at e31
    simpa only [q31,six32] using e31
  obtain ⟨d,dcut,e32⟩ := caps_forward_prefix width rows hc base hb
    32 (by decide) 6 (by decide) (Nat.le_trans (by decide) hw) 5 (by decide)
  have q33 : (rows.getD (base+33) []).take 5=five33 r a b c d := by
    change (rows.getD (base+33) []).take 5=
      (step 32 ((rows.getD (base+32) []).take 6) d.val).take 5 at e32
    simpa only [q32,five33] using e32
  have q33three : (rows.getD (base+33) []).take 3=[10,3,3] := by
    have crop := congrArg (List.take 3) q33
    simpa only [List.take_take,middle_three r a b c d] using crop
  have old := caps_phase33_three_ports width rows hc base hb q33three
  have ports33 := edge_ports width (base+33) _ _
    (actual_edge width rows hc (base+33) (phase_lt base 33 hb (by decide)))
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 5,
    Nat.lt_succ_of_le (ports33.2.2.2.2.1 5)⟩
  have ecut : e.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 5 := rfl
  have val3 : (rows.getD (base+33) []).getD 3 0=(five33 r a b c d).getD 3 0 :=
    take_value _ _ 5 3 (by decide) q33
  have val4 : (rows.getD (base+33) []).getD 4 0=(five33 r a b c d).getD 4 0 :=
    take_value _ _ 5 4 (by decide) q33
  have rec4 : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4=
      ((five33 r a b c d).getD 4 0+e.val)/10 := by
    have rr := highCarryAt_eq (rows.getD (base+33) []) (scalarCarry (base+33)) 4
      (by rw [ports33.1]; exact Nat.lt_of_lt_of_le (by decide : 4<6) hw)
    rw [val4,←ecut] at rr
    exact rr
  have rec3 := highCarryAt_eq (rows.getD (base+33) []) (scalarCarry (base+33)) 3
    (by rw [ports33.1]; exact Nat.lt_of_lt_of_le (by decide : 3<6) hw)
  rw [val3,rec4] at rec3
  have gate : ((five33 r a b c d).getD 3 0+
      ((five33 r a b c d).getD 4 0+e.val)/10)/10=0 := rec3.symm.trans old.1
  have crop := congrArg (List.take 4) q33
  have q33four : (rows.getD (base+33) []).take 4=(five33 r a b c d).take 4 := by
    simpa only [List.take_take] using crop
  rcases middle_fourth r a b c d e gate with eight | nine
  · exact caps_phase33_three_eight_nine_excluded width rows hc base hb
      (Nat.le_trans (by decide) hw) 0 (q33four.trans eight)
  · exact caps_phase33_three_eight_nine_excluded width rows hc base hb
      (Nat.le_trans (by decide) hw) 1 (q33four.trans nine)

theorem caps_low11_phase13_seven_eleven_nine_two_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=9)
    (hnine : (rows.getD (base+25) []).getD 5 0=9) : False := by
  obtain ⟨hw,oldProfile,selected⟩ :=
    Terminal25TwoSixth.caps_low11_phase13_seven_eleven_nine_two_refined
      width rows hc base hb k11 hentry hfifth hsixth hcut heighth
  have chosen := selected
  rw [hnine] at chosen
  have cut25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6=1 :=
    nine_cut _ _ chosen
  obtain ⟨p,q,r,s,j,u,v,w,h,prior,rest⟩ := oldProfile
  have value25 : (rows.getD (base+25) []).getD 5 0=
      7+2*(Terminal13NineReturnTwo.mode p r).val+w.val :=
    take_value _ _ 6 5 (by decide) prior.q25fixed
  have modes := nine_mode (Terminal13NineReturnTwo.mode p r) w (value25.symm.trans hnine)
  have cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 7=0 :=
    prior.gcut.symm.trans modes.2
  have early21 := prior.early.q21.trans (Terminal13NineReturnTwo.early_rows p q r s).2.2.2
  have eighth := mode_one_eighth p r s modes.1
  have q21 : (rows.getD (base+21) []).take 8=[9,5,13,8,14,16,11,4] := by
    simpa only [modes.1,eighth] using early21
  obtain ⟨j21,j21cut,e21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 8 (by decide) (Nat.le_trans (by decide) hw) 8 (by decide)
  have q22 : (rows.getD (base+22) []).take 8=eight22 j21 := by
    change (rows.getD (base+22) []).take 8=
      (step 21 ((rows.getD (base+21) []).take 8) j21.val).take 8 at e21
    simpa only [q21,eight22] using e21
  obtain ⟨b22,b22cut,e22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 8 (by decide) (Nat.le_trans (by decide) hw) 8 (by decide)
  have q23 : (rows.getD (base+23) []).take 8=eight23 j21 b22 := by
    change (rows.getD (base+23) []).take 8=
      (step 22 ((rows.getD (base+22) []).take 8) b22.val).take 8 at e22
    simpa only [q22,eight23] using e22
  obtain ⟨c23,c23cut,e23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 8 (by decide) (Nat.le_trans (by decide) hw) 8 (by decide)
  have q24 : (rows.getD (base+24) []).take 8=eight24 j21 b22 c23 := by
    change (rows.getD (base+24) []).take 8=
      (step 23 ((rows.getD (base+23) []).take 8) c23.val).take 8 at e23
    simpa only [q23,eight24] using e23
  obtain ⟨d24,d24cut,e24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 8 (by decide) (Nat.le_trans (by decide) hw) 7 (by decide)
  have q25 : (rows.getD (base+25) []).take 7=seven25 j21 b22 c23 d24 := by
    change (rows.getD (base+25) []).take 7=
      (step 24 ((rows.getD (base+24) []).take 8) d24.val).take 7 at e24
    simpa only [q24,seven25] using e24
  have ports23 := edge_ports width (base+23) _ _
    (actual_edge width rows hc (base+23) (phase_lt base 23 hb (by decide)))
  have ccut23 : c23.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 8 := c23cut
  have value23 : (rows.getD (base+23) []).getD 7 0=(eight23 j21 b22).getD 7 0 :=
    take_value _ _ 8 7 (by decide) q23
  have rec23 := highCarryAt_eq (rows.getD (base+23) []) (scalarCarry (base+23)) 7
    (by rw [ports23.1]; exact Nat.lt_of_lt_of_le (by decide : 7<11) hw)
  rw [value23,←ccut23] at rec23
  have gate23 : ((eight23 j21 b22).getD 7 0+c23.val)/10=0 := rec23.symm.trans cut23
  have ports25 := edge_ports width (base+25) _ _
    (actual_edge width rows hc (base+25) (phase_lt base 25 hb (by decide)))
  let h25 : Fin 2 := ⟨highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 7,
    Nat.lt_succ_of_le (ports25.2.2.2.2.1 7)⟩
  have hcut25 : h25.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 7 := rfl
  have value7 : (rows.getD (base+25) []).getD 6 0=(seven25 j21 b22 c23 d24).getD 6 0 :=
    take_value _ _ 7 6 (by decide) q25
  have rec25 := highCarryAt_eq (rows.getD (base+25) []) (scalarCarry (base+25)) 6
    (by rw [ports25.1]; exact Nat.lt_of_lt_of_le (by decide : 6<11) hw)
  rw [value7,←hcut25] at rec25
  have gate25 : ((seven25 j21 b22 c23 d24).getD 6 0+h25.val)/10=1 := rec25.symm.trans cut25
  have up := incoming_nine j21 b22 c23 d24 h25 gate23 gate25
  have r25 : (rows.getD (base+25) []).take 7=[8,12,10,1,2,9,15] := q25.trans up.2.2
  obtain ⟨a25,a25cut,e25⟩ := caps_forward_prefix width rows hc base hb
    25 (by decide) 7 (by decide) (Nat.le_trans (by decide) hw) 7 (by decide)
  have r26 : (rows.getD (base+26) []).take 7=seven26 a25 := by
    change (rows.getD (base+26) []).take 7=
      (step 25 ((rows.getD (base+25) []).take 7) a25.val).take 7 at e25
    simpa only [r25,seven26] using e25
  obtain ⟨b26,b26cut,e26⟩ := caps_forward_prefix width rows hc base hb
    26 (by decide) 7 (by decide) (Nat.le_trans (by decide) hw) 7 (by decide)
  have r27 : (rows.getD (base+27) []).take 7=seven27 a25 b26 := by
    change (rows.getD (base+27) []).take 7=
      (step 26 ((rows.getD (base+26) []).take 7) b26.val).take 7 at e26
    simpa only [r26,seven27] using e26
  obtain ⟨c27,c27cut,e27⟩ := caps_forward_prefix width rows hc base hb
    27 (by decide) 7 (by decide) (Nat.le_trans (by decide) hw) 7 (by decide)
  have r28 : (rows.getD (base+28) []).take 7=seven28 a25 b26 c27 := by
    change (rows.getD (base+28) []).take 7=
      (step 27 ((rows.getD (base+27) []).take 7) c27.val).take 7 at e27
    simpa only [r27,seven28] using e27
  obtain ⟨d28,d28cut,e28⟩ := caps_forward_prefix width rows hc base hb
    28 (by decide) 7 (by decide) (Nat.le_trans (by decide) hw) 6 (by decide)
  have r29 : (rows.getD (base+29) []).take 6=six29 a25 b26 c27 d28 := by
    change (rows.getD (base+29) []).take 6=
      (step 28 ((rows.getD (base+28) []).take 7) d28.val).take 6 at e28
    simpa only [r28,six29] using e28
  have fixed29 := r29.trans (return_rows a25 b26 c27 d28).2.2.2
  let R : Fin 4 := ⟨2*a25.val+c27.val,packed_bound a25 c27⟩
  have target : (rows.getD (base+29) []).take 6=[17,11,12,16,9,2+R.val] := by
    simpa only [R,Nat.add_assoc] using fixed29
  exact caps_phase29_six_low_excluded width rows hc base hb
    (Nat.le_trans (by decide) hw) R target

theorem caps_low11_phase13_seven_eleven_nine_two_remaining
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=9) :
    11≤width ∧ Terminal25TwoSixth.OriginalProfile rows base k11 ∧
    Remaining ((rows.getD (base+25) []).getD 5 0)
      (highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6)
      ((rows.getD (base+29) []).getD 3 0) := by
  obtain ⟨hw,prior,selected⟩ :=
    Terminal25TwoSixth.caps_low11_phase13_seven_eleven_nine_two_refined
      width rows hc base hb k11 hentry hfifth hsixth hcut heighth
  have notNine : (rows.getD (base+25) []).getD 5 0≠9 :=
    caps_low11_phase13_seven_eleven_nine_two_nine_excluded
      width rows hc base hb k11 hentry hfifth hsixth hcut heighth
  exact ⟨hw,prior,remove_nine _ _ _ selected notNine⟩

#print axioms caps_phase33_three_ports
#print axioms caps_phase33_three_eight_nine_excluded
#print axioms caps_phase29_six_low_excluded
#print axioms caps_low11_phase13_seven_eleven_nine_two_nine_excluded
#print axioms caps_low11_phase13_seven_eleven_nine_two_remaining
end W20ScalarT240.Terminal25TwoNineClosed
