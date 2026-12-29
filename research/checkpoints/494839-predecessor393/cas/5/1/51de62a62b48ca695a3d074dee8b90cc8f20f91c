import P196.W20ScalarT240.Terminal25TwoSevenBridgeAlgebra
import P196.W20ScalarT240.Terminal25TwoEightClosedActual

namespace W20ScalarT240.Terminal25TwoSevenBridge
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

private theorem offset_nine (x : Nat) (lo : 6≤x) (hi : x≤14) :
    x-6<9 ∧ x=6+(x-6) := by omega

theorem caps_phase33_six_small_fourth_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (p : Fin 12) (q33 : (rows.getD (base+33) []).take 4=[10,3,6,p.val]) :
    False := by
  have small33 : (rows.getD (base+33) []).take 3=[10,3,6] := by
    have crop := congrArg (List.take 3) q33
    simpa only [List.take_take] using crop
  have ports := Terminal25TwoEightClosed.caps_phase33_six_ports width rows hc base hb small33
  obtain ⟨e,ecut,e33⟩ := caps_forward_prefix width rows hc base hb
    33 (by decide) 4 (by decide) (Nat.le_trans (by decide) hw) 4 (by decide)
  have q34 : (rows.getD (base+34) []).take 4=six34 p.val e := by
    change (rows.getD (base+34) []).take 4=
      (step 33 ((rows.getD (base+33) []).take 4) e.val).take 4 at e33
    simpa only [q33,six34] using e33
  obtain ⟨f,fcut,e34⟩ := caps_forward_prefix width rows hc base hb
    34 (by decide) 4 (by decide) (Nat.le_trans (by decide) hw) 4 (by decide)
  have q35 : (rows.getD (base+35) []).take 4=six35 p.val e f := by
    change (rows.getD (base+35) []).take 4=
      (step 34 ((rows.getD (base+34) []).take 4) f.val).take 4 at e34
    simpa only [q34,six35] using e34
  have ports33 := edge_ports width (base+33) _ _
    (actual_edge width rows hc (base+33) (phase_lt base 33 hb (by decide)))
  have ecut33 : e.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4 := ecut
  have val33 : (rows.getD (base+33) []).getD 3 0=p.val :=
    take_value _ _ 4 3 (by decide) q33
  have rec33 := highCarryAt_eq (rows.getD (base+33) []) (scalarCarry (base+33)) 3
    (by rw [ports33.1]; exact Nat.lt_of_lt_of_le (by decide : 3<4) hw)
  rw [val33,←ecut33] at rec33
  have gate33 : (p.val+e.val)/10=1 := rec33.symm.trans ports.1
  have ports35 := edge_ports width (base+35) _ _
    (actual_edge width rows hc (base+35) (phase_lt base 35 hb (by decide)))
  let g : Fin 2 := ⟨highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 4,
    Nat.lt_succ_of_le (ports35.2.2.2.2.1 4)⟩
  have gcut : g.val=highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 4 := rfl
  have val35 : (rows.getD (base+35) []).getD 3 0=(six35 p.val e f).getD 3 0 :=
    take_value _ _ 4 3 (by decide) q35
  have rec35 := highCarryAt_eq (rows.getD (base+35) []) (scalarCarry (base+35)) 3
    (by rw [ports35.1]; exact Nat.lt_of_lt_of_le (by decide : 3<4) hw)
  rw [val35,←gcut] at rec35
  exact small_six_fourth p e f g gate33 (rec35.symm.trans ports.2.1)

theorem caps_phase33_three_one_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (q33 : (rows.getD (base+33) []).take 4=[10,3,3,1]) : False := by
  have small33 : (rows.getD (base+33) []).take 3=[10,3,3] := by
    have crop := congrArg (List.take 3) q33
    simpa only [List.take_take] using crop
  have ports := Terminal25TwoNineClosed.caps_phase33_three_ports width rows hc base hb small33
  obtain ⟨e,ecut,e33⟩ := caps_forward_prefix width rows hc base hb
    33 (by decide) 4 (by decide) (Nat.le_trans (by decide) hw) 4 (by decide)
  have q34 : (rows.getD (base+34) []).take 4=one34 e := by
    change (rows.getD (base+34) []).take 4=
      (step 33 ((rows.getD (base+33) []).take 4) e.val).take 4 at e33
    simpa only [q33,one34] using e33
  obtain ⟨f,fcut,e34⟩ := caps_forward_prefix width rows hc base hb
    34 (by decide) 4 (by decide) (Nat.le_trans (by decide) hw) 4 (by decide)
  have q35 : (rows.getD (base+35) []).take 4=one35 e f := by
    change (rows.getD (base+35) []).take 4=
      (step 34 ((rows.getD (base+34) []).take 4) f.val).take 4 at e34
    simpa only [q34,one35] using e34
  obtain ⟨g,gcut,e35⟩ := caps_forward_prefix width rows hc base hb
    35 (by decide) 4 (by decide) (Nat.le_trans (by decide) hw) 4 (by decide)
  have q36 : (rows.getD (base+36) []).take 4=one36 e f g := by
    change (rows.getD (base+36) []).take 4=
      (step 35 ((rows.getD (base+35) []).take 4) g.val).take 4 at e35
    simpa only [q35,one36] using e35
  obtain ⟨h,hcut,e36⟩ := caps_forward_prefix width rows hc base hb
    36 (by decide) 4 (by decide) (Nat.le_trans (by decide) hw) 3 (by decide)
  have q37 : (rows.getD (base+37) []).take 3=one37 e f g h := by
    change (rows.getD (base+37) []).take 3=
      (step 36 ((rows.getD (base+36) []).take 4) h.val).take 3 at e36
    simpa only [q36,one37] using e36
  have value37 : (rows.getD (base+37) []).getD 2 0=(one37 e f g h).getD 2 0 :=
    take_value _ _ 3 2 (by decide) q37
  have thirteen := Terminal37HighThird.caps_phase37_high_third_thirteen
    width rows hc base hb ports.2
  exact one_not_thirteen e f g h (value37.symm.trans thirteen)

theorem caps_phase29_thirteen_fourteen_high_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (q29 : (rows.getD (base+29) []).take 5=[17,11,12,13,14])
    (cut29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5=1) :
    False := by
  obtain ⟨a,acut,e29⟩ := caps_forward_prefix width rows hc base hb
    29 (by decide) 5 (by decide) hw 5 (by decide)
  have acut29 : a.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5 := acut
  have ae : a=(1:Fin 2) := Fin.ext (acut29.trans cut29)
  have q30 : (rows.getD (base+30) []).take 5=high30 := by
    change (rows.getD (base+30) []).take 5=
      (step 29 ((rows.getD (base+29) []).take 5) a.val).take 5 at e29
    simpa only [q29,ae,high30] using e29
  obtain ⟨b,bcut,e30⟩ := caps_forward_prefix width rows hc base hb
    30 (by decide) 5 (by decide) (Nat.le_trans (by decide) hw) 5 (by decide)
  have q31 : (rows.getD (base+31) []).take 5=high31 b := by
    change (rows.getD (base+31) []).take 5=
      (step 30 ((rows.getD (base+30) []).take 5) b.val).take 5 at e30
    simpa only [q30,high31] using e30
  obtain ⟨c,ccut,e31⟩ := caps_forward_prefix width rows hc base hb
    31 (by decide) 5 (by decide) (Nat.le_trans (by decide) hw) 5 (by decide)
  have q32 : (rows.getD (base+32) []).take 5=high32 b c := by
    change (rows.getD (base+32) []).take 5=
      (step 31 ((rows.getD (base+31) []).take 5) c.val).take 5 at e31
    simpa only [q31,high32] using e31
  obtain ⟨d,dcut,e32⟩ := caps_forward_prefix width rows hc base hb
    32 (by decide) 5 (by decide) (Nat.le_trans (by decide) hw) 4 (by decide)
  have q33 : (rows.getD (base+33) []).take 4=high33 b c d := by
    change (rows.getD (base+33) []).take 4=
      (step 32 ((rows.getD (base+32) []).take 5) d.val).take 4 at e32
    simpa only [q32,high33] using e32
  have pair33 : (rows.getD (base+33) []).take 2=[10,3] := by
    have crop := congrArg (List.take 2) q33
    simpa only [List.take_take,high_pair b c d] using crop
  have chosen := Terminal25TwoEightClosed.caps_phase33_pair_three_cut_profile
    width rows hc base hb pair33
  have ports33 := edge_ports width (base+33) _ _
    (actual_edge width rows hc (base+33) (phase_lt base 33 hb (by decide)))
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4,
    Nat.lt_succ_of_le (ports33.2.2.2.2.1 4)⟩
  have ecut : e.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4 := rfl
  have val33three : (rows.getD (base+33) []).getD 2 0=(high33 b c d).getD 2 0 :=
    take_value _ _ 4 2 (by decide) q33
  have val33four : (rows.getD (base+33) []).getD 3 0=(high33 b c d).getD 3 0 :=
    take_value _ _ 4 3 (by decide) q33
  have rec33 := highCarryAt_eq (rows.getD (base+33) []) (scalarCarry (base+33)) 3
    (by rw [ports33.1]; exact Nat.lt_of_lt_of_le (by decide : 3<5) hw)
  rw [val33four,←ecut] at rec33
  rw [val33three,rec33] at chosen
  have fixed33 : (rows.getD (base+33) []).take 4=[10,3,3,1] :=
    q33.trans (high_selection b c d e chosen)
  exact caps_phase33_three_one_excluded width rows hc base hb
    (Nat.le_trans (by decide) hw) fixed33

structure MiddleProfile (rows : List (List Nat)) (base : Nat)
    (n : Fin 3) (a b c d : Fin 2) : Prop where
  nval : n.val=1
  acut : a.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5
  bcut : b.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 5
  ccut : c.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 5
  dcut : d.val=highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 5
  q29 : (rows.getD (base+29) []).take 5=[17,11,12,14,5+n.val]
  q30 : (rows.getD (base+30) []).take 5=middle30 n a
  q31 : (rows.getD (base+31) []).take 5=middle31 n a b
  q32 : (rows.getD (base+32) []).take 5=middle32 n a b c
  q33 : (rows.getD (base+33) []).take 4=middle33 n a b c d
  afixed : a.val=0
  cfixed : c.val=1
  fixed29 : (rows.getD (base+29) []).take 5=[17,11,12,14,6]
  fixed30 : (rows.getD (base+30) []).take 5=[15,4,6,9,13]
  fixed31 : (rows.getD (base+31) []).take 5=[8,10,10,16,3]
  fixed32 : (rows.getD (base+32) []).take 5=[18,1,2,13,8]
  fixed33 : (rows.getD (base+33) []).take 4=[10,3,6,12]
  cut29five : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5=0
  cut31five : highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 5=1

theorem caps_phase29_fourteen_small_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (n : Fin 3)
    (hentry : (rows.getD (base+29) []).take 5=[17,11,12,14,5+n.val]) :
    ∃ a b c d : Fin 2, MiddleProfile rows base n a b c d := by
  obtain ⟨a,acut,e29⟩ := caps_forward_prefix width rows hc base hb
    29 (by decide) 5 (by decide) (Nat.le_trans (by decide) hw) 5 (by decide)
  have q30 : (rows.getD (base+30) []).take 5=middle30 n a := by
    change (rows.getD (base+30) []).take 5=
      (step 29 ((rows.getD (base+29) []).take 5) a.val).take 5 at e29
    simpa only [hentry,middle30] using e29
  obtain ⟨b,bcut,e30⟩ := caps_forward_prefix width rows hc base hb
    30 (by decide) 5 (by decide) (Nat.le_trans (by decide) hw) 5 (by decide)
  have q31 : (rows.getD (base+31) []).take 5=middle31 n a b := by
    change (rows.getD (base+31) []).take 5=
      (step 30 ((rows.getD (base+30) []).take 5) b.val).take 5 at e30
    simpa only [q30,middle31] using e30
  obtain ⟨c,ccut,e31⟩ := caps_forward_prefix width rows hc base hb
    31 (by decide) 5 (by decide) (Nat.le_trans (by decide) hw) 5 (by decide)
  have q32 : (rows.getD (base+32) []).take 5=middle32 n a b c := by
    change (rows.getD (base+32) []).take 5=
      (step 31 ((rows.getD (base+31) []).take 5) c.val).take 5 at e31
    simpa only [q31,middle32] using e31
  obtain ⟨d,dcut,e32⟩ := caps_forward_prefix width rows hc base hb
    32 (by decide) 5 (by decide) (Nat.le_trans (by decide) hw) 4 (by decide)
  have q33 : (rows.getD (base+33) []).take 4=middle33 n a b c d := by
    change (rows.getD (base+33) []).take 4=
      (step 32 ((rows.getD (base+32) []).take 5) d.val).take 4 at e32
    simpa only [q32,middle33] using e32
  have lower : 12≤(middle33 n a b c d).getD 3 0 := by
    apply Classical.byContradiction
    intro bad
    have smallBound : (middle33 n a b c d).getD 3 0<12 := Nat.lt_of_not_ge bad
    let p : Fin 12 := ⟨(middle33 n a b c d).getD 3 0,smallBound⟩
    have literal : (rows.getD (base+33) []).take 4=[10,3,6,p.val] :=
      q33.trans (middle_form n a b c d)
    exact caps_phase33_six_small_fourth_excluded width rows hc base hb
      (Nat.le_trans (by decide) hw) p literal
  rcases middle_selection n a b c d lower with ⟨nv,az,cz,f30,f31,f32,f33⟩
  have acut29 : a.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5 := acut
  have ccut31 : c.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 5 := ccut
  exact ⟨a,b,c,d,{
    nval := nv, acut := acut, bcut := bcut, ccut := ccut, dcut := dcut,
    q29 := hentry, q30 := q30, q31 := q31, q32 := q32, q33 := q33,
    afixed := az, cfixed := cz,
    fixed29 := by simpa only [nv] using hentry,
    fixed30 := q30.trans f30, fixed31 := q31.trans f31,
    fixed32 := q32.trans f32, fixed33 := q33.trans f33,
    cut29five := acut29.symm.trans az,
    cut31five := ccut31.symm.trans cz }⟩

structure IncomingProfile (rows : List (List Nat)) (base : Nat)
    (n : Fin 3) (j b c d : Fin 2) : Prop where
  jcut : j.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8
  bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 8
  ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 8
  dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 8
  q21 : (rows.getD (base+21) []).take 8=[9,5,13,8,14,16,10,11+n.val]
  q22 : (rows.getD (base+22) []).take 8=Terminal25TwoEightClosed.eight22 n j
  q23 : (rows.getD (base+23) []).take 8=Terminal25TwoEightClosed.eight23 n j b
  q24 : (rows.getD (base+24) []).take 8=Terminal25TwoEightClosed.eight24 n j b c
  q25 : (rows.getD (base+25) []).take 7=Terminal25TwoEightClosed.seven25 n j b c d
  cut23seven : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 7=0
  gate23 : ((Terminal25TwoEightClosed.eight23 n j b).getD 7 0+c.val)/10=0
  seventh_lower : 6≤(rows.getD (base+25) []).getD 6 0
  seventh_upper : (rows.getD (base+25) []).getD 6 0≤14

structure ReturnProfile (rows : List (List Nat)) (base : Nat)
    (r : Fin 9) (a b c d : Fin 2) : Prop where
  acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 7
  bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 7
  ccut : c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 7
  dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 7
  q25 : (rows.getD (base+25) []).take 7=[8,12,10,1,2,7,6+r.val]
  q26 : (rows.getD (base+26) []).take 7=row26 r a
  q27 : (rows.getD (base+27) []).take 7=row27 r a b
  q28 : (rows.getD (base+28) []).take 7=row28 r a b c
  q29 : (rows.getD (base+29) []).take 6=row29 r a b c d
  later : ∃ A B C D : Fin 2, MiddleProfile rows base 1 A B C D

def OriginalSevenProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop :=
  Terminal25TwoSixth.OriginalProfile rows base k11 ∧
    ∃ n : Fin 3, ∃ j b c d : Fin 2, ∃ r : Fin 9, ∃ A B C D : Fin 2,
      IncomingProfile rows base n j b c d ∧ ReturnProfile rows base r A B C D

theorem caps_low11_phase13_seven_eleven_nine_seven_bridge
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=9) :
    11≤width ∧ OriginalSevenProfile rows base k11 := by
  obtain ⟨hw,oldProfile,seven,_fourth29⟩ :=
    Terminal25TwoEightClosed.caps_low11_phase13_seven_eleven_nine_two_seven
      width rows hc base hb k11 hentry hfifth hsixth hcut heighth
  have retained := oldProfile
  obtain ⟨p,q,r,s,j,u,v,w,h,prior,rest⟩ := oldProfile
  have value25 : (rows.getD (base+25) []).getD 5 0=
      7+2*(Terminal13NineReturnTwo.mode p r).val+w.val :=
    take_value _ _ 6 5 (by decide) prior.q25fixed
  have modes := seven_mode (Terminal13NineReturnTwo.mode p r) w
    (value25.symm.trans seven)
  have cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 7=0 :=
    prior.gcut.symm.trans modes.2
  have early21 := prior.early.q21.trans (Terminal13NineReturnTwo.early_rows p q r s).2.2.2
  have bounds := Terminal25TwoEightClosed.mode_zero_range p r s modes.1
  have offset := offset_three (Terminal13NineReturnTwo.eighth21 p r s) 11 bounds.1 bounds.2
  let N : Fin 3 := ⟨Terminal13NineReturnTwo.eighth21 p r s-11,offset.1⟩
  have eN : Terminal13NineReturnTwo.eighth21 p r s=11+N.val := offset.2
  have q21 : (rows.getD (base+21) []).take 8=[9,5,13,8,14,16,10,11+N.val] := by
    simpa only [modes.1,eN] using early21
  obtain ⟨j21,j21cut,e21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 8 (by decide) (Nat.le_trans (by decide) hw) 8 (by decide)
  have q22 : (rows.getD (base+22) []).take 8=Terminal25TwoEightClosed.eight22 N j21 := by
    change (rows.getD (base+22) []).take 8=
      (step 21 ((rows.getD (base+21) []).take 8) j21.val).take 8 at e21
    simpa only [q21,Terminal25TwoEightClosed.eight22] using e21
  obtain ⟨b22,b22cut,e22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 8 (by decide) (Nat.le_trans (by decide) hw) 8 (by decide)
  have q23 : (rows.getD (base+23) []).take 8=Terminal25TwoEightClosed.eight23 N j21 b22 := by
    change (rows.getD (base+23) []).take 8=
      (step 22 ((rows.getD (base+22) []).take 8) b22.val).take 8 at e22
    simpa only [q22,Terminal25TwoEightClosed.eight23] using e22
  obtain ⟨c23,c23cut,e23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 8 (by decide) (Nat.le_trans (by decide) hw) 8 (by decide)
  have q24 : (rows.getD (base+24) []).take 8=Terminal25TwoEightClosed.eight24 N j21 b22 c23 := by
    change (rows.getD (base+24) []).take 8=
      (step 23 ((rows.getD (base+23) []).take 8) c23.val).take 8 at e23
    simpa only [q23,Terminal25TwoEightClosed.eight24] using e23
  obtain ⟨d24,d24cut,e24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 8 (by decide) (Nat.le_trans (by decide) hw) 7 (by decide)
  have q25 : (rows.getD (base+25) []).take 7=Terminal25TwoEightClosed.seven25 N j21 b22 c23 d24 := by
    change (rows.getD (base+25) []).take 7=
      (step 24 ((rows.getD (base+24) []).take 8) d24.val).take 7 at e24
    simpa only [q24,Terminal25TwoEightClosed.seven25] using e24
  have ports23 := edge_ports width (base+23) _ _
    (actual_edge width rows hc (base+23) (phase_lt base 23 hb (by decide)))
  have ccut23 : c23.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 8 := c23cut
  have val23 : (rows.getD (base+23) []).getD 7 0=
      (Terminal25TwoEightClosed.eight23 N j21 b22).getD 7 0 :=
    take_value _ _ 8 7 (by decide) q23
  have rec23 := highCarryAt_eq (rows.getD (base+23) []) (scalarCarry (base+23)) 7
    (by rw [ports23.1]; exact Nat.lt_of_lt_of_le (by decide : 7<11) hw)
  rw [val23,←ccut23] at rec23
  have gate23 :
      ((Terminal25TwoEightClosed.eight23 N j21 b22).getD 7 0+c23.val)/10=0 :=
    rec23.symm.trans cut23
  have up := incoming_seven N j21 b22 c23 d24 gate23
  have offsetR := offset_nine
    ((Terminal25TwoEightClosed.seven25 N j21 b22 c23 d24).getD 6 0) up.1 up.2.1
  let R : Fin 9 :=
    ⟨(Terminal25TwoEightClosed.seven25 N j21 b22 c23 d24).getD 6 0-6,offsetR.1⟩
  have off : (Terminal25TwoEightClosed.seven25 N j21 b22 c23 d24).getD 6 0=6+R.val :=
    offsetR.2
  have r25 : (rows.getD (base+25) []).take 7=[8,12,10,1,2,7,6+R.val] := by
    have fixed := q25.trans up.2.2
    simpa only [off] using fixed
  obtain ⟨a25,a25cut,e25⟩ := caps_forward_prefix width rows hc base hb
    25 (by decide) 7 (by decide) (Nat.le_trans (by decide) hw) 7 (by decide)
  have r26 : (rows.getD (base+26) []).take 7=row26 R a25 := by
    change (rows.getD (base+26) []).take 7=
      (step 25 ((rows.getD (base+25) []).take 7) a25.val).take 7 at e25
    simpa only [r25,row26] using e25
  obtain ⟨b26,b26cut,e26⟩ := caps_forward_prefix width rows hc base hb
    26 (by decide) 7 (by decide) (Nat.le_trans (by decide) hw) 7 (by decide)
  have r27 : (rows.getD (base+27) []).take 7=row27 R a25 b26 := by
    change (rows.getD (base+27) []).take 7=
      (step 26 ((rows.getD (base+26) []).take 7) b26.val).take 7 at e26
    simpa only [r26,row27] using e26
  obtain ⟨c27,c27cut,e27⟩ := caps_forward_prefix width rows hc base hb
    27 (by decide) 7 (by decide) (Nat.le_trans (by decide) hw) 7 (by decide)
  have r28 : (rows.getD (base+28) []).take 7=row28 R a25 b26 c27 := by
    change (rows.getD (base+28) []).take 7=
      (step 27 ((rows.getD (base+27) []).take 7) c27.val).take 7 at e27
    simpa only [r27,row28] using e27
  obtain ⟨d28,d28cut,e28⟩ := caps_forward_prefix width rows hc base hb
    28 (by decide) 7 (by decide) (Nat.le_trans (by decide) hw) 6 (by decide)
  have r29 : (rows.getD (base+29) []).take 6=row29 R a25 b26 c27 d28 := by
    change (rows.getD (base+29) []).take 6=
      (step 28 ((rows.getD (base+28) []).take 7) d28.val).take 6 at e28
    simpa only [r28,row29] using e28
  have q29five :
      (rows.getD (base+29) []).take 5=(row29 R a25 b26 c27 d28).take 5 := by
    have crop := congrArg (List.take 5) r29
    simpa only [List.take_take] using crop
  have later : ∃ A B C D : Fin 2, MiddleProfile rows base 1 A B C D := by
    rcases return_choice R a25 b26 c27 d28 with bad13 | five | six | seven
    · have fixed29 : (rows.getD (base+29) []).take 5=[17,11,12,13,14] :=
        q29five.trans bad13.1
      have val29 : (rows.getD (base+29) []).getD 5 0=(row29 R a25 b26 c27 d28).getD 5 0 :=
        take_value _ _ 6 5 (by decide) r29
      have lower : 16≤(rows.getD (base+29) []).getD 5 0 := by
        rw [val29]
        exact bad13.2
      have ports29 := edge_ports width (base+29) _ _
        (actual_edge width rows hc (base+29) (phase_lt base 29 hb (by decide)))
      have rec29 := highCarryAt_eq (rows.getD (base+29) []) (scalarCarry (base+29)) 5
        (by rw [ports29.1]; exact Nat.lt_of_lt_of_le (by decide : 5<11) hw)
      have cut29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5=1 :=
        large_cut_one _ _ _ lower (ports29.2.2.2.2.1 5) rec29
      exact False.elim (caps_phase29_thirteen_fourteen_high_excluded
        width rows hc base hb (Nat.le_trans (by decide) hw) fixed29 cut29)
    · obtain ⟨A,B,C,D,middle⟩ := caps_phase29_fourteen_small_fifth_profile
        width rows hc base hb (Nat.le_trans (by decide) hw) 0 (q29five.trans five)
      exact False.elim (Nat.zero_ne_one middle.nval)
    · exact caps_phase29_fourteen_small_fifth_profile
        width rows hc base hb (Nat.le_trans (by decide) hw) 1 (q29five.trans six)
    · obtain ⟨A,B,C,D,middle⟩ := caps_phase29_fourteen_small_fifth_profile
        width rows hc base hb (Nat.le_trans (by decide) hw) 2 (q29five.trans seven)
      have impossible : (2:Nat)=1 := middle.nval
      cases impossible
  have valueSeven : (rows.getD (base+25) []).getD 6 0=
      (Terminal25TwoEightClosed.seven25 N j21 b22 c23 d24).getD 6 0 :=
    take_value _ _ 7 6 (by decide) q25
  refine ⟨hw,retained,N,j21,b22,c23,d24,R,a25,b26,c27,d28,?_,?_⟩
  · exact {
      jcut := j21cut, bcut := b22cut, ccut := c23cut, dcut := d24cut,
      q21 := q21, q22 := q22, q23 := q23, q24 := q24, q25 := q25,
      cut23seven := cut23, gate23 := gate23,
      seventh_lower := by rw [valueSeven]; exact up.1,
      seventh_upper := by rw [valueSeven]; exact up.2.1 }
  · exact {
      acut := a25cut, bcut := b26cut, ccut := c27cut, dcut := d28cut,
      q25 := r25, q26 := r26, q27 := r27, q28 := r28, q29 := r29, later := later }

theorem caps_low11_phase13_seven_eleven_nine_seven_fixed
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=9) :
    11≤width ∧ OriginalSevenProfile rows base k11 ∧
    (rows.getD (base+29) []).take 5=[17,11,12,14,6] ∧
    highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5=0 ∧
    highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 5=1 ∧
    (rows.getD (base+33) []).take 4=[10,3,6,12] := by
  obtain ⟨hw,prior⟩ := caps_low11_phase13_seven_eleven_nine_seven_bridge
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth
  refine ⟨hw,prior,?_⟩
  obtain ⟨N,j,b,c,d,R,A,B,C,D,_incoming,late⟩ := prior.2
  obtain ⟨a,b,c,d,middle⟩ := late.later
  exact ⟨middle.fixed29,middle.cut29five,middle.cut31five,middle.fixed33⟩

#print axioms caps_phase33_six_small_fourth_excluded
#print axioms caps_phase33_three_one_excluded
#print axioms caps_phase29_thirteen_fourteen_high_excluded
#print axioms caps_phase29_fourteen_small_fifth_profile
#print axioms caps_low11_phase13_seven_eleven_nine_seven_bridge
#print axioms caps_low11_phase13_seven_eleven_nine_seven_fixed
end W20ScalarT240.Terminal25TwoSevenBridge
