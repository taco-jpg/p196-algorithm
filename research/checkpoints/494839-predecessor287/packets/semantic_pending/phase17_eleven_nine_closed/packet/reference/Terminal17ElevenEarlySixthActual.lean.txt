import P196.W20ScalarT240.Terminal17ElevenEarlySixthAlgebra
import P196.W20ScalarT240.Terminal13FourteenSixthRefined
import P196.W20ScalarT240.Terminal17ElevenSixthActual
import P196.W20ScalarT240.ShiftedColumnDualTrap

namespace W20ScalarT240.Terminal17ElevenEarlySixth
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤17) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have h : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using h

private theorem carry_gate (q : List Nat) (input i oldCut newCut value : Nat)
    (hi : i<q.length) (hold : highCarryAt q input i=oldCut)
    (hnext : highCarryAt q input (i+1)=newCut) (hvalue : q.getD i 0=value) :
    (value+newCut)/10=oldCut := by
  have h := highCarryAt_eq q input i hi
  rw [hold,hnext,hvalue] at h
  exact h.symm

private theorem source_choice (x a : Nat)
    (h : (x=12 ∧ a=1) ∨ (x=17 ∧ a=0)) :
    ∃ i : Fin 2, x=sourceSixth i ∧ a=1-i.val := by
  rcases h with h | h
  · exact ⟨0,h.1,h.2⟩
  · exact ⟨1,h.1,h.2⟩

structure ActualEarlyProfile (rows : List (List Nat)) (base : Nat)
    (i : Fin 2) (y : Fin 19) (e b c d : Fin 2) : Prop where
  source : (rows.getD (base+13) []).getD 5 0=sourceSixth i
  yval : y.val=(rows.getD (base+13) []).getD 6 0
  cut13six : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1-i.val
  cut15six : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0
  ecut : e.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 7
  bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 7
  ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 7
  dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 7
  q13 : (rows.getD (base+13) []).take 7=[8,6,6,8,12,sourceSixth i,y.val]
  q14 : (rows.getD (base+14) []).take 7=row14 i y e
  q15 : (rows.getD (base+15) []).take 7=row15 i y e b
  q16 : (rows.getD (base+16) []).take 7=row16 i y e b c
  q17 : (rows.getD (base+17) []).take 6=row17 i y e b c d
  gate13 : (y.val+e.val)/10=1-i.val
  gate15 : ((row15 i y e b).getD 6 0+c.val)/10=0
  selected : SeventhProfile i.val e.val b.val c.val
    ((rows.getD (base+17) []).getD 5 0)
    ((rows.getD (base+14) []).take 7) ((rows.getD (base+15) []).take 7)
    ((rows.getD (base+16) []).take 7) ((rows.getD (base+17) []).take 6)

theorem caps_low11_high13_eleven_early_seventh_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11) :
    ∃ i : Fin 2, ∃ y : Fin 19, ∃ e b c d : Fin 2,
      ActualEarlyProfile rows base i y e b c d := by
  have hw := Terminal11LowWidthExtension.caps_low11_high13_width_seven
    width rows hc base hb k11 hentry h13one
  obtain ⟨x,y,a13,b14,c15,d16,e13,f17,p⟩ :=
    Terminal13TwelveSixth.caps_high13_sixth_seventh_profile
      width rows hc base hb k11 hentry h13one
  have value17 : (rows.getD (base+17) []).getD 4 0=
      Terminal13TwelveSixth.fifth17 x.val a13.val b14.val c15.val d16.val :=
    take_value _ _ 5 4 (by decide) p.q17five
  have not14 : x.val≠14 := by
    intro h
    have r := Terminal13FourteenSixth.caps_low11_high13_fourteen_cuts
      width rows hc base hb k11 hentry h13one (p.xval.symm.trans h)
    exact (by decide : (11 : Nat)≠10) (hv.symm.trans r.2.2.2)
  have selected := early_selection x a13 b14 c15 d16 p.gate13 p.gate15
    (value17.symm.trans hv) not14
  obtain ⟨i,xi,ai⟩ := source_choice x.val a13.val selected.1
  have cut13six : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1-i.val :=
    p.acut.symm.trans ai
  have cut15six : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0 :=
    p.ccut.symm.trans selected.2.1
  have q13 : (rows.getD (base+13) []).take 7=[8,6,6,8,12,sourceSixth i,y.val] := by
    simpa only [xi] using p.q13seven
  obtain ⟨e,eraw,t13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 7 (by decide) hw 7 (by decide)
  have ecut : e.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 7 := eraw
  have q14 : (rows.getD (base+14) []).take 7=row14 i y e := by
    change (rows.getD (base+14) []).take 7=
      (step 13 ((rows.getD (base+13) []).take 7) e.val).take 7 at t13
    rw [q13] at t13
    exact t13
  obtain ⟨b,braw,t14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 7 (by decide) hw 7 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 7 := braw
  have q15 : (rows.getD (base+15) []).take 7=row15 i y e b := by
    change (rows.getD (base+15) []).take 7=
      (step 14 ((rows.getD (base+14) []).take 7) b.val).take 7 at t14
    rw [q14] at t14
    exact t14
  obtain ⟨c,craw,t15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 7 (by decide) hw 7 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 7 := craw
  have q16 : (rows.getD (base+16) []).take 7=row16 i y e b c := by
    change (rows.getD (base+16) []).take 7=
      (step 15 ((rows.getD (base+15) []).take 7) c.val).take 7 at t15
    rw [q15] at t15
    exact t15
  obtain ⟨d,draw,t16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 7 (by decide) hw 6 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 7 := draw
  have q17 : (rows.getD (base+17) []).take 6=row17 i y e b c d := by
    change (rows.getD (base+17) []).take 6=
      (step 16 ((rows.getD (base+16) []).take 7) d.val).take 6 at t16
    rw [q16] at t16
    exact t16
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc _ (phase_lt base 13 hb (by decide)))
  have ports15 := edge_ports width (base+15) _ _
    (actual_edge width rows hc _ (phase_lt base 15 hb (by decide)))
  have gate13 : (y.val+e.val)/10=1-i.val :=
    carry_gate _ _ 6 _ _ _
      (by rw [ports13.1]; exact Nat.lt_of_lt_of_le (by decide : 6<7) hw)
      cut13six ecut.symm p.yval.symm
  have gate15 : ((row15 i y e b).getD 6 0+c.val)/10=0 :=
    carry_gate _ _ 6 _ _ _
      (by rw [ports15.1]; exact Nat.lt_of_lt_of_le (by decide : 6<7) hw)
      cut15six ccut.symm (take_value _ _ 7 6 (by decide) q15)
  have value : (rows.getD (base+17) []).getD 5 0=(row17 i y e b c d).getD 5 0 :=
    take_value _ _ 6 5 (by decide) q17
  have upper := Terminal17ElevenSixth.caps_low11_high13_eleven_sixth_upper
    width rows hc base hb k11 hentry h13one hv
  have small : (row17 i y e b c d).getD 5 0≤9 := by
    rw [←value]
    exact upper
  have checked := seventh_certificate i y e b c d gate13 gate15 small
  have result : SeventhProfile i.val e.val b.val c.val
      ((rows.getD (base+17) []).getD 5 0)
      ((rows.getD (base+14) []).take 7) ((rows.getD (base+15) []).take 7)
      ((rows.getD (base+16) []).take 7) ((rows.getD (base+17) []).take 6) := by
    rw [value,q14,q15,q16,q17]
    exact checked
  exact ⟨i,y,e,b,c,d,{
    source := p.xval.symm.trans xi, yval := p.yval,
    cut13six := cut13six, cut15six := cut15six,
    ecut := ecut, bcut := bcut, ccut := ccut, dcut := dcut,
    q13 := q13, q14 := q14, q15 := q15, q16 := q16, q17 := q17,
    gate13 := gate13, gate15 := gate15, selected := result }⟩

private theorem shifted_phases (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+14)-1=base+13 ∧ (base+13+1)%240=base+14 ∧
    (base+14+1)%240=base+15 ∧
    clock ((base+14)-1)=0 ∧ advance ((base+14)-1)≠1 ∧
    clock (base+14)=1 ∧ advance (base+14)≠1 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem low14_one (l : Nat) (hl : l≤1) :
    (norm [17,12,12,17,5,15,9] l).2=1 := by
  have h : l=0 ∨ l=1 := by omega
  rcases h with rfl | rfl <;> rfl

theorem caps_phase14_171212175159_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (q14 : (rows.getD (base+14) []).take 7=[17,12,12,17,5,15,9])
    (cut14 : highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 7=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 7=0) : False := by
  obtain ⟨prev,next13,next14,clockA,advanceA,clockB,advanceB⟩ := shifted_phases base hb
  have edgeA0 := actual_edge width rows hc (base+13) (phase_lt base 13 hb (by decide))
  have edgeA : edgeB width ((base+14)-1) (rows.getD (base+13) [])
      (rows.getD (base+14) [])=true := by simpa only [prev,next13] using edgeA0
  have edgeB0 := actual_edge width rows hc (base+14) (phase_lt base 14 hb (by decide))
  have edgeB' : edgeB width (base+14) (rows.getD (base+14) [])
      (rows.getD (base+15) [])=true := by simpa only [next14] using edgeB0
  have lo : lowCarryAt (rows.getD (base+14) [])
      (leftLow (base+14) (cut (base+14))) 7=1 := by
    change (norm ((rows.getD (base+14) []).take 7)
      (leftLow (base+14) (cut (base+14)))).2=1
    rw [q14]
    exact low14_one _ (leftLow_le_one _ _)
  have ports14 := edge_ports width (base+14) _ _ edgeB'
  have value14 : (rows.getD (base+14) []).getD 6 0=9 :=
    take_value _ _ 7 6 (by decide) q14
  have previous : highDigitAt (rows.getD (base+14) []) (scalarCarry (base+14)) 6=9 := by
    rw [highDigitAt_eq _ _ 6 (by rw [ports14.1]; exact Nat.lt_of_lt_of_le (by decide) hw)]
    change ((rows.getD (base+14) []).getD 6 0+
      highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 7)%10=9
    rw [value14,cut14]
  have highC : highCarryAt (rows.getD (base+15) [])
      (scalarCarry ((base+14+1)%240)) 7=0 := by simpa only [next14] using cut15
  exact ShiftedColumnDualTrap.shifted_no_dual_trap width (base+14)
    (rows.getD (base+13) []) (rows.getD (base+14) []) (rows.getD (base+15) [])
    edgeA edgeB' clockA advanceA clockB advanceB 7 (by decide) hw lo cut14 highC previous

theorem caps_low11_high13_eleven_sixth_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11) :
    5≤(rows.getD (base+17) []).getD 5 0 := by
  obtain ⟨i,y,e,b,c,d,p⟩ := caps_low11_high13_eleven_early_seventh_profile
    width rows hc base hb k11 hentry h13one hv
  exact p.selected.1

theorem caps_low11_high13_eleven_sixth_five_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11)
    (hfive : (rows.getD (base+17) []).getD 5 0=5) : False := by
  have hw := Terminal11LowWidthExtension.caps_low11_high13_width_seven
    width rows hc base hb k11 hentry h13one
  obtain ⟨i,y,e,b,c,d,p⟩ := caps_low11_high13_eleven_early_seventh_profile
    width rows hc base hb k11 hentry h13one hv
  obtain ⟨_i,_e,b0,cv,q14,_q15,_q16⟩ := p.selected.2.2.2 (Or.inl hfive)
  have c0 : c.val=0 := by simpa only [hfive] using cv
  exact caps_phase14_171212175159_zero_excluded width rows hc base hb hw q14
    (p.bcut.symm.trans b0) (p.ccut.symm.trans c0)

#print axioms caps_low11_high13_eleven_early_seventh_profile
#print axioms caps_phase14_171212175159_zero_excluded
#print axioms caps_low11_high13_eleven_sixth_lower
#print axioms caps_low11_high13_eleven_sixth_five_excluded
end W20ScalarT240.Terminal17ElevenEarlySixth
