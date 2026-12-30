import P196.W20ScalarT240.Terminal33SixTwelveClosedAlgebra
import P196.W20ScalarT240.Terminal25TwoSevenBridgeActual
import P196.W20ScalarT240.MovingColumnTrap

namespace W20ScalarT240.Terminal33SixTwelveClosed
open ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤41) : base+s<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_succ_getD (q : List Nat) (n : Nat) (hn : n<q.length) :
    q.take (n+1)=q.take n ++ [q.getD n 0] := by
  induction q generalizing n with
  | nil => simp at hn
  | cons z zs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      exact congrArg (fun p : List Nat => z::p)
        (ih n (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn))

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem carry_gate (q : List Nat) (input i oldCut newCut value : Nat)
    (hi : i<q.length)
    (hold : highCarryAt q input i=oldCut)
    (hnext : highCarryAt q input (i+1)=newCut)
    (hvalue : q.getD i 0=value) : (value+newCut)/10=oldCut := by
  have h := highCarryAt_eq q input i hi
  rw [hold,hnext,hvalue] at h
  exact h.symm

private theorem moving_phases (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+36)-1=base+35 ∧ (base+35+1)%240=base+36 ∧
    (base+36+1)%240=base+37 ∧ base+35<240 ∧ base+36<240 ∧
    clock ((base+36)-1)=0 ∧ advance ((base+36)-1)≠1 ∧
    clock (base+36)=1 ∧ advance (base+36)=1 := by
  rcases hb with rfl | rfl | rfl <;> decide

theorem caps_phase37_twelve_eleven_three_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (q37 : (rows.getD (base+37) []).take 3=[12,11,3]) :
    highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 3=1 ∧
    highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 2=0 := by
  obtain ⟨u,x,a,b,c,d,v,w,p⟩ :=
    Terminal37TripleFuture.caps_phase37_triple_profile width rows hc base hb
  have old_second : (rows.getD (base+37) []).getD 1 0=11+4*u.val :=
    take_value _ _ 3 1 (by decide) p.q37
  have new_second : (rows.getD (base+37) []).getD 1 0=11 :=
    take_value _ _ 3 1 (by decide) q37
  have uzero : u.val=0 := pair_eleven u.val (old_second.symm.trans new_second)
  have xthree : x.val=3 := p.xval.trans (take_value _ _ 3 2 (by decide) q37)
  have reduced := p.reduced
  rw [uzero,xthree] at reduced
  have chosen := three_ports a.val b.val c.val v.val w.val _ _ _ _ reduced
  exact ⟨p.acut.symm.trans chosen.1,p.vcut.symm.trans chosen.2⟩

theorem caps_phase36_thirteen_seventeen_three_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (q36 : (rows.getD (base+36) []).take 4=[13,17,3,0]) : False := by
  obtain ⟨r,rcut,e36short⟩ := caps_forward_prefix width rows hc base hb
    36 (by decide) 4 (by decide) (Nat.le_trans (by decide) hw) 3 (by decide)
  have small37 : (rows.getD (base+37) []).take 3=[12,11,3] := by
    change (rows.getD (base+37) []).take 3=
      (step 36 ((rows.getD (base+36) []).take 4) r.val).take 3 at e36short
    rw [q36] at e36short
    exact e36short.trans (short37 r)
  have fixed_ports := caps_phase37_twelve_eleven_three_ports width rows hc base hb small37
  have ports36 := edge_ports width (base+36) _ _
    (actual_edge width rows hc (base+36) (phase_lt base 36 hb (by decide)))
  let z := (rows.getD (base+36) []).getD 4 0
  have extended : (rows.getD (base+36) []).take 5=[13,17,3,0,z] := by
    calc
      _ = (rows.getD (base+36) []).take 4 ++ [z] :=
        take_succ_getD _ 4 (by rw [ports36.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
      _ = [13,17,3,0,z] := congrArg (fun p : List Nat => p ++ [z]) q36
  have zb : z≤18 := ports36.2.2.1 z (List.mem_of_mem_take (by rw [extended]; simp))
  let Z : Fin 19 := ⟨z,Nat.lt_succ_of_le zb⟩
  have q36five : (rows.getD (base+36) []).take 5=[13,17,3,0,Z.val] := extended
  obtain ⟨d36,d36raw,e36⟩ := caps_forward_prefix width rows hc base hb
    36 (by decide) 5 (by decide) hw 4 (by decide)
  have d36cut : d36.val=highCarryAt (rows.getD (base+36) []) (scalarCarry (base+36)) 5 := d36raw
  have q37 : (rows.getD (base+37) []).take 4=late37 Z d36 := by
    change (rows.getD (base+37) []).take 4=
      (step 36 ((rows.getD (base+36) []).take 5) d36.val).take 4 at e36
    simpa only [q36five,late37] using e36
  obtain ⟨a37,a37raw,e37⟩ := caps_forward_prefix width rows hc base hb
    37 (by decide) 4 (by decide) (Nat.le_trans (by decide) hw) 4 (by decide)
  have a37cut : a37.val=highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 4 := a37raw
  have q38 : (rows.getD (base+38) []).take 4=late38 Z d36 a37 := by
    change (rows.getD (base+38) []).take 4=
      (step 37 ((rows.getD (base+37) []).take 4) a37.val).take 4 at e37
    simpa only [q37,late38] using e37
  obtain ⟨b38,b38raw,e38⟩ := caps_forward_prefix width rows hc base hb
    38 (by decide) 4 (by decide) (Nat.le_trans (by decide) hw) 4 (by decide)
  have b38cut : b38.val=highCarryAt (rows.getD (base+38) []) (scalarCarry (base+38)) 4 := b38raw
  have q39 : (rows.getD (base+39) []).take 4=late39 Z d36 a37 b38 := by
    change (rows.getD (base+39) []).take 4=
      (step 38 ((rows.getD (base+38) []).take 4) b38.val).take 4 at e38
    simpa only [q38,late39] using e38
  obtain ⟨c39,c39raw,e39⟩ := caps_forward_prefix width rows hc base hb
    39 (by decide) 4 (by decide) (Nat.le_trans (by decide) hw) 4 (by decide)
  have c39cut : c39.val=highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 4 := c39raw
  have q40 : (rows.getD (base+40) []).take 4=late40 Z d36 a37 b38 c39 := by
    change (rows.getD (base+40) []).take 4=
      (step 39 ((rows.getD (base+39) []).take 4) c39.val).take 4 at e39
    simpa only [q39,late40] using e39
  obtain ⟨h40,h40raw,e40⟩ := caps_forward_prefix width rows hc base hb
    40 (by decide) 4 (by decide) (Nat.le_trans (by decide) hw) 3 (by decide)
  have h40cut : h40.val=highCarryAt (rows.getD (base+40) []) (scalarCarry (base+40)) 4 := h40raw
  have q41 : (rows.getD (base+41) []).take 3=late41 Z d36 a37 b38 c39 h40 := by
    change (rows.getD (base+41) []).take 3=
      (step 40 ((rows.getD (base+40) []).take 4) h40.val).take 3 at e40
    simpa only [q40,late41] using e40
  have ports37 := edge_ports width (base+37) _ _
    (actual_edge width rows hc (base+37) (phase_lt base 37 hb (by decide)))
  have ports41 := edge_ports width (base+41) _ _
    (actual_edge width rows hc (base+41) (phase_lt base 41 hb (by decide)))
  let e41 : Fin 2 := ⟨highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 3,
    Nat.lt_succ_of_le (ports41.2.2.2.2.1 3)⟩
  have e41cut : e41.val=highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 3 := rfl
  have gate37 : ((late37 Z d36).getD 3 0+a37.val)/10=1 :=
    carry_gate _ _ 3 1 a37.val _
      (by rw [ports37.1]; exact Nat.lt_of_lt_of_le (by decide : 3<5) hw)
      fixed_ports.1 a37cut.symm (take_value _ _ 4 3 (by decide) q37)
  have gate41 : ((late41 Z d36 a37 b38 c39 h40).getD 2 0+e41.val)/10=0 :=
    carry_gate _ _ 2 0 e41.val _
      (by rw [ports41.1]; exact Nat.lt_of_lt_of_le (by decide : 2<5) hw)
      fixed_ports.2 e41cut.symm (take_value _ _ 3 2 (by decide) q41)
  have chosen := late_selection Z d36 a37 b38 c39 h40 e41 gate37 gate41
  have fixed36 : (rows.getD (base+36) []).take 5=[13,17,3,0,9] := by
    simpa only [chosen.1] using q36five
  have cut36 : highCarryAt (rows.getD (base+36) []) (scalarCarry (base+36)) 5=1 :=
    d36cut.symm.trans chosen.2.1
  have cut37 : highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 4=1 :=
    a37cut.symm.trans chosen.2.2
  obtain ⟨prev,next35,next36,lt35,lt36,clockA,advanceA,clockB,advanceB⟩ :=
    moving_phases base hb
  have edgeA0 := actual_edge width rows hc (base+35) lt35
  have edgeA : edgeB width ((base+36)-1) (rows.getD (base+35) [])
      (rows.getD (base+36) [])=true := by simpa only [prev,next35] using edgeA0
  have edgeB0 := actual_edge width rows hc (base+36) lt36
  have edgeB' : edgeB width (base+36) (rows.getD (base+36) [])
      (rows.getD (base+37) [])=true := by simpa only [next36] using edgeB0
  have lo : lowCarryAt (rows.getD (base+36) [])
      (leftLow (base+36) (cut (base+36))) 5=0 := by
    change (norm ((rows.getD (base+36) []).take 5)
      (leftLow (base+36) (cut (base+36)))).2=0
    rw [fixed36]
    exact low_exit_zero _ (leftLow_le_one _ _)
  have value36 : (rows.getD (base+36) []).getD 4 0=9 :=
    take_value _ _ 5 4 (by decide) fixed36
  have prevB : highDigitAt (rows.getD (base+36) []) (scalarCarry (base+36)) 4=0 := by
    rw [highDigitAt_eq _ _ 4
      (by rw [ports36.1]; exact Nat.lt_of_lt_of_le (by decide : 4<5) hw)]
    change ((rows.getD (base+36) []).getD 4 0+
      highCarryAt (rows.getD (base+36) []) (scalarCarry (base+36)) 5)%10=0
    rw [value36,cut36]
  have nextCut : highCarryAt (rows.getD (base+37) [])
      (scalarCarry ((base+36+1)%240)) 4=1 := by simpa only [next36] using cut37
  exact MovingColumnTrap.moving_no_trap width (base+36)
    (rows.getD (base+35) []) (rows.getD (base+36) []) (rows.getD (base+37) [])
    edgeA edgeB' clockA advanceA clockB advanceB 5 (by decide) hw lo cut36 nextCut prevB

theorem caps_phase33_six_twelve_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (q33 : (rows.getD (base+33) []).take 4=[10,3,6,12]) : False := by
  have small33 : (rows.getD (base+33) []).take 3=[10,3,6] := by
    have crop := congrArg (List.take 3) q33
    simpa only [List.take_take] using crop
  have ports := Terminal25TwoEightClosed.caps_phase33_six_ports width rows hc base hb small33
  obtain ⟨a,araw,e33⟩ := caps_forward_prefix width rows hc base hb
    33 (by decide) 4 (by decide) (Nat.le_trans (by decide) hw) 4 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4 := araw
  have q34 : (rows.getD (base+34) []).take 4=early34 a := by
    change (rows.getD (base+34) []).take 4=
      (step 33 ((rows.getD (base+33) []).take 4) a.val).take 4 at e33
    simpa only [q33,early34] using e33
  obtain ⟨b,braw,e34⟩ := caps_forward_prefix width rows hc base hb
    34 (by decide) 4 (by decide) (Nat.le_trans (by decide) hw) 4 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+34) []) (scalarCarry (base+34)) 4 := braw
  have q35 : (rows.getD (base+35) []).take 4=early35 a b := by
    change (rows.getD (base+35) []).take 4=
      (step 34 ((rows.getD (base+34) []).take 4) b.val).take 4 at e34
    simpa only [q34,early35] using e34
  obtain ⟨c,craw,e35⟩ := caps_forward_prefix width rows hc base hb
    35 (by decide) 4 (by decide) (Nat.le_trans (by decide) hw) 4 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 4 := craw
  have q36 : (rows.getD (base+36) []).take 4=early36 a b c := by
    change (rows.getD (base+36) []).take 4=
      (step 35 ((rows.getD (base+35) []).take 4) c.val).take 4 at e35
    simpa only [q35,early36] using e35
  have ports35 := edge_ports width (base+35) _ _
    (actual_edge width rows hc (base+35) (phase_lt base 35 hb (by decide)))
  have gate35 : ((early35 a b).getD 3 0+c.val)/10=1 :=
    carry_gate _ _ 3 1 c.val _
      (by rw [ports35.1]; exact Nat.lt_of_lt_of_le (by decide : 3<5) hw)
      ports.2.1 ccut.symm (take_value _ _ 4 3 (by decide) q35)
  have chosen := twelve_selection a b c gate35
  have fixed36 : (rows.getD (base+36) []).take 4=[13,17,3,0] :=
    q36.trans chosen.2.2.2.2
  exact caps_phase36_thirteen_seventeen_three_zero_excluded width rows hc base hb hw fixed36

theorem caps_low11_phase13_seven_eleven_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=9) : False := by
  obtain ⟨hw,_prior,_q29,_cut29,_cut31,q33⟩ :=
    Terminal25TwoSevenBridge.caps_low11_phase13_seven_eleven_nine_seven_fixed
      width rows hc base hb k11 hentry hfifth hsixth hcut heighth
  exact caps_phase33_six_twelve_excluded width rows hc base hb
    (Nat.le_trans (by decide) hw) q33

#print axioms caps_phase37_twelve_eleven_three_ports
#print axioms caps_phase36_thirteen_seventeen_three_zero_excluded
#print axioms caps_phase33_six_twelve_excluded
#print axioms caps_low11_phase13_seven_eleven_nine_excluded
end W20ScalarT240.Terminal33SixTwelveClosed
