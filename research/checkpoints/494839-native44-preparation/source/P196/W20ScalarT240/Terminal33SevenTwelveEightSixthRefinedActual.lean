import P196.W20ScalarT240.Terminal33SevenTwelveEightSixthRefinedAlgebra
import P196.W20ScalarT240.Terminal33SevenTwelveEightFiveRefinedActual
import P196.W20ScalarT240.Terminal45TripleFutureActual

namespace W20ScalarT240.Terminal33SevenTwelveEightSixthRefined
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤45) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [take_getD q n i hi] using value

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

private theorem carry_gate (q : List Nat) (input i oldCut lastCut value : Nat)
    (hi : i<q.length)
    (hold : highCarryAt q input i=oldCut)
    (hlast : highCarryAt q input (i+1)=lastCut)
    (hvalue : q.getD i 0=value) : (value+lastCut)/10=oldCut := by
  have recurrence := highCarryAt_eq q input i hi
  rw [hold,hlast,hvalue] at recurrence
  exact recurrence.symm


theorem caps_phase41_seven_fourteen_fourth_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+41) []).take 3=[2,7,14]) :
    15≤(rows.getD (base+41) []).getD 3 0 := by
  by_cases lower : 15≤(rows.getD (base+41) []).getD 3 0
  · exact lower
  have upper : (rows.getD (base+41) []).getD 3 0≤14 := by omega
  have hw : 4≤width := Nat.le_trans (by decide) (caps_width_five width rows hc)
  have p41:=edge_ports width (base+41) _ _
    (actual_edge width rows hc (base+41) (phase_lt base 41 hb (by decide)))
  have p42:=edge_ports width (base+42) _ _
    (actual_edge width rows hc (base+42) (phase_lt base 42 hb (by decide)))
  have p43:=edge_ports width (base+43) _ _
    (actual_edge width rows hc (base+43) (phase_lt base 43 hb (by decide)))
  let X : Fin 19 := ⟨(rows.getD (base+41) []).getD 3 0,by omega⟩
  have q41 : (rows.getD (base+41) []).take 4=[2,7,14,X.val] := by
    calc
      _ = (rows.getD (base+41) []).take 3 ++ [X.val] :=
        take_succ_getD _ 3 (by rw [p41.1]; omega)
      _ = [2,7,14,X.val] := congrArg (fun q : List Nat => q ++ [X.val]) entry
  obtain ⟨u41,w43,x41,a41,b41,c41,d41,h47,old⟩:=
    Terminal41TripleFuture.caps_phase41_triple_profile width rows hc base hb
  have second : (rows.getD (base+41) []).getD 1 0=7 :=
    take_value _ _ 3 1 (by decide) entry
  have old_second : (rows.getD (base+41) []).getD 1 0=3+4*u41.val+w43.val :=
    take_value _ _ 3 1 (by decide) old.q41
  have ports : u41.val=1 ∧ w43.val=0 := by
    have ub:=u41.isLt
    have wb:=w43.isLt
    omega
  have xx : x41.val=14 := old.xval.trans (take_value _ _ 3 2 (by decide) entry)
  have tail : Terminal41TripleFuture.TailProfile 1 0 14
      a41.val b41.val c41.val h47.val _ _ _ := by
    simpa only [ports.1,ports.2,xx] using old.reduced.2.2
  have forced:=fourteen_ports a41.val b41.val c41.val h47.val _ _ _ tail
  have cut41 : highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 3=1 :=
    old.acut.symm.trans forced.1
  have cut42 : highCarryAt (rows.getD (base+42) []) (scalarCarry (base+42)) 3=1 :=
    old.bcut.symm.trans forced.2.1
  have cut43 : highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 3=0 :=
    old.ccut.symm.trans forced.2.2.1
  obtain ⟨a,acut,e41⟩:=caps_forward_prefix width rows hc base hb
    41 (by decide) 4 (by decide) hw 4 (by decide)
  have gate41 : (X.val+a.val)/10=1 :=
    carry_gate _ _ 3 1 a.val X.val (by rw [p41.1]; omega)
      cut41 acut.symm rfl
  let U : Fin 19 := ⟨first4 X.val a.val,Nat.lt_succ_of_le (first4_bound _ _)⟩
  have q42 : (rows.getD (base+42) []).take 4=[4,15,9,U.val] := by
    change (rows.getD (base+42) []).take 4=
      (step 41 ((rows.getD (base+41) []).take 4) a.val).take 4 at e41
    rw [q41] at e41
    exact e41.trans (fourteen42 X a gate41)
  obtain ⟨b,bcut,e42⟩:=caps_forward_prefix width rows hc base hb
    42 (by decide) 4 (by decide) hw 4 (by decide)
  have gate42 : (U.val+b.val)/10=1 :=
    carry_gate _ _ 3 1 b.val U.val (by rw [p42.1]; omega)
      cut42 bcut.symm (take_value _ _ 4 3 (by decide) q42)
  let V : Fin 19 := ⟨(U.val+1)%10,by
    have m : (U.val+1)%10<10 := Nat.mod_lt _ (by decide)
    omega⟩
  have q43 : (rows.getD (base+43) []).take 4=[11,10,6,V.val] := by
    change (rows.getD (base+43) []).take 4=
      (step 42 ((rows.getD (base+42) []).take 4) b.val).take 4 at e42
    rw [q42] at e42
    exact e42.trans (fourteen43 U b gate42)
  obtain ⟨c,ccut,e43⟩:=caps_forward_prefix width rows hc base hb
    43 (by decide) 4 (by decide) hw 4 (by decide)
  have gate43 : (V.val+c.val)/10=0 :=
    carry_gate _ _ 3 0 c.val V.val (by rw [p43.1]; omega)
      cut43 ccut.symm (take_value _ _ 4 3 (by decide) q43)
  let W : Fin 19 := ⟨next4 V.val c.val,Nat.lt_succ_of_le (next4_bound _ _)⟩
  have q44 : (rows.getD (base+44) []).take 4=[3,1,13,W.val] := by
    change (rows.getD (base+44) []).take 4=
      (step 43 ((rows.getD (base+43) []).take 4) c.val).take 4 at e43
    rw [q43] at e43
    exact e43.trans (fourteen44 V c gate43)
  obtain ⟨d,dcut,e44⟩:=caps_forward_prefix width rows hc base hb
    44 (by decide) 4 (by decide) hw 3 (by decide)
  have q45 : (rows.getD (base+45) []).take 3=[4,5,last3 W.val d.val] := by
    change (rows.getD (base+45) []).take 3=
      (step 44 ((rows.getD (base+44) []).take 4) d.val).take 3 at e44
    rw [q44] at e44
    exact e44.trans (fourteen45 W d)
  have image : last3 W.val d.val≤7 :=
    short_fourth_image X.val a.val b.val c.val d.val upper
      (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt)
      (Nat.le_of_lt_succ c.isLt) (Nat.le_of_lt_succ d.isLt) gate41 gate42
  obtain ⟨j45,r47,x45,a45,b45,c45,d45,p49,h51,late⟩:=
    Terminal45TripleFuture.caps_phase45_triple_profile width rows hc base hb
  have jzero : j45.val=0 := late.jcut.trans (old.wcut.symm.trans ports.2)
  have xsmall : x45.val≤7 := by
    rw [late.xval,take_value _ _ 3 2 (by decide) q45]
    exact image
  have target:=late.gate45
  rw [jzero] at target
  have ab:=a45.isLt
  exact False.elim (by omega)

structure IncomingProfile (rows : List (List Nat)) (base : Nat)
    (r : Fin 19) (e : Fin 2) : Prop where
  rval : r.val=(rows.getD (base+32) []).getD 6 0
  ecut : e.val=highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 7
  q32 : (rows.getD (base+32) []).take 7=[18,1,6,6,2,1,r.val]
  q33 : (rows.getD (base+33) []).take 6=incoming33 r.val e.val
  cut32six : highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 6=
    (r.val+e.val)/10
  sixth33 : (rows.getD (base+33) []).getD 5 0=r.val%10+1+(r.val+e.val)/10
  upper : (rows.getD (base+33) []).getD 5 0≤11

theorem caps_exceptional_incoming33_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (old : Terminal13SevenTenThirteenFiveZeroReturn.ExceptionalReturnProfile width rows base) :
    ∃ r : Fin 19, ∃ e : Fin 2, IncomingProfile rows base r e := by
  obtain ⟨a21,b21,c21,d21,zero,a25,b25,c25,d25,tail,a29,b29,c29,d29,e33,bridge⟩:=old.joint
  have q32six : (rows.getD (base+32) []).take 6=[18,1,6,6,2,1] := by
    have h:=bridge.q32
    rw [bridge.a_one,bridge.c_zero] at h
    exact h.trans (old_bridge32 b29)
  have hw:=old.width_eleven
  have p32:=edge_ports width (base+32) _ _
    (actual_edge width rows hc (base+32) (phase_lt base 32 hb (by decide)))
  let raw := (rows.getD (base+32) []).getD 6 0
  have q32raw : (rows.getD (base+32) []).take 7=[18,1,6,6,2,1,raw] := by
    calc
      _ = (rows.getD (base+32) []).take 6 ++ [raw] :=
        take_succ_getD _ 6 (by rw [p32.1]; omega)
      _ = [18,1,6,6,2,1,raw] := congrArg (fun q : List Nat => q ++ [raw]) q32six
  have rb : raw≤18 := p32.2.2.1 raw (List.mem_of_mem_take (by rw [q32raw]; simp))
  let R : Fin 19 := ⟨raw,Nat.lt_succ_of_le rb⟩
  have q32 : (rows.getD (base+32) []).take 7=[18,1,6,6,2,1,R.val] := q32raw
  obtain ⟨e,ecut,e32⟩:=caps_forward_prefix width rows hc base hb
    32 (by decide) 7 (by decide) (by omega) 6 (by decide)
  have q33 : (rows.getD (base+33) []).take 6=incoming33 R.val e.val := by
    change (rows.getD (base+33) []).take 6=
      (step 32 ((rows.getD (base+32) []).take 7) e.val).take 6 at e32
    simpa only [q32,incoming33] using e32
  have rec32:=highCarryAt_eq (rows.getD (base+32) []) (scalarCarry (base+32))
    6 (by rw [p32.1]; omega)
  have cut32six : highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 6=
      (R.val+e.val)/10 := by
    rw [take_value _ _ 7 6 (by decide) q32,←ecut] at rec32
    exact rec32
  have sixth33 : (rows.getD (base+33) []).getD 5 0=R.val%10+1+(R.val+e.val)/10 :=
    (take_value _ _ 6 5 (by decide) q33).trans (incoming33_sixth R e)
  have upper : (rows.getD (base+33) []).getD 5 0≤11 := by
    rw [sixth33]
    exact incoming33_upper R.val e.val (Nat.le_of_lt_succ R.isLt) (Nat.le_of_lt_succ e.isLt)
  exact ⟨R,e,{
    rval:=rfl,ecut:=ecut,q32:=q32,q33:=q33,cut32six:=cut32six,sixth33:=sixth33,upper:=upper }⟩

private theorem actual_small_sixth_image
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (z : Fin 12)
    (entry : (rows.getD (base+33) []).take 6=[10,7,12,8,3,z.val])
    (cut33 : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 5=1)
    (cut35 : highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 5=0)
    (cut37 : highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 4=0) :
    SmallFifth ((rows.getD (base+37) []).getD 4 0) := by
  have p33:=edge_ports width (base+33) _ _
    (actual_edge width rows hc (base+33) (phase_lt base 33 hb (by decide)))
  have p35:=edge_ports width (base+35) _ _
    (actual_edge width rows hc (base+35) (phase_lt base 35 hb (by decide)))
  have p37:=edge_ports width (base+37) _ _
    (actual_edge width rows hc (base+37) (phase_lt base 37 hb (by decide)))
  obtain ⟨a,acut,e33⟩:=caps_forward_prefix width rows hc base hb
    33 (by decide) 6 (by decide) hw 6 (by decide)
  have q34 : (rows.getD (base+34) []).take 6=six34 z.val a.val := by
    change (rows.getD (base+34) []).take 6=
      (step 33 ((rows.getD (base+33) []).take 6) a.val).take 6 at e33
    simpa only [entry,six34] using e33
  obtain ⟨b,bcut,e34⟩:=caps_forward_prefix width rows hc base hb
    34 (by decide) 6 (by decide) hw 6 (by decide)
  have q35 : (rows.getD (base+35) []).take 6=six35 z.val a.val b.val := by
    change (rows.getD (base+35) []).take 6=
      (step 34 ((rows.getD (base+34) []).take 6) b.val).take 6 at e34
    simpa only [q34,six35] using e34
  obtain ⟨c,ccut,e35⟩:=caps_forward_prefix width rows hc base hb
    35 (by decide) 6 (by decide) hw 6 (by decide)
  have q36 : (rows.getD (base+36) []).take 6=six36 z.val a.val b.val c.val := by
    change (rows.getD (base+36) []).take 6=
      (step 35 ((rows.getD (base+35) []).take 6) c.val).take 6 at e35
    simpa only [q35,six36] using e35
  obtain ⟨d,dcut,e36⟩:=caps_forward_prefix width rows hc base hb
    36 (by decide) 6 (by decide) hw 5 (by decide)
  have q37 : (rows.getD (base+37) []).take 5=six37 z.val a.val b.val c.val d.val := by
    change (rows.getD (base+37) []).take 5=
      (step 36 ((rows.getD (base+36) []).take 6) d.val).take 5 at e36
    simpa only [q36,six37] using e36
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 5,
    Nat.lt_succ_of_le (p37.2.2.2.2.1 5)⟩
  have source : (z.val+a.val)/10=1 :=
    carry_gate _ _ 5 1 a.val z.val (by rw [p33.1]; omega)
      cut33 acut.symm (take_value _ _ 6 5 (by decide) entry)
  have middle : ((six35 z.val a.val b.val).getD 5 0+c.val)/10=0 :=
    carry_gate _ _ 5 0 c.val _ (by rw [p35.1]; omega)
      cut35 ccut.symm (take_value _ _ 6 5 (by decide) q35)
  have target : ((six37 z.val a.val b.val c.val d.val).getD 4 0+e.val)/10=0 :=
    carry_gate _ _ 4 0 e.val _ (by rw [p37.1]; omega)
      cut37 rfl (take_value _ _ 5 4 (by decide) q37)
  have selected:=small_sixth_image z a b c d e source middle target
  rw [take_value _ _ 5 4 (by decide) q37]
  exact selected.2.2

private theorem actual_small_fifth_upper
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (y : Fin 19) (small : SmallFifth y.val)
    (entry : (rows.getD (base+37) []).take 5=[12,11,9,8,y.val])
    (cut37 : highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 4=0)
    (cut39 : highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 4=1) :
    (rows.getD (base+41) []).getD 3 0≤14 := by
  have hw:=caps_width_five width rows hc
  have p37:=edge_ports width (base+37) _ _
    (actual_edge width rows hc (base+37) (phase_lt base 37 hb (by decide)))
  have p39:=edge_ports width (base+39) _ _
    (actual_edge width rows hc (base+39) (phase_lt base 39 hb (by decide)))
  obtain ⟨a,acut,e37⟩:=caps_forward_prefix width rows hc base hb
    37 (by decide) 5 (by decide) hw 5 (by decide)
  have q38 : (rows.getD (base+38) []).take 5=five38 y.val a.val := by
    change (rows.getD (base+38) []).take 5=
      (step 37 ((rows.getD (base+37) []).take 5) a.val).take 5 at e37
    simpa only [entry,five38] using e37
  obtain ⟨b,bcut,e38⟩:=caps_forward_prefix width rows hc base hb
    38 (by decide) 5 (by decide) hw 5 (by decide)
  have q39 : (rows.getD (base+39) []).take 5=five39 y.val a.val b.val := by
    change (rows.getD (base+39) []).take 5=
      (step 38 ((rows.getD (base+38) []).take 5) b.val).take 5 at e38
    simpa only [q38,five39] using e38
  obtain ⟨c,ccut,e39⟩:=caps_forward_prefix width rows hc base hb
    39 (by decide) 5 (by decide) hw 5 (by decide)
  have q40 : (rows.getD (base+40) []).take 5=five40 y.val a.val b.val c.val := by
    change (rows.getD (base+40) []).take 5=
      (step 39 ((rows.getD (base+39) []).take 5) c.val).take 5 at e39
    simpa only [q39,five40] using e39
  obtain ⟨d,dcut,e40⟩:=caps_forward_prefix width rows hc base hb
    40 (by decide) 5 (by decide) hw 4 (by decide)
  have q41 : (rows.getD (base+41) []).take 4=five41 y.val a.val b.val c.val d.val := by
    change (rows.getD (base+41) []).take 4=
      (step 40 ((rows.getD (base+40) []).take 5) d.val).take 4 at e40
    simpa only [q40,five41] using e40
  have source : (y.val+a.val)/10=0 :=
    carry_gate _ _ 4 0 a.val y.val (by rw [p37.1]; omega)
      cut37 acut.symm (take_value _ _ 5 4 (by decide) entry)
  have middle : ((five39 y.val a.val b.val).getD 4 0+c.val)/10=1 :=
    carry_gate _ _ 4 1 c.val _ (by rw [p39.1]; omega)
      cut39 ccut.symm (take_value _ _ 5 4 (by decide) q39)
  rw [take_value _ _ 4 3 (by decide) q41]
  exact small_fifth_image y a b c d small source middle

structure ExceptionalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal33SevenTwelveEightFiveRefined.ExceptionalProfile width rows base
  incoming : ∃ r : Fin 19, ∃ e : Fin 2, IncomingProfile rows base r e
  sixth33_upper : (rows.getD (base+33) []).getD 5 0≤11
  cut33five : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 5=0
  cut35five : highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 5=1
  q37 : (rows.getD (base+37) []).take 4=[12,11,9,7]
  third41 : (rows.getD (base+41) []).getD 2 0=9 ∨
    (rows.getD (base+41) []).getD 2 0=10

private theorem refine_exceptional
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p : Terminal33SevenTwelveEightFiveRefined.ExceptionalProfile width rows base) :
    ExceptionalProfile width rows base := by
  obtain ⟨r,e,incoming⟩:=caps_exceptional_incoming33_profile width rows hc base hb p.prior.prior
  obtain ⟨A,B,C,D,E,t,a,b,c,d,h⟩:=p.refined.prior
  have hw:=p.prior.prior.width_eleven
  have p33:=edge_ports width (base+33) _ _
    (actual_edge width rows hc (base+33) (phase_lt base 33 hb (by decide)))
  have p37:=edge_ports width (base+37) _ _
    (actual_edge width rows hc (base+37) (phase_lt base 37 hb (by decide)))
  have p41:=edge_ports width (base+41) _ _
    (actual_edge width rows hc (base+41) (phase_lt base 41 hb (by decide)))
  have not_one : ¬A.val=1 := by
    intro Aone
    have Czero : C.val=0 := by
      have opposite:=h.source_opposite
      omega
    have cut33 : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 5=1 :=
      h.prior.acut.symm.trans Aone
    have cut35 : highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 5=0 :=
      h.prior.ccut.symm.trans Czero
    let Z : Fin 12 := ⟨(rows.getD (base+33) []).getD 5 0,Nat.lt_succ_of_le incoming.upper⟩
    have q33 : (rows.getD (base+33) []).take 6=[10,7,12,8,3,Z.val] := by
      calc
        _ = (rows.getD (base+33) []).take 5 ++ [Z.val] :=
          take_succ_getD _ 5 (by rw [p33.1]; omega)
        _ = [10,7,12,8,3,Z.val] :=
          congrArg (fun q : List Nat => q ++ [Z.val]) p.prior.prior.q33
    have small:=actual_small_sixth_image width rows hc base hb (by omega) Z q33
      cut33 cut35 p.refined.cut37_four
    have fourth37 : (rows.getD (base+37) []).getD 3 0=8 := by
      rcases h.prior.selected.2.2 with low | high
      · have impossible:=low.1
        omega
      · have value:=high.2.1
        omega
    have q37four : (rows.getD (base+37) []).take 4=[12,11,9,8] := by
      simpa only [h.tval,fourth37] using h.q37
    let Y : Fin 19 := ⟨(rows.getD (base+37) []).getD 4 0,by
      have values:=small
      unfold SmallFifth at values
      omega⟩
    have q37 : (rows.getD (base+37) []).take 5=[12,11,9,8,Y.val] := by
      calc
        _ = (rows.getD (base+37) []).take 4 ++ [Y.val] :=
          take_succ_getD _ 4 (by rw [p37.1]; omega)
        _ = [12,11,9,8,Y.val] := congrArg (fun q : List Nat => q ++ [Y.val]) q37four
    have ports41 : highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 4=1 ∧
        (rows.getD (base+41) []).getD 2 0=14 := by
      rcases p.refined.selected with low | high
      · have impossible:=low.1
        omega
      · exact high.2
    have q41 : (rows.getD (base+41) []).take 3=[2,7,14] := by
      calc
        _ = (rows.getD (base+41) []).take 2 ++ [(rows.getD (base+41) []).getD 2 0] :=
          take_succ_getD _ 2 (by rw [p41.1]; omega)
        _ = [2,7] ++ [14] := by rw [h.pair41,ports41.2]
        _ = _ := rfl
    have upper:=actual_small_fifth_upper width rows hc base hb Y small q37
      p.refined.cut37_four ports41.1
    have lower:=caps_phase41_seven_fourteen_fourth_lower width rows hc base hb q41
    omega
  have Azero : A.val=0 := by
    have ab:=A.isLt
    omega
  have Cone : C.val=1 := by
    have opposite:=h.source_opposite
    omega
  have fourth37 : (rows.getD (base+37) []).getD 3 0=7 := by
    rcases h.prior.selected.2.2 with low | high
    · exact low.2.2
    · have impossible:=high.1
      omega
  have q37 : (rows.getD (base+37) []).take 4=[12,11,9,7] := by
    simpa only [h.tval,fourth37] using h.q37
  have third41 : (rows.getD (base+41) []).getD 2 0=9 ∨
      (rows.getD (base+41) []).getD 2 0=10 := by
    rcases p.refined.selected with low | high
    · have value : (rows.getD (base+41) []).getD 2 0=9+c.val := by
        simpa only [←h.ccut] using low.2
      have cb:=c.isLt
      omega
    · have impossible:=high.1
      omega
  exact {
    prior:=p,incoming:=⟨r,e,incoming⟩,sixth33_upper:=incoming.upper
    cut33five:=h.prior.acut.symm.trans Azero,cut35five:=h.prior.ccut.symm.trans Cone
    q37:=q37,third41:=third41 }

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal33SevenTwelveEightFiveRefined.OriginalProfile width rows base k11
  exceptional : (rows.getD (base+25) []).getD 4 0=9 →
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5=1 →
    ((rows.getD (base+17) []).getD 9 0=4 ∨ (rows.getD (base+17) []).getD 9 0=9) →
    ExceptionalProfile width rows base

theorem caps_low11_phase13_five_zero_incoming_forty_one_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13) :
    OriginalProfile width rows base k11 := by
  have prior:=Terminal33SevenTwelveEightFiveRefined.caps_low11_phase13_five_zero_forty_one_refined_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  refine { prior:=prior,exceptional:=?_ }
  intro fifth25 cut25 large
  exact refine_exceptional width rows hc base hb (prior.exceptional fifth25 cut25 large)

theorem caps_low11_phase13_five_zero_incoming_forty_one_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13)
    (fifth25 : (rows.getD (base+25) []).getD 4 0=9)
    (cut25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5=1)
    (large : (rows.getD (base+17) []).getD 9 0=4 ∨ (rows.getD (base+17) []).getD 9 0=9) :
    (rows.getD (base+33) []).getD 5 0≤11 ∧
    highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 5=0 ∧
    highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 5=1 ∧
    (rows.getD (base+37) []).take 4=[12,11,9,7] ∧
    highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 4=0 ∧
    ((rows.getD (base+41) []).getD 2 0=9 ∨ (rows.getD (base+41) []).getD 2 0=10) := by
  have p:=caps_low11_phase13_five_zero_incoming_forty_one_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  have q:=p.exceptional fifth25 cut25 large
  exact ⟨q.sixth33_upper,q.cut33five,q.cut35five,q.q37,q.prior.refined.cut37_four,q.third41⟩

#print axioms caps_phase41_seven_fourteen_fourth_lower
#print axioms caps_exceptional_incoming33_profile
#print axioms caps_low11_phase13_five_zero_incoming_forty_one_profile
#print axioms caps_low11_phase13_five_zero_incoming_forty_one_ports
end W20ScalarT240.Terminal33SevenTwelveEightSixthRefined
