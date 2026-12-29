import P196.W20ScalarT240.Terminal33SevenTwelveEightTenFutureAlgebra
import P196.W20ScalarT240.Terminal33SevenTwelveEightSixthRefinedActual

namespace W20ScalarT240.Terminal33SevenTwelveEightTenFuture
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
open Terminal33SevenTwelveEightSixthRefined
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

theorem caps_phase41_seven_nine_fourth_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+41) []).take 3=[2,7,9]) :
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
  have q41 : (rows.getD (base+41) []).take 4=[2,7,9,X.val] := by
    calc
      _ = (rows.getD (base+41) []).take 3 ++ [X.val] :=
        take_succ_getD _ 3 (by rw [p41.1]; omega)
      _ = [2,7,9,X.val] := congrArg (fun q : List Nat => q ++ [X.val]) entry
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
  have xx : x41.val=9 := old.xval.trans (take_value _ _ 3 2 (by decide) entry)
  have tail : Terminal41TripleFuture.TailProfile 1 0 9
      a41.val b41.val c41.val h47.val _ _ _ := by
    simpa only [ports.1,ports.2,xx] using old.reduced.2.2
  have forced:=nine_ports a41.val b41.val c41.val h47.val _ _ _ tail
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
  let U : Fin 19 := ⟨first9 X.val a.val,Nat.lt_succ_of_le (first9_bound _ _)⟩
  have q42 : (rows.getD (base+42) []).take 4=[4,15,9,U.val] := by
    change (rows.getD (base+42) []).take 4=
      (step 41 ((rows.getD (base+41) []).take 4) a.val).take 4 at e41
    rw [q41] at e41
    exact e41.trans (nine42 X a gate41)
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
    short_ninth_image X.val a.val b.val c.val d.val upper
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

theorem caps_phase39_five_cut4_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+39) []).take 4=[10,9,13,5]) :
    highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 4=1 := by
  have hw:=caps_width_five width rows hc
  have p39:=edge_ports width (base+39) _ _
    (actual_edge width rows hc (base+39) (phase_lt base 39 hb (by decide)))
  have hbnd:=p39.2.2.2.2.1 4
  by_cases one : highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 4=1
  · exact one
  have zero : highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 4=0 := by omega
  let raw := (rows.getD (base+39) []).getD 4 0
  have q39raw : (rows.getD (base+39) []).take 5=[10,9,13,5,raw] := by
    calc
      _ = (rows.getD (base+39) []).take 4 ++ [raw] :=
        take_succ_getD _ 4 (by rw [p39.1]; omega)
      _ = [10,9,13,5,raw] := congrArg (fun q : List Nat => q ++ [raw]) entry
  have bound : raw≤18 := p39.2.2.1 raw (List.mem_of_mem_take (by rw [q39raw]; simp))
  let V : Fin 19 := ⟨raw,Nat.lt_succ_of_le bound⟩
  have q39 : (rows.getD (base+39) []).take 5=[10,9,13,5,V.val] := q39raw
  obtain ⟨c,ccut,e39⟩:=caps_forward_prefix width rows hc base hb
    39 (by decide) 5 (by decide) hw 5 (by decide)
  have gate39 : (V.val+c.val)/10=0 :=
    carry_gate _ _ 4 0 c.val V.val (by rw [p39.1]; omega)
      zero ccut.symm (take_value _ _ 5 4 (by decide) q39)
  let W : Fin 19 := ⟨next4 V.val c.val,Nat.lt_succ_of_le (next4_bound _ _)⟩
  have q40 : (rows.getD (base+40) []).take 5=[2,0,7,11,W.val] := by
    change (rows.getD (base+40) []).take 5=
      (step 39 ((rows.getD (base+39) []).take 5) c.val).take 5 at e39
    rw [q39] at e39
    exact e39.trans (low39_40 V c gate39)
  obtain ⟨d,dcut,e40⟩:=caps_forward_prefix width rows hc base hb
    40 (by decide) 5 (by decide) hw 4 (by decide)
  have q41 : (rows.getD (base+41) []).take 4=[2,7,9,low_last W.val d.val] := by
    change (rows.getD (base+41) []).take 4=
      (step 40 ((rows.getD (base+40) []).take 5) d.val).take 4 at e40
    rw [q40] at e40
    exact e40.trans (low40_41 W d)
  have small41 : (rows.getD (base+41) []).take 3=[2,7,9] := by
    have h:=congrArg (fun q : List Nat => q.take 3) q41
    simpa only [List.take_take,show min 3 4=3 by decide] using h
  have upper : (rows.getD (base+41) []).getD 3 0≤11 := by
    rw [take_value _ _ 4 3 (by decide) q41]
    exact low_last_upper W.val d.val (Nat.le_of_lt_succ W.isLt) (Nat.le_of_lt_succ d.isLt)
  have lower:=caps_phase41_seven_nine_fourth_lower width rows hc base hb small41
  exact False.elim (by omega)

structure ExceptionalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal33SevenTwelveEightSixthRefined.ExceptionalProfile width rows base
  q39 : (rows.getD (base+39) []).take 4=[10,9,13,5]
  cut39_four : highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 4=1
  q41 : (rows.getD (base+41) []).take 3=[2,7,10]

private theorem refine_exceptional
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p : Terminal33SevenTwelveEightSixthRefined.ExceptionalProfile width rows base) :
    ExceptionalProfile width rows base := by
  obtain ⟨A,B,C,D,E,t,a,b,c,d,h⟩:=p.prior.refined.prior
  have tseven : t.val=7 := h.tval.trans (take_value _ _ 4 3 (by decide) p.q37)
  have azero : a.val=0 := h.acut.trans p.prior.refined.cut37_four
  have q39 : (rows.getD (base+39) []).take 4=[10,9,13,5] := by
    have q:=h.q39
    rw [tseven,azero,old39_five b] at q
    exact q
  have cut39:=caps_phase39_five_cut4_one width rows hc base hb q39
  have third41 : (rows.getD (base+41) []).getD 2 0=10 := by
    have selected:=h.selected
    have cone : c.val=1 := h.ccut.trans cut39
    unfold Terminal33SevenTwelveEightFiveFuture.Selection at selected
    omega
  have hw:=caps_width_five width rows hc
  have p41:=edge_ports width (base+41) _ _
    (actual_edge width rows hc (base+41) (phase_lt base 41 hb (by decide)))
  have q41 : (rows.getD (base+41) []).take 3=[2,7,10] := by
    calc
      _ = (rows.getD (base+41) []).take 2 ++ [(rows.getD (base+41) []).getD 2 0] :=
        take_succ_getD _ 2 (by rw [p41.1]; omega)
      _ = [2,7] ++ [10] := by rw [h.pair41,third41]
      _ = _ := rfl
  exact {
    prior:=p,q39:=q39,cut39_four:=cut39,q41:=q41 }

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal33SevenTwelveEightSixthRefined.OriginalProfile width rows base k11
  exceptional : (rows.getD (base+25) []).getD 4 0=9 →
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5=1 →
    ((rows.getD (base+17) []).getD 9 0=4 ∨ (rows.getD (base+17) []).getD 9 0=9) →
    ExceptionalProfile width rows base

theorem caps_low11_phase13_five_zero_forty_one_ten_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13) :
    OriginalProfile width rows base k11 := by
  have prior:=Terminal33SevenTwelveEightSixthRefined.caps_low11_phase13_five_zero_incoming_forty_one_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  refine { prior:=prior,exceptional:=?_ }
  intro fifth25 cut25 large
  exact refine_exceptional width rows hc base hb (prior.exceptional fifth25 cut25 large)

theorem caps_low11_phase13_five_zero_forty_one_ten_ports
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
    highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 5=0 ∧
    highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 5=1 ∧
    (rows.getD (base+37) []).take 4=[12,11,9,7] ∧
    highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 4=0 ∧
    highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 4=1 ∧
    (rows.getD (base+41) []).take 3=[2,7,10] := by
  have p:=caps_low11_phase13_five_zero_forty_one_ten_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  have q:=p.exceptional fifth25 cut25 large
  exact ⟨q.prior.cut33five,q.prior.cut35five,q.prior.q37,
    q.prior.prior.refined.cut37_four,q.cut39_four,q.q41⟩

#print axioms caps_phase41_seven_nine_fourth_lower
#print axioms caps_phase39_five_cut4_one
#print axioms caps_low11_phase13_five_zero_forty_one_ten_profile
#print axioms caps_low11_phase13_five_zero_forty_one_ten_ports
end W20ScalarT240.Terminal33SevenTwelveEightTenFuture
