import P196.W20ScalarT240.Terminal21SevenThreeNextAlgebra
import P196.W20ScalarT240.Terminal21SevenThreeNineActual

namespace W20ScalarT240.Terminal21SevenThreeNext
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤25) : base+s<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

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

private theorem carry_gate (q : List Nat) (input i oldCut newCut value : Nat)
    (hi : i<q.length)
    (hold : highCarryAt q input i=oldCut)
    (hnext : highCarryAt q input (i+1)=newCut)
    (hvalue : q.getD i 0=value) : (value+newCut)/10=oldCut := by
  have link := highCarryAt_eq q input i hi
  rw [hold,hnext,hvalue] at link
  exact link.symm

private theorem actual_forward
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s : Nat) (hs : s≤52) (n : Nat) (hn0 : 0<n) (hn : n≤width)
    (r : Nat) (hr : r≤n-advance s) :
    ∃ a : Fin 2,
      a.val=highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) n ∧
      (rows.getD (base+(s+1)) []).take r=
        (step s ((rows.getD (base+s) []).take n) a.val).take r := by
  obtain ⟨a,cut,out⟩ :=
    caps_forward_prefix width rows hc base hb s hs n hn0 hn r hr
  refine ⟨a,cut,?_⟩
  simpa only [forwardPrefix,step] using out

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (w : Fin 19) (a b c d e : Fin 2) : Prop where
  earlier : ∃ B C D : Fin 2, ∃ T : Fin 4, ∃ E F G H : Fin 2,
    Terminal21SevenThreeNine.ActualProfile rows base B C D T E F G H
  oldFuture : Terminal21SevenThreeNine.Future rows base
  wval : w.val=(rows.getD (base+21) []).getD 6 0
  acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 7
  bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 7
  ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 7
  dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 7
  ecut : e.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6
  q21 : (rows.getD (base+21) []).take 7=[9,5,13,7,3,9,w.val]
  q22 : (rows.getD (base+22) []).take 7=row22 w a
  q23 : (rows.getD (base+23) []).take 7=row23 w a b
  q24 : (rows.getD (base+24) []).take 7=row24 w a b c
  q25 : (rows.getD (base+25) []).take 6=row25 w a b c d
  gate21 : (w.val+a.val)/10=1
  gate22 : ((row22 w a).getD 6 0+b.val)/10=1
  gate23 : ((row23 w a b).getD 6 0+c.val)/10=0
  gate25 : ((row25 w a b c d).getD 5 0+e.val)/10=1
  selected : Selection w.val a.val c.val e.val
    ((rows.getD (base+25) []).getD 5 0)
    (highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 6)

theorem caps_phase21_seven_three_next_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (hentry : (rows.getD (base+21) []).take 6=[9,5,13,7,3,9])
    (hcut : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6=1) :
    ∃ w : Fin 19, ∃ a b c d e : Fin 2, ActualProfile rows base w a b c d e := by
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw
  obtain ⟨B,C,D,T,E,F,G,H,prior⟩ :=
    Terminal21SevenThreeNine.caps_phase21_seven_three_nine_profile
      width rows hc base hb hw6 hentry hcut
  have earlier : ∃ B C D : Fin 2, ∃ T : Fin 4, ∃ E F G H : Fin 2,
      Terminal21SevenThreeNine.ActualProfile rows base B C D T E F G H :=
    ⟨B,C,D,T,E,F,G,H,prior⟩
  have oldFuture := Terminal21SevenThreeNine.profile_future rows base B C D T E F G H prior
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc _ (phase_lt base 21 hb (by decide)))
  let valueW := (rows.getD (base+21) []).getD 6 0
  have q21raw : (rows.getD (base+21) []).take 7=[9,5,13,7,3,9,valueW] := by
    calc
      _ = (rows.getD (base+21) []).take 6 ++ [valueW] :=
        take_succ_getD _ 6
          (by rw [ports21.1]; exact Nat.lt_of_lt_of_le (by decide : 6<7) hw)
      _ = [9,5,13,7,3,9,valueW] :=
        congrArg (fun q : List Nat => q ++ [valueW]) hentry
  have wb : valueW≤18 := ports21.2.2.1 valueW
    (List.mem_of_mem_take (by rw [q21raw]; simp))
  let w : Fin 19 := ⟨valueW,Nat.lt_succ_of_le wb⟩
  have wval : w.val=(rows.getD (base+21) []).getD 6 0 := rfl
  have q21 : (rows.getD (base+21) []).take 7=[9,5,13,7,3,9,w.val] := q21raw
  obtain ⟨a,acut,out21⟩ :=
    actual_forward width rows hc base hb 21 (by decide) 7 (by decide) hw 7 (by decide)
  have q22 : (rows.getD (base+22) []).take 7=row22 w a := by
    simpa only [q21,row22] using out21
  obtain ⟨b,bcut,out22⟩ :=
    actual_forward width rows hc base hb 22 (by decide) 7 (by decide) hw 7 (by decide)
  have q23 : (rows.getD (base+23) []).take 7=row23 w a b := by
    simpa only [q22,row23] using out22
  obtain ⟨c,ccut,out23⟩ :=
    actual_forward width rows hc base hb 23 (by decide) 7 (by decide) hw 7 (by decide)
  have q24 : (rows.getD (base+24) []).take 7=row24 w a b c := by
    simpa only [q23,row24] using out23
  obtain ⟨d,dcut,out24⟩ :=
    actual_forward width rows hc base hb 24 (by decide) 7 (by decide) hw 6 (by decide)
  have q25 : (rows.getD (base+25) []).take 6=row25 w a b c d := by
    simpa only [q24,row25] using out24
  have ports22 := edge_ports width (base+22) _ _
    (actual_edge width rows hc _ (phase_lt base 22 hb (by decide)))
  have ports23 := edge_ports width (base+23) _ _
    (actual_edge width rows hc _ (phase_lt base 23 hb (by decide)))
  have ports24 := edge_ports width (base+24) _ _
    (actual_edge width rows hc _ (phase_lt base 24 hb (by decide)))
  have ports25 := edge_ports width (base+25) _ _
    (actual_edge width rows hc _ (phase_lt base 25 hb (by decide)))
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6,
    Nat.lt_succ_of_le (ports25.2.2.2.2.1 6)⟩
  have ecut : e.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6 := rfl
  have gate21 := carry_gate (rows.getD (base+21) []) (scalarCarry (base+21)) 6
    1 a.val w.val
    (by rw [ports21.1]; exact Nat.lt_of_lt_of_le (by decide : 6<7) hw)
    hcut acut.symm wval.symm
  have gate22 := carry_gate (rows.getD (base+22) []) (scalarCarry (base+22)) 6
    1 b.val ((row22 w a).getD 6 0)
    (by rw [ports22.1]; exact Nat.lt_of_lt_of_le (by decide : 6<7) hw)
    oldFuture.cut22six bcut.symm (take_value _ (row22 w a) 7 6 (by decide) q22)
  have gate23 := carry_gate (rows.getD (base+23) []) (scalarCarry (base+23)) 6
    0 c.val ((row23 w a b).getD 6 0)
    (by rw [ports23.1]; exact Nat.lt_of_lt_of_le (by decide : 6<7) hw)
    oldFuture.cut23six ccut.symm (take_value _ (row23 w a b) 7 6 (by decide) q23)
  have value25 : (rows.getD (base+25) []).getD 5 0=(row25 w a b c d).getD 5 0 :=
    take_value _ (row25 w a b c d) 6 5 (by decide) q25
  have gate25 := carry_gate (rows.getD (base+25) []) (scalarCarry (base+25)) 5
    1 e.val ((row25 w a b c d).getD 5 0)
    (by rw [ports25.1]; exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6)
    oldFuture.cut25five ecut.symm value25
  have link24 :
      highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 6=
        ((row24 w a b c).getD 6 0+d.val)/10 := by
    have link := highCarryAt_eq (rows.getD (base+24) []) (scalarCarry (base+24)) 6
      (by rw [ports24.1]; exact Nat.lt_of_lt_of_le (by decide : 6<7) hw)
    have value24 : (rows.getD (base+24) []).getD 6 0=(row24 w a b c).getD 6 0 :=
      take_value _ (row24 w a b c) 7 6 (by decide) q24
    rw [value24,←dcut] at link
    exact link
  have selected := certificate w a b c d e gate21 gate22 gate23 gate25
  refine ⟨w,a,b,c,d,e,{
    earlier := earlier
    oldFuture := oldFuture
    wval := wval
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    q21 := q21
    q22 := q22
    q23 := q23
    q24 := q24
    q25 := q25
    gate21 := gate21
    gate22 := gate22
    gate23 := gate23
    gate25 := gate25
    selected := ?_
  }⟩
  rw [value25,link24]
  exact selected

def Values (rows : List (List Nat)) (base : Nat) : Prop :=
  Selection ((rows.getD (base+21) []).getD 6 0)
    (highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 7)
    (highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 7)
    (highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6)
    ((rows.getD (base+25) []).getD 5 0)
    (highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 6) ∧
  9≤(rows.getD (base+25) []).getD 5 0 ∧
  (rows.getD (base+25) []).getD 5 0≤14

theorem profile_values (rows : List (List Nat)) (base : Nat)
    (w : Fin 19) (a b c d e : Fin 2)
    (p : ActualProfile rows base w a b c d e) : Values rows base := by
  have bounds := selection_value w.val e.val
    ((rows.getD (base+25) []).getD 5 0)
    (highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 6) a c p.selected
  refine ⟨?_,bounds⟩
  simpa only [p.wval,p.acut,p.ccut,p.ecut] using p.selected

theorem caps_phase21_seven_three_next_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (hentry : (rows.getD (base+21) []).take 6=[9,5,13,7,3,9])
    (hcut : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6=1) :
    Values rows base := by
  obtain ⟨w,a,b,c,d,e,p⟩ :=
    caps_phase21_seven_three_next_profile width rows hc base hb hw hentry hcut
  exact profile_values rows base w a b c d e p

theorem caps_low11_high13_fifteen_fourteen_next_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (hx : (rows.getD (base+17) []).getD 5 0=14) :
    ∃ w : Fin 19, ∃ a b c d e : Fin 2, ActualProfile rows base w a b c d e := by
  obtain ⟨z,y,u,v,a,b,c,d,e,prior⟩ :=
    Terminal13FifteenFourteenColumn.caps_low11_high13_fifteen_fourteen_column_profile
      width rows hc base hb k11 hentry h13one hv hx
  obtain ⟨_,_,_,_,e1,_,_,_,q21⟩ := prior.selected
  have cut21 :
      highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6=1 :=
    prior.ecut.symm.trans e1
  exact caps_phase21_seven_three_next_profile width rows hc base hb
    (Nat.le_trans (by decide : 7≤9) prior.width_nine) q21 cut21

theorem caps_low11_high13_fifteen_fourteen_next_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (hx : (rows.getD (base+17) []).getD 5 0=14) : Values rows base := by
  obtain ⟨w,a,b,c,d,e,p⟩ :=
    caps_low11_high13_fifteen_fourteen_next_profile
      width rows hc base hb k11 hentry h13one hv hx
  exact profile_values rows base w a b c d e p

#print axioms caps_phase21_seven_three_next_profile
#print axioms caps_phase21_seven_three_next_values
#print axioms caps_low11_high13_fifteen_fourteen_next_profile
#print axioms caps_low11_high13_fifteen_fourteen_next_values
end W20ScalarT240.Terminal21SevenThreeNext
