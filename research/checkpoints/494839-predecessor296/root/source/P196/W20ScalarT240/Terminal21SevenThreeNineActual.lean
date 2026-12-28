import P196.W20ScalarT240.Terminal21SevenThreeNineAlgebra
import P196.W20ScalarT240.Terminal25OtherFourthActual
import P196.W20ScalarT240.Terminal13FifteenFourteenColumnActual

namespace W20ScalarT240.Terminal21SevenThreeNine
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤28) : base+s<240 := by omega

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

private theorem mixed_bound (b c : Fin 2) : 2*b.val+c.val<4 := by
  have hb := b.isLt
  have hc := c.isLt
  omega

private theorem large_cut (t : Fin 4) (e : Fin 2) :
    (12+t.val+e.val)/10=1 := by
  have ht := t.isLt
  have he := e.isLt
  omega

private theorem selected_bits (b c : Fin 2) (t : Nat)
    (ht : t=2*b.val+c.val) (h2 : t=2) : b.val=1 ∧ c.val=0 := by
  have hb := b.isLt
  have hc := c.isLt
  omega

/-- Eight consecutive actual edges retain their separate suffix inlets.
The old depth4 phase25 profile is linked to these same depth5 rows. -/
structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (b c d : Fin 2) (t : Fin 4) (e f g h : Fin 2) : Prop where
  q21 : (rows.getD (base+21) []).take 6=[9,5,13,7,3,9]
  cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6=1
  bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 6
  ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 6
  dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 6
  tval : t.val=2*b.val+c.val
  ecut : e.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5
  fcut : f.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 5
  gcut : g.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 5
  hcut : h.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 5
  q22 : (rows.getD (base+22) []).take 6=seed22
  q23 : (rows.getD (base+23) []).take 6=seed23 b
  q24 : (rows.getD (base+24) []).take 6=seed24 b c
  q25 : (rows.getD (base+25) []).take 5=[8,12,14,13,12+t.val]
  q26 : (rows.getD (base+26) []).take 5=row26 t e
  q27 : (rows.getD (base+27) []).take 5=row27 t e f
  q28 : (rows.getD (base+28) []).take 5=row28 t e f g
  q29 : (rows.getD (base+29) []).take 4=row29 t e f g h
  old25 : Terminal25OtherFourth.ActualProfile rows base 14
  cut25four : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 4=1
  cut27four : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 4=0
  gate27 : ((row27 t e f).getD 4 0+g.val)/10=0
  selected : TailProfile t.val e.val g.val
    ((rows.getD (base+26) []).take 5) ((rows.getD (base+27) []).take 5)
    ((rows.getD (base+28) []).take 5) ((rows.getD (base+29) []).take 4)

theorem caps_phase21_seven_three_nine_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (hentry : (rows.getD (base+21) []).take 6=[9,5,13,7,3,9])
    (hcut : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6=1) :
    ∃ b c d : Fin 2, ∃ t : Fin 4, ∃ e f g h : Fin 2,
      ActualProfile rows base b c d t e f g h := by
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤6) hw
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤6) hw
  obtain ⟨a,acut,out21⟩ :=
    actual_forward width rows hc base hb 21 (by decide) 6 (by decide) hw 6 (by decide)
  have aone : a.val=1 := acut.trans hcut
  have q22 : (rows.getD (base+22) []).take 6=seed22 := by
    simpa only [hentry,aone,seed22] using out21
  obtain ⟨b,bcut,out22⟩ :=
    actual_forward width rows hc base hb 22 (by decide) 6 (by decide) hw 6 (by decide)
  have q23 : (rows.getD (base+23) []).take 6=seed23 b := by
    simpa only [q22,seed23] using out22
  obtain ⟨c,ccut,out23⟩ :=
    actual_forward width rows hc base hb 23 (by decide) 6 (by decide) hw 6 (by decide)
  have q24 : (rows.getD (base+24) []).take 6=seed24 b c := by
    simpa only [q23,seed24] using out23
  obtain ⟨d,dcut,out24⟩ :=
    actual_forward width rows hc base hb 24 (by decide) 6 (by decide) hw 5 (by decide)
  have q25seed : (rows.getD (base+25) []).take 5=seed25 b c d := by
    simpa only [q24,seed25] using out24
  let t : Fin 4 := ⟨2*b.val+c.val,mixed_bound b c⟩
  have tval : t.val=2*b.val+c.val := rfl
  have seeds := seed_certificate b c d
  have q25 : (rows.getD (base+25) []).take 5=[8,12,14,13,12+t.val] := by
    simpa only [tval,Nat.add_assoc] using q25seed.trans seeds.2.2.2

  obtain ⟨e,ecut,out25⟩ :=
    actual_forward width rows hc base hb 25 (by decide) 5 (by decide) hw5 5 (by decide)
  have q26 : (rows.getD (base+26) []).take 5=row26 t e := by
    simpa only [q25,row26] using out25
  obtain ⟨f,fcut,out26⟩ :=
    actual_forward width rows hc base hb 26 (by decide) 5 (by decide) hw5 5 (by decide)
  have q27 : (rows.getD (base+27) []).take 5=row27 t e f := by
    simpa only [q26,row27] using out26
  obtain ⟨g,gcut,out27⟩ :=
    actual_forward width rows hc base hb 27 (by decide) 5 (by decide) hw5 5 (by decide)
  have q28 : (rows.getD (base+28) []).take 5=row28 t e f g := by
    simpa only [q27,row28] using out27
  obtain ⟨h,hcut28,out28⟩ :=
    actual_forward width rows hc base hb 28 (by decide) 5 (by decide) hw5 4 (by decide)
  have q29 : (rows.getD (base+29) []).take 4=row29 t e f g h := by
    simpa only [q28,row29] using out28

  have ports25 := edge_ports width (base+25) _ _
    (actual_edge width rows hc _ (phase_lt base 25 hb (by decide)))
  have value25 : (rows.getD (base+25) []).getD 4 0=12+t.val :=
    take_value _ [8,12,14,13,12+t.val] 5 4 (by decide) q25
  have cut25four : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 4=1 := by
    have link := highCarryAt_eq (rows.getD (base+25) []) (scalarCarry (base+25)) 4
      (by rw [ports25.1]; exact Nat.lt_of_lt_of_le (by decide : 4<5) hw5)
    rw [value25,←ecut] at link
    exact link.trans (large_cut t e)
  have q25three : (rows.getD (base+25) []).take 3=[8,12,14] := by
    have cropped := congrArg (List.take 3) q25
    simpa only [List.take_take] using cropped
  have fourth25 : (rows.getD (base+25) []).getD 3 0=13 :=
    take_value _ [8,12,14,13,12+t.val] 5 3 (by decide) q25
  have old25 := Terminal25OtherFourth.caps_phase25_fourteen_profile
    width rows hc base hb hw4 q25three
  have cut27four :
      highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 4=0 :=
    fourteen_thirteen_port _ _ _ _ _ _ _ _ _ old25 fourth25 cut25four
  have ports27 := edge_ports width (base+27) _ _
    (actual_edge width rows hc _ (phase_lt base 27 hb (by decide)))
  have gate27 := carry_gate (rows.getD (base+27) []) (scalarCarry (base+27)) 4
    0 g.val ((row27 t e f).getD 4 0)
    (by rw [ports27.1]; exact Nat.lt_of_lt_of_le (by decide : 4<5) hw5)
    cut27four gcut.symm (take_value _ _ 5 4 (by decide) q27)
  have tail := tail_certificate t e f g h gate27
  refine ⟨b,c,d,t,e,f,g,h,{
    q21 := hentry
    cut21 := hcut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    tval := tval
    ecut := ecut
    fcut := fcut
    gcut := gcut
    hcut := hcut28
    q22 := q22
    q23 := q23
    q24 := q24
    q25 := q25
    q26 := q26
    q27 := q27
    q28 := q28
    q29 := q29
    old25 := old25
    cut25four := cut25four
    cut27four := cut27four
    gate27 := gate27
    selected := ?_
  }⟩
  simpa only [q26,q27,q28,q29] using tail

/-- Literal future rows and the ports selected by their actual shared column. -/
structure Future (rows : List (List Nat)) (base : Nat) : Prop where
  cut22six : highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 6=1
  cut23six : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 6=0
  cut25four : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 4=1
  cut25five : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5=1
  cut27four : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 4=0
  cut27five : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 5=0
  q22 : (rows.getD (base+22) []).take 6=[18,11,6,15,7,9]
  q23 : (rows.getD (base+23) []).take 6=[16,11,8,12,13,17]
  q24 : (rows.getD (base+24) []).take 6=[14,3,18,5,8,15]
  q25 : (rows.getD (base+25) []).take 5=[8,12,14,13,14]
  q26 : (rows.getD (base+26) []).take 5=[17,5,10,8,10]
  q27 : (rows.getD (base+27) []).take 5=[14,13,6,9,9]
  q28 : (rows.getD (base+28) []).take 5=[9,7,13,18,18]
  q29 : (rows.getD (base+29) []).take 4=[17,11,13,18]

theorem profile_future (rows : List (List Nat)) (base : Nat)
    (b c d : Fin 2) (t : Fin 4) (e f g h : Fin 2)
    (p : ActualProfile rows base b c d t e f g h) : Future rows base := by
  obtain ⟨t2,e1,g0,q26,q27,q28,q29⟩ := p.selected
  obtain ⟨b1,c0⟩ := selected_bits b c t.val p.tval t2
  have seeds := seed_certificate b c d
  refine {
    cut22six := p.bcut.symm.trans b1
    cut23six := p.ccut.symm.trans c0
    cut25four := p.cut25four
    cut25five := p.ecut.symm.trans e1
    cut27four := p.cut27four
    cut27five := p.gcut.symm.trans g0
    q22 := p.q22.trans seeds.1
    q23 := ?_
    q24 := ?_
    q25 := ?_
    q26 := q26
    q27 := q27
    q28 := q28
    q29 := q29
  }
  · simpa only [b1] using p.q23.trans seeds.2.1
  · simpa only [b1,c0] using p.q24.trans seeds.2.2.1
  · simpa only [t2] using p.q25

theorem caps_phase21_seven_three_nine_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (hentry : (rows.getD (base+21) []).take 6=[9,5,13,7,3,9])
    (hcut : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6=1) :
    Future rows base := by
  obtain ⟨b,c,d,t,e,f,g,h,p⟩ :=
    caps_phase21_seven_three_nine_profile width rows hc base hb hw hentry hcut
  exact profile_future rows base b c d t e f g h p

theorem caps_low11_high13_fifteen_fourteen_future_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (hx : (rows.getD (base+17) []).getD 5 0=14) :
    ∃ b c d : Fin 2, ∃ t : Fin 4, ∃ e f g h : Fin 2,
      ActualProfile rows base b c d t e f g h := by
  obtain ⟨z,y,u,v,a,b,c,d,e,prior⟩ :=
    Terminal13FifteenFourteenColumn.caps_low11_high13_fifteen_fourteen_column_profile
      width rows hc base hb k11 hentry h13one hv hx
  obtain ⟨_,_,_,_,e1,_,_,_,q21⟩ := prior.selected
  have cut21 :
      highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6=1 :=
    prior.ecut.symm.trans e1
  exact caps_phase21_seven_three_nine_profile width rows hc base hb
    (Nat.le_trans (by decide : 6≤9) prior.width_nine) q21 cut21

theorem caps_low11_high13_fifteen_fourteen_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (hx : (rows.getD (base+17) []).getD 5 0=14) : Future rows base := by
  obtain ⟨b,c,d,t,e,f,g,h,p⟩ :=
    caps_low11_high13_fifteen_fourteen_future_profile
      width rows hc base hb k11 hentry h13one hv hx
  exact profile_future rows base b c d t e f g h p

#print axioms caps_phase21_seven_three_nine_profile
#print axioms caps_phase21_seven_three_nine_future
#print axioms caps_low11_high13_fifteen_fourteen_future_profile
#print axioms caps_low11_high13_fifteen_fourteen_future
end W20ScalarT240.Terminal21SevenThreeNine
