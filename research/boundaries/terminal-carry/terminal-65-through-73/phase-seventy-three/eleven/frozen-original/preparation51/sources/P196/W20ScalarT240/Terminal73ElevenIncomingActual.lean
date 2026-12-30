import Lean
import P196.W20ScalarT240.Terminal73ElevenIncomingAlgebra
import P196.W20ScalarT240.Terminal73FourteenFourthFutureActual
import P196.W20ScalarT240.Terminal69ThirdActual

namespace W20ScalarT240.Terminal73ElevenIncoming
open ExceptionalPrefix ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
private abbrev take_value := p196SeventyThreeFourteenTakeValue
private abbrev take_succ_getD := p196LateLowerTakeSucc
private abbrev actual_edge := p196LateLowerEdge
private abbrev actual_cut := p196LateLowerCut
elab "p196ElevenIncomingShape" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal73FourteenFourthFutureActual
    `W20ScalarT240.Terminal73FourteenFourthFuture.take_three_shape)
private abbrev take_three_shape := p196ElevenIncomingShape

private theorem coefficient_transport (q model : List Nat) (r i : Nat)
    (hi : i<r) (image : q.take r=model.take r) :
    q.getD i 0=model.getD i 0 := by
  have actual := take_value q (model.take r) r i hi image
  have modeled := take_value model (model.take r) r i hi rfl
  exact actual.trans modeled.symm

/-- Both cut depths refer to the same actual72 row. The complete accepted69
history is retained, including the old71cut3 c and old72cut3 d. -/
structure IncomingProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (u : Fin 2) (z : Fin 19) (a b c d : Fin 2)
    (w x : Fin 19) (A B : Fin 2) : Prop where
  prior : Terminal69Third.ActualProfile rows base u z a b c d
  width_five : 5≤width
  entry73 : (Q rows base 73).take 3=[11,12,11]
  wval : w.val=(Q rows base 72).getD 3 0
  xval : x.val=(Q rows base 72).getD 4 0
  Acut : A.val=highCarryAt (Q rows base 72) (scalarCarry (base+72)) 4
  Bcut : B.val=highCarryAt (Q rows base 72) (scalarCarry (base+72)) 5
  q72four : (Q rows base 72).take 4=[7,13,8+9*c.val,w.val]
  q72five : (Q rows base 72).take 5=[7,13,8+9*c.val,w.val,x.val]
  image4 : (Q rows base 73).take 3=
    (step 72 [7,13,8+9*c.val,w.val] A.val).take 3
  image5 : (Q rows base 73).take 4=
    (step 72 [7,13,8+9*c.val,w.val,x.val] B.val).take 4
  link72three : d.val=(w.val+A.val)/10
  link72four : A.val=(x.val+B.val)/10
  fourth72 : w.val=3 ∨ w.val=12
  bounds73 : 2≤(Q rows base 73).getD 3 0 ∧ (Q rows base 73).getD 3 0≤13

theorem caps_phase73_eleven_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,11]) :
    ∃ u : Fin 2, ∃ z : Fin 19, ∃ a b c d : Fin 2,
      ∃ w x : Fin 19, ∃ A B : Fin 2,
        IncomingProfile width rows base u z a b c d w x A B := by
  have hw5 := caps_width_five width rows hc
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) hw5
  obtain ⟨u,z,a,b,c,d,prior⟩ :=
    Terminal69Third.caps_phase69_third_profile width rows hc base hb
  have ports72 := edge_ports width (base+72) _ _
    (actual_edge width rows hc (base+72) (by omega))
  let w0 := (Q rows base 72).getD 3 0
  have raw4 : (Q rows base 72).take 4=[7,13,8+9*c.val,w0] := by
    calc
      _ = (Q rows base 72).take 3++[w0] :=
        take_succ_getD _ 3 (by rw [ports72.1]; omega)
      _ = [7,13,8+9*c.val,w0] := by rw [prior.literal72]; rfl
  have wb : w0≤18 := ports72.2.2.1 w0
    (List.mem_of_mem_take (by rw [raw4]; simp))
  let w : Fin 19 := ⟨w0,Nat.lt_succ_of_le wb⟩
  let x0 := (Q rows base 72).getD 4 0
  have raw5 : (Q rows base 72).take 5=[7,13,8+9*c.val,w.val,x0] := by
    calc
      _ = (Q rows base 72).take 4++[x0] :=
        take_succ_getD _ 4 (by rw [ports72.1]; omega)
      _ = [7,13,8+9*c.val,w.val,x0] := by rw [raw4]; rfl
  have xb : x0≤18 := ports72.2.2.1 x0
    (List.mem_of_mem_take (by rw [raw5]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have q72four : (Q rows base 72).take 4=[7,13,8+9*c.val,w.val] := raw4
  have q72five : (Q rows base 72).take 5=[7,13,8+9*c.val,w.val,x.val] := raw5
  obtain ⟨A,Acut,out4⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 72 (by decide) (by decide) 4 (by decide) hw4 3 (by decide)
  obtain ⟨B,Bcut,out5⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 72 (by decide) (by decide) 5 (by decide) hw5 4 (by decide)
  have image4 : (Q rows base 73).take 3=
      (step 72 [7,13,8+9*c.val,w.val] A.val).take 3 := by
    simpa only [q72four] using out4
  have image5 : (Q rows base 73).take 4=
      (step 72 [7,13,8+9*c.val,w.val,x.val] B.val).take 4 := by
    simpa only [q72five] using out5
  have third73 : (Q rows base 73).getD 2 0=11 :=
    take_value _ _ 3 2 (by decide) entry
  have scalar3 := coefficient_transport _ _ 3 2 (by decide) image4
  rw [third73,Terminal73ThirteenIncomingClosed.coordinate72_three] at scalar3
  have fourth72 := fourth72_inverse c.val w.val A.val
    (Nat.le_of_lt_succ c.isLt) (Nat.le_of_lt_succ w.isLt)
    (Nat.le_of_lt_succ A.isLt) scalar3
  have scalar4 := coefficient_transport _ _ 4 3 (by decide) image5
  rw [Terminal73ThirteenIncomingClosed.coordinate72_four] at scalar4
  have bounds73 : 2≤(Q rows base 73).getD 3 0 ∧
      (Q rows base 73).getD 3 0≤13 := by
    rw [scalar4]
    exact fourth73_bounds c.val w.val x.val B.val
      (Nat.le_of_lt_succ c.isLt) (Nat.le_of_lt_succ x.isLt)
      (Nat.le_of_lt_succ B.isLt) fourth72
  have rec3 := actual_cut width rows hc (base+72) (by omega) 3 hw4 _ q72four A Acut
  change highCarryAt (Q rows base 72) (scalarCarry (base+72)) 3=
    (w.val+A.val)/10 at rec3
  rw [←prior.dcut] at rec3
  have rec4 := actual_cut width rows hc (base+72) (by omega) 4 hw5 _ q72five B Bcut
  change highCarryAt (Q rows base 72) (scalarCarry (base+72)) 4=
    (x.val+B.val)/10 at rec4
  rw [←Acut] at rec4
  exact ⟨u,z,a,b,c,d,w,x,A,B,{
    prior:=prior,width_five:=hw5,entry73:=entry,wval:=rfl,xval:=rfl,
    Acut:=Acut,Bcut:=Bcut,q72four:=q72four,q72five:=q72five,
    image4:=image4,image5:=image5,link72three:=rec3,link72four:=rec4,
    fourth72:=fourth72,bounds73:=bounds73 }⟩

/-- Original incoming history and every new finite-prefix inlet belong to
the same rows. Selected describes necessary prefixes, not existence. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (w : Fin 19) (a b c d e f g : Fin 2) : Prop where
  incoming : ∃ u : Fin 2, ∃ z : Fin 19, ∃ a0 b0 c0 d0 : Fin 2,
    ∃ w72 x72 : Fin 19, ∃ A B : Fin 2,
      IncomingProfile width rows base u z a0 b0 c0 d0 w72 x72 A B
  prior73 : ∃ z : Fin 19, ∃ d72 a73 b74 c75 e76 : Fin 2,
    Terminal73PairFrom72.ActualProfile rows base z d72 a73 b74 c75 e76
  width_five : 5≤width
  wval : w.val=(Q rows base 73).getD 3 0
  bounds : 2≤w.val ∧ w.val≤13
  acut : a.val=highCarryAt (Q rows base 73) (scalarCarry (base+73)) 4
  bcut : b.val=highCarryAt (Q rows base 74) (scalarCarry (base+74)) 4
  ccut : c.val=highCarryAt (Q rows base 75) (scalarCarry (base+75)) 4
  dcut : d.val=highCarryAt (Q rows base 76) (scalarCarry (base+76)) 4
  ecut : e.val=highCarryAt (Q rows base 77) (scalarCarry (base+77)) 3
  fcut : f.val=highCarryAt (Q rows base 78) (scalarCarry (base+78)) 3
  gcut : g.val=highCarryAt (Q rows base 79) (scalarCarry (base+79)) 3
  q73 : (Q rows base 73).take 4=[11,12,11,w.val]
  q74 : (Q rows base 74).take 4=row74 w a
  q75 : (Q rows base 75).take 4=row75 w a b
  q76 : (Q rows base 76).take 4=row76 w a b c
  q77 : (Q rows base 77).take 3=row77 w a b c d
  q78 : (Q rows base 78).take 3=row78 w a b c d e
  q79 : (Q rows base 79).take 3=row79 w a b c d e f
  qnext : (rows.getD ((base+80)%240) []).take 3=row80 w a b c d e f g
  cut75two : highCarryAt (Q rows base 75) (scalarCarry (base+75)) 2=1
  gate : Gate w a b c d e f g
  selected : Selected w a b c d e f g

theorem caps_phase73_eleven_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,11]) :
    ∃ w : Fin 19, ∃ a b c d e f g : Fin 2,
      ActualProfile width rows base w a b c d e f g := by
  obtain ⟨u,z,a0,b0,c0,d0,w72,x72,A,B,incoming⟩ :=
    caps_phase73_eleven_incoming_profile width rows hc base hb entry
  have hw5 := incoming.width_five
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) hw5
  have hw3 : 3≤width := Nat.le_trans (by decide : 3≤4) hw4
  have hw2 : 2≤width := Nat.le_trans (by decide : 2≤3) hw3
  let w0 := (Q rows base 73).getD 3 0
  have wb : 2≤w0 ∧ w0≤13 := incoming.bounds73
  let w : Fin 19 := ⟨w0,by omega⟩
  have bounds : 2≤w.val ∧ w.val≤13 := wb
  have ports73 := edge_ports width (base+73) _ _
    (actual_edge width rows hc (base+73) (by omega))
  have entry4 : (Q rows base 73).take 4=[11,12,11,w.val] := by
    calc
      _ = (Q rows base 73).take 3++[w0] :=
        take_succ_getD _ 3 (by rw [ports73.1]; omega)
      _ = [11,12,11,w.val] := by rw [entry]; rfl
  obtain ⟨z72,d72,a73,b74,c75,e76,prior73⟩ :=
    Terminal73PairFrom72.caps_phase73_pair_profile width rows hc base hb
  obtain ⟨a,acut,out73⟩:=Terminal73ThirdLower.late_forward
    width rows hc base hb 73 (by decide) (by decide) 4 (by decide) hw4 4 (by decide)
  have q74 : (Q rows base 74).take 4=row74 w a := by
    simpa only [entry4,row74] using out73
  obtain ⟨b,bcut,out74⟩:=Terminal73ThirdLower.late_forward
    width rows hc base hb 74 (by decide) (by decide) 4 (by decide) hw4 4 (by decide)
  have q75 : (Q rows base 75).take 4=row75 w a b := by
    simpa only [q74,row75] using out74
  obtain ⟨c,ccut,out75⟩:=Terminal73ThirdLower.late_forward
    width rows hc base hb 75 (by decide) (by decide) 4 (by decide) hw4 4 (by decide)
  have q76 : (Q rows base 76).take 4=row76 w a b c := by
    simpa only [q75,row76] using out75
  obtain ⟨d,dcut,out76⟩:=Terminal73ThirdLower.late_forward
    width rows hc base hb 76 (by decide) (by decide) 4 (by decide) hw4 3 (by decide)
  have q77 : (Q rows base 77).take 3=row77 w a b c d := by
    simpa only [q76,row77] using out76
  obtain ⟨e,ecut,out77⟩:=Terminal73ThirdLower.late_forward
    width rows hc base hb 77 (by decide) (by decide) 3 (by decide) hw3 3 (by decide)
  have q78 : (Q rows base 78).take 3=row78 w a b c d e := by
    simpa only [q77,row78] using out77
  have guard:=LatePrefixTransport.caps_late_head_guard width rows hc base hb
    78 (by decide) (by decide) 3 (by decide)
  have member : headDigit ((Q rows base 78).take 3)∈headDomain 78 :=
    of_decide_eq_true guard
  have domain78 : headDomain 78=[7] := rfl
  have actualHead : headDigit ((Q rows base 78).take 3)=7 := by
    simpa only [domain78,List.mem_singleton] using member
  have head78 : (row78 w a b c d e).getD 0 0=7 := by
    rw [q78] at actualHead
    exact actualHead
  have old75 : highCarryAt (Q rows base 75) (scalarCarry (base+75)) 2=1 :=
    prior73.ccut.symm.trans prior73.selected.2.2.2.2.2.2
  obtain ⟨f,fcut,out78⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 78 (by decide) (by decide) 3 (by decide) hw3 3 (by decide)
  have q79 : (Q rows base 79).take 3=row79 w a b c d e f := by
    simpa only [q78,row79] using out78
  obtain ⟨g,gactual,edge79⟩ := LatePrefixBoundary.caps_phase79_inlet
    width rows hc base hb 3 (by decide) hw3
  have qnext : (rows.getD ((base+80)%240) []).take 3=row80 w a b c d e f g := by
    have image := (ActualPrefixForward.partial_edge_forward 79 _ _ g.val edge79).2
    change (rows.getD ((base+80)%240) []).take 3=
      step 79 ((Q rows base 79).take 3) g.val at image
    have cropped := congrArg (List.take 3) image
    simpa only [List.take_take,Nat.min_self,q79,row80] using cropped
  have rec75three := actual_cut width rows hc (base+75) (by omega) 3 hw4
    (row75 w a b) q75 c ccut
  have ports75 := edge_ports width (base+75) _ _
    (actual_edge width rows hc (base+75) (by omega))
  have idx75 : 2<(Q rows base 75).length := by rw [ports75.1]; omega
  have rec75two := highCarryAt_eq (Q rows base 75)
    (scalarCarry (base+75)) 2 idx75
  change highCarryAt (Q rows base 75) (scalarCarry (base+75)) 2=
    ((Q rows base 75).getD 2 0+
      highCarryAt (Q rows base 75) (scalarCarry (base+75)) 3)/10 at rec75two
  rw [old75,take_value _ (row75 w a b) 4 2 (by decide) q75,rec75three]
    at rec75two
  have gate75 : ((row75 w a b).getD 2 0+
      ((row75 w a b).getD 3 0+c.val)/10)/10=1 := rec75two.symm
  have portsNext := edge_ports width ((base+80)%240) _ _
    (actual_edge width rows hc ((base+80)%240) (Nat.mod_lt _ (by decide)))
  have shape := take_three_shape (rows.getD ((base+80)%240) [])
    (by rw [portsNext.1]; omega)
  have head := LatePrefixBoundary.caps_next_base_head width rows hc base hb 3 (by decide)
  rw [shape] at head
  change (rows.getD ((base+80)%240) []).getD 0 0=17 at head
  rw [head] at shape
  have xb : (rows.getD ((base+80)%240) []).getD 1 0≤18 :=
    portsNext.2.2.1 _ (List.mem_of_mem_take (by rw [shape]; simp))
  have pairActual : (rows.getD ((base+80)%240) []).take 2=
      [17,(rows.getD ((base+80)%240) []).getD 1 0] := by
    have cropped := congrArg (List.take 2) shape
    simpa only [List.take_take,Nat.min_eq_left (by decide : 2≤3)] using cropped
  have nextPair := Terminal76Boundary.caps_next_base_second width rows hc base hb hw2
    ((rows.getD ((base+80)%240) []).getD 1 0) xb pairActual
  have pairModel : (row80 w a b c d e f g).take 2=[17,3] ∨
      (row80 w a b c d e f g).take 2=[17,12] := by
    have cropped := congrArg (List.take 2) qnext
    have crop : (rows.getD ((base+80)%240) []).take 2=
        (row80 w a b c d e f g).take 2 := by
      simpa only [List.take_take,Nat.min_eq_left (by decide : 2≤3)] using cropped
    rcases nextPair with p3 | p12
    · left
      exact crop.symm.trans (by simpa only [p3] using pairActual)
    · right
      exact crop.symm.trans (by simpa only [p12] using pairActual)
  have zb : (rows.getD ((base+80)%240) []).getD 2 0≤18 :=
    portsNext.2.2.1 _ (List.mem_of_mem_take (by rw [shape]; simp))
  have nextThird := Terminal0ThirdCover.caps_next_base_pair_third_cover
    width rows hc base hb hw3
    ((rows.getD ((base+80)%240) []).getD 1 0)
    ((rows.getD ((base+80)%240) []).getD 2 0) nextPair zb shape
  have thirdModel : (row80 w a b c d e f g).getD 2 0∈[1,6,10,15] := by
    have domain : (rows.getD ((base+80)%240) []).getD 2 0∈[1,6,10,15] := by
      simpa only [List.mem_cons,List.not_mem_nil,or_false] using nextThird
    rw [take_value _ (row80 w a b c d e f g) 3 2 (by decide) qnext] at domain
    exact domain
  have gate : Gate w a b c d e f g := ⟨gate75,head78,pairModel,thirdModel⟩
  have selected := gate_selected w a b c d e f g bounds.1 bounds.2 gate
  exact ⟨w,a,b,c,d,e,f,g,{
    incoming := ⟨u,z,a0,b0,c0,d0,w72,x72,A,B,incoming⟩
    prior73 := ⟨z72,d72,a73,b74,c75,e76,prior73⟩
    width_five := hw5
    wval := rfl
    bounds := bounds
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    fcut := fcut
    gcut := gactual
    q73 := entry4
    q74 := q74
    q75 := q75
    q76 := q76
    q77 := q77
    q78 := q78
    q79 := q79
    qnext := qnext
    cut75two := old75
    gate := gate
    selected := selected }⟩

theorem caps_phase73_eleven_fourth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,11]) :
    (Q rows base 73).getD 3 0∈[3,4,8,9] := by
  obtain ⟨w,a,b,c,d,e,f,g,p⟩ :=
    caps_phase73_eleven_profile width rows hc base hb entry
  rw [←p.wval]
  exact p.selected.1

theorem caps_phase73_eleven_next_pair_third
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,11]) :
    (rows.getD ((base+80)%240) []).take 2=[17,3] ∧
      (rows.getD ((base+80)%240) []).getD 2 0∈[1,6,10] := by
  obtain ⟨w,a,b,c,d,e,f,g,p⟩ :=
    caps_phase73_eleven_profile width rows hc base hb entry
  have selected := p.selected
  rcases selected with ⟨_,_,_,_,_,_,_,pair,third⟩
  have crop := congrArg (List.take 2) p.qnext
  have actualPair : (rows.getD ((base+80)%240) []).take 2=[17,3] := by
    simpa only [List.take_take,Nat.min_eq_left (by decide : 2≤3),pair] using crop
  have actualThird := take_value _ _ 3 2 (by decide) p.qnext
  rw [actualThird]
  exact ⟨actualPair,third⟩

#print axioms caps_phase73_eleven_incoming_profile
#print axioms caps_phase73_eleven_profile
#print axioms caps_phase73_eleven_fourth_values
#print axioms caps_phase73_eleven_next_pair_third
end W20ScalarT240.Terminal73ElevenIncoming
