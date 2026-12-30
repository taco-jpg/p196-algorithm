import P196.W20ScalarT240.Terminal73FourteenClosedAlgebra
import P196.W20ScalarT240.Terminal76EighteenLowTailClosedActual

namespace W20ScalarT240.Terminal73FourteenClosed
open ColumnNormalization Terminal76Boundary ExceptionalPrefix
open Terminal73FourteenFourthFuture
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev take_value := p196SeventyThreeFourteenTakeValue
private abbrev take_succ_getD := p196SeventyThreeFourteenTakeSucc
private abbrev actual_edge := p196LateLowerEdge
private abbrev actual_cut := p196LateLowerCut
elab "p196SeventyThreeClosedShape" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal73FourteenFourthFutureActual
    `W20ScalarT240.Terminal73FourteenFourthFuture.take_three_shape)
private abbrev take_three_shape := p196SeventyThreeClosedShape

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (w : Fin 19) (a b c d e f g : Fin 2) : Prop where
  width4 : 4≤width
  prior73 : ∃ z : Fin 19, ∃ d72 a73 b74 c75 e76 : Fin 2,
    Terminal73PairFrom72.ActualProfile rows base z d72 a73 b74 c75 e76
  wval : w.val=(rows.getD (base+73) []).getD 3 0
  acut : a.val=highCarryAt (rows.getD (base+73) []) (scalarCarry (base+73)) 4
  bcut : b.val=highCarryAt (rows.getD (base+74) []) (scalarCarry (base+74)) 4
  ccut : c.val=highCarryAt (rows.getD (base+75) []) (scalarCarry (base+75)) 4
  dcut : d.val=highCarryAt (rows.getD (base+76) []) (scalarCarry (base+76)) 4
  ecut : e.val=highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 3
  fcut : f.val=highCarryAt (rows.getD (base+78) []) (scalarCarry (base+78)) 3
  gcut : g.val=highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 3
  q73 : (rows.getD (base+73) []).take 4=[11,12,14,w.val]
  q74 : (rows.getD (base+74) []).take 4=row74 w a
  q75 : (rows.getD (base+75) []).take 4=row75 w a b
  q76 : (rows.getD (base+76) []).take 4=row76 w a b c
  q77 : (rows.getD (base+77) []).take 3=row77 w a b c d
  q78 : (rows.getD (base+78) []).take 3=row78 w a b c d e
  q79 : (rows.getD (base+79) []).take 3=row79 w a b c d e f
  qnext : (rows.getD ((base+80)%240) []).take 3=row80 w a b c d e f g
  cut75two : highCarryAt (rows.getD (base+75) []) (scalarCarry (base+75)) 2=1
  gate75 : ((row75 w a b).getD 2 0+
    ((row75 w a b).getD 3 0+c.val)/10)/10=1
  next_pair : (row80 w a b c d e f g).take 2=[17,3] ∨
    (row80 w a b c d e f g).take 2=[17,12]
  range : 5≤w.val ∧ w.val≤14

theorem caps_phase73_fourteen_range_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+73) []).take 3=[11,12,14]) :
    ∃ w : Fin 19, ∃ a b c d e f g : Fin 2,
      ActualProfile width rows base w a b c d e f g := by
  have hw4 : 4≤width :=
    Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  have hw3 : 3≤width := Nat.le_trans (by decide : 3≤4) hw4
  have hw2 : 2≤width := Nat.le_trans (by decide : 2≤4) hw4
  have ports73 := edge_ports width (base+73) _ _
    (actual_edge width rows hc (base+73) (by omega))
  let w0 := (rows.getD (base+73) []).getD 3 0
  have raw73 : (rows.getD (base+73) []).take 4=[11,12,14,w0] := by
    calc
      _ = (rows.getD (base+73) []).take 3 ++ [w0] :=
        take_succ_getD _ 3 (by rw [ports73.1]; omega)
      _ = [11,12,14,w0] := by rw [entry]; rfl
  have wb : w0≤18 := ports73.2.2.1 w0
    (List.mem_of_mem_take (by rw [raw73]; simp))
  let w : Fin 19 := ⟨w0,Nat.lt_succ_of_le wb⟩
  have q73w : (rows.getD (base+73) []).take 4=[11,12,14,w.val] := raw73
  obtain ⟨z72,d72,a73,b74,c75,e76,prior73⟩ :=
    Terminal73PairFrom72.caps_phase73_pair_profile width rows hc base hb
  have old75 : highCarryAt (rows.getD (base+75) []) (scalarCarry (base+75)) 2=1 :=
    prior73.ccut.symm.trans prior73.selected.2.2.2.2.2.2
  obtain ⟨a,acut,out73⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 73 (by decide) (by decide) 4 (by decide) hw4 4 (by decide)
  have q74raw : (rows.getD (base+74) []).take 4=row74 w a := by
    simpa only [q73w,row74] using out73
  obtain ⟨b,bcut,out74⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 74 (by decide) (by decide) 4 (by decide) hw4 4 (by decide)
  have q75raw : (rows.getD (base+75) []).take 4=row75 w a b := by
    simpa only [q74raw,row75] using out74
  obtain ⟨c,ccut,out75⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 75 (by decide) (by decide) 4 (by decide) hw4 4 (by decide)
  have q76raw : (rows.getD (base+76) []).take 4=row76 w a b c := by
    simpa only [q75raw,row76] using out75
  obtain ⟨d,dcut,out76⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 76 (by decide) (by decide) 4 (by decide) hw4 3 (by decide)
  have q77raw : (rows.getD (base+77) []).take 3=row77 w a b c d := by
    simpa only [q76raw,row77] using out76
  obtain ⟨e,ecut,out77⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 77 (by decide) (by decide) 3 (by decide) hw3 3 (by decide)
  have q78raw : (rows.getD (base+78) []).take 3=row78 w a b c d e := by
    simpa only [q77raw,row78] using out77
  obtain ⟨f,fcut,out78⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 78 (by decide) (by decide) 3 (by decide) hw3 3 (by decide)
  have q79raw : (rows.getD (base+79) []).take 3=row79 w a b c d e f := by
    simpa only [q78raw,row79] using out78
  obtain ⟨g,gactual,edge79⟩ := LatePrefixBoundary.caps_phase79_inlet
    width rows hc base hb 3 (by decide) hw3
  have gcut : g.val=highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 3 :=
    gactual
  have q80raw : (rows.getD ((base+80)%240) []).take 3=row80 w a b c d e f g := by
    have image := (ActualPrefixForward.partial_edge_forward 79 _ _ g.val edge79).2
    change (rows.getD ((base+80)%240) []).take 3=
      step 79 ((rows.getD (base+79) []).take 3) g.val at image
    have cropped := congrArg (List.take 3) image
    simpa only [List.take_take,Nat.min_self,q79raw,row80] using cropped
  have rec75three := actual_cut width rows hc (base+75) (by omega) 3 hw4
    (row75 w a b) q75raw c ccut
  have ports75 := edge_ports width (base+75) _ _
    (actual_edge width rows hc (base+75) (by omega))
  have idx75 : 2<(rows.getD (base+75) []).length := by rw [ports75.1]; omega
  have rec75two := highCarryAt_eq (rows.getD (base+75) [])
    (scalarCarry (base+75)) 2 idx75
  change highCarryAt (rows.getD (base+75) []) (scalarCarry (base+75)) 2=
    ((rows.getD (base+75) []).getD 2 0+
      highCarryAt (rows.getD (base+75) []) (scalarCarry (base+75)) 3)/10 at rec75two
  rw [old75,take_value _ (row75 w a b) 4 2 (by decide) q75raw,rec75three] at rec75two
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
    have cropped := congrArg (List.take 2) q80raw
    have crop : (rows.getD ((base+80)%240) []).take 2=(row80 w a b c d e f g).take 2 := by
      simpa only [List.take_take,Nat.min_eq_left (by decide : 2≤3)] using cropped
    rcases nextPair with p3 | p12
    · left
      exact crop.symm.trans (by simpa only [p3] using pairActual)
    · right
      exact crop.symm.trans (by simpa only [p12] using pairActual)
  have range := fourth_range w a b c d e f g gate75 pairModel
  exact ⟨w,a,b,c,d,e,f,g,{
    width4 := hw4
    prior73 := ⟨z72,d72,a73,b74,c75,e76,prior73⟩
    wval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    fcut := fcut
    gcut := gcut
    q73 := q73w
    q74 := q74raw
    q75 := q75raw
    q76 := q76raw
    q77 := q77raw
    q78 := q78raw
    q79 := q79raw
    qnext := q80raw
    cut75two := old75
    gate75 := gate75
    next_pair := pairModel
    range := range }⟩

theorem caps_phase73_fourteen_fourth_range
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+73) []).take 3=[11,12,14]) :
    5≤(rows.getD (base+73) []).getD 3 0 ∧
      (rows.getD (base+73) []).getD 3 0≤14 := by
  obtain ⟨w,a,b,c,d,e,f,g,p⟩ :=
    caps_phase73_fourteen_range_profile width rows hc base hb entry
  simpa only [p.wval] using p.range

theorem caps_phase73_fourteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+73) []).take 3=[11,12,14]) : False := by
  have range := caps_phase73_fourteen_fourth_range width rows hc base hb entry
  exact Terminal76EighteenLowTailClosed.caps_phase73_fourteen_fourth_excluded
    width rows hc base hb entry range.1 range.2

theorem caps_phase73_third_ne_fourteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+73) []).getD 2 0≠14 := by
  intro hthird
  have hw3 : 3≤width :=
    Nat.le_trans (by decide : 3≤5) (caps_width_five width rows hc)
  have pair := Terminal73PairFrom72.caps_pair73_eq12 width rows hc base hb hw3
  have ports := edge_ports width (base+73) _ _
    (actual_edge width rows hc (base+73) (by omega))
  have entry : (rows.getD (base+73) []).take 3=[11,12,14] := by
    calc
      _ = (rows.getD (base+73) []).take 2 ++
          [(rows.getD (base+73) []).getD 2 0] :=
        take_succ_getD _ 2 (by rw [ports.1]; omega)
      _ = [11,12,14] := by rw [pair,hthird]; rfl
  exact caps_phase73_fourteen_excluded width rows hc base hb entry

#print axioms caps_phase73_fourteen_range_profile
#print axioms caps_phase73_fourteen_fourth_range
#print axioms caps_phase73_fourteen_excluded
#print axioms caps_phase73_third_ne_fourteen
end W20ScalarT240.Terminal73FourteenClosed
