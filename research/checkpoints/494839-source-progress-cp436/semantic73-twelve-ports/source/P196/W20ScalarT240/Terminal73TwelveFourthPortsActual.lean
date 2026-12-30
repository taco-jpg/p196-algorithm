import Lean
import P196.W20ScalarT240.Terminal73TwelveFourthPortsAlgebra
import P196.W20ScalarT240.Terminal73ThirdLowerActual
import P196.W20ScalarT240.Terminal73FourteenFourthFutureActual
import P196.W20ScalarT240.Terminal61SixFourFourthActual
import P196.W20ScalarT240.Terminal0ThirdCover
import P196.W20ScalarT240.MovingColumnDeadEnds
import P196.W20ScalarT240.WidthFive

namespace W20ScalarT240.Terminal73TwelveFourthPorts
open ColumnNormalization Terminal76Boundary ExceptionalPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

elab "p196TwelvePortsEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.actual_edge)
private abbrev actual_edge := p196TwelvePortsEdge
elab "p196TwelvePortsValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.take_value)
private abbrev take_value := p196TwelvePortsValue
elab "p196TwelvePortsTakeSucc" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.take_succ_getD)
private abbrev take_succ_getD := p196TwelvePortsTakeSucc
elab "p196TwelvePortsCut" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.actual_cut)
private abbrev actual_cut := p196TwelvePortsCut
elab "p196TwelvePortsShape" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal73FourteenFourthFutureActual
    `W20ScalarT240.Terminal73FourteenFourthFuture.take_three_shape)
private abbrev take_three_shape := p196TwelvePortsShape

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
  q73 : (rows.getD (base+73) []).take 4=[11,12,12,w.val]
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
  next_third : (row80 w a b c d e f g).getD 2 0∈[1,6,10,15]
  port : ForwardPort w a b c d e f g

theorem caps_phase73_twelve_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+73) []).take 3=[11,12,12]) :
    ∃ w : Fin 19, ∃ a b c d e f g : Fin 2,
      ActualProfile width rows base w a b c d e f g := by
  have hw4 : 4≤width :=
    Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  have hw3 : 3≤width := Nat.le_trans (by decide : 3≤4) hw4
  have hw2 : 2≤width := Nat.le_trans (by decide : 2≤4) hw4
  have ports73 := edge_ports width (base+73) _ _
    (actual_edge width rows hc (base+73) (by omega))
  let w0 := (rows.getD (base+73) []).getD 3 0
  have raw73 : (rows.getD (base+73) []).take 4=[11,12,12,w0] := by
    calc
      _ = (rows.getD (base+73) []).take 3 ++ [w0] :=
        take_succ_getD _ 3 (by rw [ports73.1]; omega)
      _ = [11,12,12,w0] := by rw [entry]; rfl
  have wb : w0≤18 := ports73.2.2.1 w0
    (List.mem_of_mem_take (by rw [raw73]; simp))
  let w : Fin 19 := ⟨w0,Nat.lt_succ_of_le wb⟩
  have q73w : (rows.getD (base+73) []).take 4=[11,12,12,w.val] := raw73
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
  have zb : (rows.getD ((base+80)%240) []).getD 2 0≤18 :=
    portsNext.2.2.1 _ (List.mem_of_mem_take (by rw [shape]; simp))
  have nextThird := Terminal0ThirdCover.caps_next_base_pair_third_cover
    width rows hc base hb hw3
    ((rows.getD ((base+80)%240) []).getD 1 0)
    ((rows.getD ((base+80)%240) []).getD 2 0) nextPair zb shape
  have thirdModel : (row80 w a b c d e f g).getD 2 0∈[1,6,10,15] := by
    have domain : (rows.getD ((base+80)%240) []).getD 2 0∈[1,6,10,15] := by
      simpa only [List.mem_cons,List.not_mem_nil,or_false] using nextThird
    rw [take_value _ (row80 w a b c d e f g) 3 2 (by decide) q80raw] at domain
    exact domain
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
    next_third := thirdModel
    port := certificate w a b c d e f g ⟨gate75,pairModel,thirdModel⟩ }⟩

theorem caps_phase75_twelve_low_dead
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (q75 : (Q rows base 75).take 4=[10,10,11,14])
    (q76 : (Q rows base 76).take 4=[1,2,4,9])
    (cut75 : H rows base 75 4=0)
    (cut76 : H rows base 76 4=0)
    (cut77 : H rows base 77 3=0) : False := by
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  have before : base+76-1=base+75 := by omega
  have next75 : (base+75+1)%240=base+76 := by omega
  have next76 : (base+76+1)%240=base+77 := by omega
  have edge75 := actual_edge width rows hc (base+75) (by omega)
  have edge76 := actual_edge width rows hc (base+76) (by omega)
  rw [next75] at edge75
  rw [next76] at edge76
  have ports75 := edge_ports width (base+75) _ _ edge75
  have ports76 := edge_ports width (base+76) _ _ edge76
  have lowBound75 : leftLow (base+75) (cut (base+75))≤1 := by
    simpa only [lowCarryAt_zero] using ports75.2.2.2.1 0
  have lowBound76 : leftLow (base+76) (cut (base+76))≤1 := by
    simpa only [lowCarryAt_zero] using ports76.2.2.2.1 0
  have low75 : lowCarryAt (Q rows base 75)
      (leftLow (base+75) (cut (base+75))) 4=1 := by
    change (norm ((Q rows base 75).take 4)
      (leftLow (base+75) (cut (base+75)))).2=1
    rw [q75]
    exact low75_one _ lowBound75
  have low76 : lowCarryAt (Q rows base 76)
      (leftLow (base+76) (cut (base+76))) 4=0 := by
    change (norm ((Q rows base 76).take 4)
      (leftLow (base+76) (cut (base+76)))).2=0
    rw [q76]
    exact low76_zero _ lowBound76
  have i76 : 3<(Q rows base 76).length := by
    rw [ports76.1]
    exact Nat.lt_of_lt_of_le (by decide : 3<4) hw4
  have value : (Q rows base 76).getD 3 0=9 :=
    take_value _ _ 4 3 (by decide) q76
  have previous : highDigitAt (Q rows base 76) (scalarCarry (base+76)) (4-1)=9 := by
    change highDigitAt (Q rows base 76) (scalarCarry (base+76)) 3=9
    rw [highDigitAt_eq _ _ 3 i76,value]
    change (9+H rows base 76 4)%10=9
    rw [cut76]
  have edgeA : edgeB width (base+76-1) (Q rows base 75) (Q rows base 76)=true := by
    simpa only [before] using edge75
  have clockA : clock (base+76-1)=0 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advanceA : advance (base+76-1)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have clockB : clock (base+76)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advanceB : advance (base+76)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have lowA : lowCarryAt (Q rows base 75)
      (leftLow (base+76-1) (cut (base+76-1))) 4=1 := by
    simpa only [before] using low75
  have highA : highCarryAt (Q rows base 75) (scalarCarry (base+76-1)) 4=0 := by
    simpa only [before] using cut75
  have highC : highCarryAt (Q rows base 77)
      (scalarCarry ((base+76+1)%240)) (4-1)=0 := by
    simpa only [next76] using cut77
  exact MovingColumnDeadEnds.moving_no_low_dead_end width (base+76)
    (Q rows base 75) (Q rows base 76) (Q rows base 77)
    edgeA edge76 clockA advanceA clockB advanceB 4 (by decide)
    hw4 lowA highA low76 cut76 highC previous

structure RefinedProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (w : Fin 19) (a b c d e f g : Fin 2) : Prop where
  prior : ActualProfile width rows base w a b c d e f g
  source : SourcePort w.val a.val b.val
  cut75_four : H rows base 75 4=0
  cut76_four : H rows base 76 4=1
  cut77_three : H rows base 77 3=0
  cut79_three : H rows base 79 3=1
  q75 : (Q rows base 75).take 4=[10,10,11,14]
  q76 : (Q rows base 76).take 4=[1,2,4,9]
  q77 : (Q rows base 77).take 3=[3,6,14]
  q78 : (Q rows base 78).take 3=[7,13,8]
  q79 : (Q rows base 79).take 3=[8,11,12]
  qnext : (rows.getD ((base+80)%240) []).take 3=[17,3,6]

theorem caps_phase73_twelve_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,12]) :
    ∃ w : Fin 19, ∃ a b c d e f g : Fin 2,
      RefinedProfile width rows base w a b c d e f g := by
  obtain ⟨w,a,b,c,d,e,f,g,p⟩ :=
    caps_phase73_twelve_profile width rows hc base hb entry
  rcases p.port with ⟨source,q75,q76,czero,ezero,gequal,q77,q78,q79,qnext⟩
  have done : d.val=1 := by
    by_cases h : d.val=1
    · exact h
    · have dzero : d.val=0 := by have bound := d.isLt; omega
      exact False.elim (caps_phase75_twelve_low_dead width rows hc base hb
        (p.q75.trans q75) (p.q76.trans q76)
        (p.ccut.symm.trans czero) (p.dcut.symm.trans dzero)
        (p.ecut.symm.trans ezero))
  have gone : g.val=1 := gequal.trans done
  exact ⟨w,a,b,c,d,e,f,g,{
    prior := p
    source := source
    cut75_four := p.ccut.symm.trans czero
    cut76_four := p.dcut.symm.trans done
    cut77_three := p.ecut.symm.trans ezero
    cut79_three := p.gcut.symm.trans gone
    q75 := p.q75.trans q75
    q76 := p.q76.trans q76
    q77 := by simpa only [done] using p.q77.trans q77
    q78 := by simpa only [done] using p.q78.trans q78
    q79 := by simpa only [done] using p.q79.trans q79
    qnext := by simpa only [done] using p.qnext.trans qnext }⟩

theorem caps_phase73_twelve_fourths
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,12]) :
    (Q rows base 73).getD 3 0∈[4,8,9] := by
  obtain ⟨w,a,b,c,d,e,f,g,p⟩ :=
    caps_phase73_twelve_refined_profile width rows hc base hb entry
  have source := p.source
  have values : w.val∈[4,8,9] := by
    simp only [SourcePort,List.mem_cons,List.not_mem_nil,or_false] at source ⊢
    omega
  simpa only [p.prior.wval] using values

theorem caps_phase73_twelve_next_base
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,12]) :
    (rows.getD ((base+80)%240) []).take 3=[17,3,6] := by
  obtain ⟨w,a,b,c,d,e,f,g,p⟩ :=
    caps_phase73_twelve_refined_profile width rows hc base hb entry
  exact p.qnext

#print axioms caps_phase73_twelve_profile
#print axioms caps_phase75_twelve_low_dead
#print axioms caps_phase73_twelve_refined_profile
#print axioms caps_phase73_twelve_fourths
#print axioms caps_phase73_twelve_next_base
end W20ScalarT240.Terminal73TwelveFourthPorts
