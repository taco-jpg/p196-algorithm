import P196.W20ScalarT240.Terminal73ElevenFifthAlgebra
import P196.W20ScalarT240.Terminal73ElevenShiftedRefinedActual
import P196.W20ScalarT240.Terminal0SixFourthReturn

namespace W20ScalarT240.Terminal73ElevenFifth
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

/-- The complete incoming and shifted parent history is retained. The seven
new inlets have depths five at73..76 and four at77..79; none is identified
with an old shallower inlet. All coordinate restrictions are necessary
conditions under the original caller, not realizability assertions. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (w z : Fin 19) (a b c d e f g : Fin 2) : Prop where
  prior : ∃ a0 b0 c0 d0 e0 f0 g0 : Fin 2,
    Terminal73ElevenShiftedRefined.ActualProfile width rows base w a0 b0 c0 d0 e0 f0 g0
  width_five : 5≤width
  wval : w.val=(Q rows base 73).getD 3 0
  zval : z.val=(Q rows base 73).getD 4 0
  acut : a.val=highCarryAt (Q rows base 73) (scalarCarry (base+73)) 5
  bcut : b.val=highCarryAt (Q rows base 74) (scalarCarry (base+74)) 5
  ccut : c.val=highCarryAt (Q rows base 75) (scalarCarry (base+75)) 5
  dcut : d.val=highCarryAt (Q rows base 76) (scalarCarry (base+76)) 5
  ecut : e.val=highCarryAt (Q rows base 77) (scalarCarry (base+77)) 4
  fcut : f.val=highCarryAt (Q rows base 78) (scalarCarry (base+78)) 4
  gcut : g.val=highCarryAt (Q rows base 79) (scalarCarry (base+79)) 4
  q73 : (Q rows base 73).take 5=[11,12,11,w.val,z.val]
  q74 : (Q rows base 74).take 5=row74 w z a
  q75 : (Q rows base 75).take 5=row75 w z a b
  q76 : (Q rows base 76).take 5=row76 w z a b c
  q77 : (Q rows base 77).take 4=row77 w z a b c d
  q78 : (Q rows base 78).take 4=row78 w z a b c d e
  q79 : (Q rows base 79).take 4=row79 w z a b c d e f
  qnext : (rows.getD ((base+80)%240) []).take 4=row80 w z a b c d e f g
  link73four : highCarryAt (Q rows base 73) (scalarCarry (base+73)) 4=
    (z.val+a.val)/10
  cut73four : highCarryAt (Q rows base 73) (scalarCarry (base+73)) 4=
    (if w.val=3 then 1 else 0)
  link74four : highCarryAt (Q rows base 74) (scalarCarry (base+74)) 4=
    ((row74 w z a).getD 4 0+b.val)/10
  cut74four : w.val=4 ∨ w.val=9 →
    highCarryAt (Q rows base 74) (scalarCarry (base+74)) 4=1
  link75four : highCarryAt (Q rows base 75) (scalarCarry (base+75)) 4=
    ((row75 w z a b).getD 4 0+c.val)/10
  link75three : highCarryAt (Q rows base 75) (scalarCarry (base+75)) 3=
    ((row75 w z a b).getD 3 0+((row75 w z a b).getD 4 0+c.val)/10)/10
  link75two : highCarryAt (Q rows base 75) (scalarCarry (base+75)) 2=
    ((row75 w z a b).getD 2 0+
      ((row75 w z a b).getD 3 0+((row75 w z a b).getD 4 0+c.val)/10)/10)/10
  cut75two : highCarryAt (Q rows base 75) (scalarCarry (base+75)) 2=1
  pair78 : (Q rows base 78).take 2=[7,4]
  next_pair : (rows.getD ((base+80)%240) []).take 2=[17,3]
  next_third : (rows.getD ((base+80)%240) []).getD 2 0∈[1,6]
  next_one_fourth : (rows.getD ((base+80)%240) []).getD 2 0=1 →
    (rows.getD ((base+80)%240) []).getD 3 0≠9
  next_six_fourth : (rows.getD ((base+80)%240) []).getD 2 0=6 →
    (rows.getD ((base+80)%240) []).getD 3 0∈[0,1,2,10,11]
  gate : Gate w z a b c d e f g
  selected : Selected w z a b c d e f g

theorem caps_phase73_eleven_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,11]) :
    ∃ w z : Fin 19, ∃ a b c d e f g : Fin 2,
      ActualProfile width rows base w z a b c d e f g := by
  obtain ⟨w,a0,b0,c0,d0,e0,f0,g0,prior⟩ :=
    Terminal73ElevenShiftedRefined.caps_phase73_eleven_shifted_profile
      width rows hc base hb entry
  let old := prior.prior
  have hw5 := old.width_five
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) hw5
  have oldSelected := old.selected
  rcases oldSelected with ⟨wvalues,old73one,old73zero,old74one,_,_,old78pair,oldNextPair,_⟩
  have ports73 := edge_ports width (base+73) _ _
    (actual_edge width rows hc (base+73) (by omega))
  let z0 := (Q rows base 73).getD 4 0
  have raw73 : (Q rows base 73).take 5=[11,12,11,w.val,z0] := by
    calc
      _ = (Q rows base 73).take 4++[z0] :=
        take_succ_getD _ 4 (by rw [ports73.1]; omega)
      _ = [11,12,11,w.val,z0] := by
        simp only [old.q73,List.cons_append,List.nil_append]
  have zbound : z0≤18 := ports73.2.2.1 z0
    (List.mem_of_mem_take (by rw [raw73]; simp))
  let z : Fin 19 := ⟨z0,Nat.lt_succ_of_le zbound⟩
  have q73 : (Q rows base 73).take 5=[11,12,11,w.val,z.val] := raw73
  obtain ⟨a,acut,out73⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 73 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  have q74 : (Q rows base 74).take 5=row74 w z a := by
    simpa only [q73,row74] using out73
  obtain ⟨b,bcut,out74⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 74 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  have q75 : (Q rows base 75).take 5=row75 w z a b := by
    simpa only [q74,row75] using out74
  obtain ⟨c,ccut,out75⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 75 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  have q76 : (Q rows base 76).take 5=row76 w z a b c := by
    simpa only [q75,row76] using out75
  obtain ⟨d,dcut,out76⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 76 (by decide) (by decide) 5 (by decide) hw5 4 (by decide)
  have q77 : (Q rows base 77).take 4=row77 w z a b c d := by
    simpa only [q76,row77] using out76
  obtain ⟨e,ecut,out77⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 77 (by decide) (by decide) 4 (by decide) hw4 4 (by decide)
  have q78 : (Q rows base 78).take 4=row78 w z a b c d e := by
    simpa only [q77,row78] using out77
  obtain ⟨f,fcut,out78⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 78 (by decide) (by decide) 4 (by decide) hw4 4 (by decide)
  have q79 : (Q rows base 79).take 4=row79 w z a b c d e f := by
    simpa only [q78,row79] using out78
  obtain ⟨g,gactual,edge79⟩ := LatePrefixBoundary.caps_phase79_inlet
    width rows hc base hb 4 (by decide) hw4
  have qnext : (rows.getD ((base+80)%240) []).take 4=row80 w z a b c d e f g := by
    have image := (ActualPrefixForward.partial_edge_forward 79 _ _ g.val edge79).2
    change (rows.getD ((base+80)%240) []).take 4=
      step 79 ((Q rows base 79).take 4) g.val at image
    have cropped := congrArg (List.take 4) image
    simpa only [List.take_take,Nat.min_self,q79,row80] using cropped
  have link73four := actual_cut width rows hc (base+73) (by omega) 4 hw5
    [11,12,11,w.val,z.val] q73 a acut
  change highCarryAt (Q rows base 73) (scalarCarry (base+73)) 4=
    (z.val+a.val)/10 at link73four
  have cut73four : highCarryAt (Q rows base 73) (scalarCarry (base+73)) 4=
      (if w.val=3 then 1 else 0) := by
    by_cases h3 : w.val=3
    · simpa only [if_pos h3] using old.acut.symm.trans (old73one h3)
    · simpa only [if_neg h3] using old.acut.symm.trans (old73zero h3)
  have gate73 : (z.val+a.val)/10=(if w.val=3 then 1 else 0) :=
    link73four.symm.trans cut73four
  have link74four := actual_cut width rows hc (base+74) (by omega) 4 hw5
    (row74 w z a) q74 b bcut
  have cut74four : w.val=4 ∨ w.val=9 →
      highCarryAt (Q rows base 74) (scalarCarry (base+74)) 4=1 := by
    intro h49
    exact old.bcut.symm.trans (old74one h49)
  have gate74 : w.val=4 ∨ w.val=9 →
      ((row74 w z a).getD 4 0+b.val)/10=1 := by
    intro h49
    exact link74four.symm.trans (cut74four h49)
  have link75four := actual_cut width rows hc (base+75) (by omega) 4 hw5
    (row75 w z a b) q75 c ccut
  have ports75 := edge_ports width (base+75) _ _
    (actual_edge width rows hc (base+75) (by omega))
  have link75three := highCarryAt_eq (Q rows base 75)
    (scalarCarry (base+75)) 3 (by rw [ports75.1]; omega)
  change highCarryAt (Q rows base 75) (scalarCarry (base+75)) 3=
    ((Q rows base 75).getD 3 0+
      highCarryAt (Q rows base 75) (scalarCarry (base+75)) 4)/10 at link75three
  rw [take_value _ (row75 w z a b) 5 3 (by decide) q75,link75four] at link75three
  have link75two := highCarryAt_eq (Q rows base 75)
    (scalarCarry (base+75)) 2 (by rw [ports75.1]; omega)
  change highCarryAt (Q rows base 75) (scalarCarry (base+75)) 2=
    ((Q rows base 75).getD 2 0+
      highCarryAt (Q rows base 75) (scalarCarry (base+75)) 3)/10 at link75two
  rw [take_value _ (row75 w z a b) 5 2 (by decide) q75,link75three] at link75two
  have gate75 : ((row75 w z a b).getD 2 0+
      ((row75 w z a b).getD 3 0+((row75 w z a b).getD 4 0+c.val)/10)/10)/10=1 :=
    link75two.symm.trans old.cut75two
  have pair78 : (Q rows base 78).take 2=[7,4] := by
    have cropped := congrArg (List.take 2) old.q78
    simpa only [List.take_take,Nat.min_eq_left (by decide : 2≤3),old78pair] using cropped
  have crop78 : (Q rows base 78).take 2=(row78 w z a b c d e).take 2 := by
    have cropped := congrArg (List.take 2) q78
    simpa only [List.take_take,Nat.min_eq_left (by decide : 2≤4)] using cropped
  have gate78 : (row78 w z a b c d e).take 2=[7,4] := crop78.symm.trans pair78
  have nextPair : (rows.getD ((base+80)%240) []).take 2=[17,3] := by
    have cropped := congrArg (List.take 2) old.qnext
    simpa only [List.take_take,Nat.min_eq_left (by decide : 2≤3),oldNextPair] using cropped
  have nextThird : (rows.getD ((base+80)%240) []).getD 2 0∈[1,6] := by
    rw [take_value _ _ 3 2 (by decide) old.qnext]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rcases prior.refined with ⟨_,_,one⟩ | ⟨_,_,_,_,six⟩
    · exact Or.inl one
    · exact Or.inr six
  have cropNext : (rows.getD ((base+80)%240) []).take 2=
      (row80 w z a b c d e f g).take 2 := by
    have cropped := congrArg (List.take 2) qnext
    simpa only [List.take_take,Nat.min_eq_left (by decide : 2≤4)] using cropped
  have gateNextPair : (row80 w z a b c d e f g).take 2=[17,3] :=
    cropNext.symm.trans nextPair
  have nextThirdValue := take_value _ _ 4 2 (by decide) qnext
  have nextFourthValue := take_value _ _ 4 3 (by decide) qnext
  have gateNextThird : (row80 w z a b c d e f g).getD 2 0∈[1,6] := by
    simpa only [nextThirdValue] using nextThird
  have portsNext := edge_ports width ((base+80)%240) _ _
    (actual_edge width rows hc ((base+80)%240) (Nat.mod_lt _ (by decide)))
  have next3 : (rows.getD ((base+80)%240) []).take 3=
      [17,3,(rows.getD ((base+80)%240) []).getD 2 0] := by
    calc
      _ = (rows.getD ((base+80)%240) []).take 2++
          [(rows.getD ((base+80)%240) []).getD 2 0] :=
        take_succ_getD _ 2 (by rw [portsNext.1]; omega)
      _ = [17,3,(rows.getD ((base+80)%240) []).getD 2 0] := by
        simp only [nextPair,List.cons_append,List.nil_append]
  have next4 : (rows.getD ((base+80)%240) []).take 4=
      [17,3,(rows.getD ((base+80)%240) []).getD 2 0,
        (rows.getD ((base+80)%240) []).getD 3 0] := by
    calc
      _ = (rows.getD ((base+80)%240) []).take 3++
          [(rows.getD ((base+80)%240) []).getD 3 0] :=
        take_succ_getD _ 3 (by rw [portsNext.1]; omega)
      _ = [17,3,(rows.getD ((base+80)%240) []).getD 2 0,
          (rows.getD ((base+80)%240) []).getD 3 0] := by
        simp only [next3,List.cons_append,List.nil_append]
  have nextFourthBound : (rows.getD ((base+80)%240) []).getD 3 0≤18 :=
    portsNext.2.2.1 _ (List.mem_of_mem_take (by rw [next4]; simp))
  have nextOneFourth : (rows.getD ((base+80)%240) []).getD 2 0=1 →
      (rows.getD ((base+80)%240) []).getD 3 0≠9 := by
    intro h1 h9
    have literal : (rows.getD ((base+80)%240) []).take 4=[17,3,1,9] := by
      simpa only [h1,h9] using next4
    exact Terminal0FourthReturn.caps_next_base_17319_excluded
      width rows hc base hb hw4 literal
  have nextSixFourth : (rows.getD ((base+80)%240) []).getD 2 0=6 →
      (rows.getD ((base+80)%240) []).getD 3 0∈[0,1,2,10,11] := by
    intro h6
    have literal : (rows.getD ((base+80)%240) []).take 4=
        [17,3,6,(rows.getD ((base+80)%240) []).getD 3 0] := by
      simpa only [h6] using next4
    have cover := Terminal0SixFourthReturn.caps_next_base_1736_fourth_cover_refined
      width rows hc base hb hw4 ((rows.getD ((base+80)%240) []).getD 3 0)
      nextFourthBound literal
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using cover
  have gateNextOne : (row80 w z a b c d e f g).getD 2 0=1 →
      (row80 w z a b c d e f g).getD 3 0≠9 := by
    intro h1
    have actualOne := nextOneFourth (nextThirdValue.trans h1)
    simpa only [nextFourthValue] using actualOne
  have gateNextSix : (row80 w z a b c d e f g).getD 2 0=6 →
      (row80 w z a b c d e f g).getD 3 0∈[0,1,2,10,11] := by
    intro h6
    have actualSix := nextSixFourth (nextThirdValue.trans h6)
    simpa only [nextFourthValue] using actualSix
  have gate : Gate w z a b c d e f g :=
    ⟨gate73,gate74,gate75,gate78,gateNextPair,gateNextThird,gateNextOne,gateNextSix⟩
  have selected := gate_selected w z a b c d e f g wvalues gate
  exact ⟨w,z,a,b,c,d,e,f,g,{
    prior := ⟨a0,b0,c0,d0,e0,f0,g0,prior⟩
    width_five := hw5,wval := old.wval,zval := rfl
    acut := acut,bcut := bcut,ccut := ccut,dcut := dcut
    ecut := ecut,fcut := fcut,gcut := gactual
    q73 := q73,q74 := q74,q75 := q75,q76 := q76
    q77 := q77,q78 := q78,q79 := q79,qnext := qnext
    link73four := link73four,cut73four := cut73four
    link74four := link74four,cut74four := cut74four
    link75four := link75four,link75three := link75three
    link75two := link75two,cut75two := old.cut75two
    pair78 := pair78,next_pair := nextPair,next_third := nextThird
    next_one_fourth := nextOneFourth,next_six_fourth := nextSixFourth
    gate := gate,selected := selected }⟩

theorem caps_phase73_eleven_fifth_selected
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,11]) :
    ((Q rows base 73).getD 3 0=3 ∧
      (Q rows base 73).getD 4 0∈[11,13,14,15,16,17,18] ∧
      (rows.getD ((base+80)%240) []).getD 2 0=6) ∨
    ((Q rows base 73).getD 3 0=4 ∧
      (Q rows base 73).getD 4 0∈[5,6,7,8,9] ∧
      (rows.getD ((base+80)%240) []).getD 2 0=1) ∨
    ((Q rows base 73).getD 3 0=8 ∧
      (Q rows base 73).getD 4 0∈[1,3,4,5,6,7,8] ∧
      (rows.getD ((base+80)%240) []).getD 2 0=6) ∨
    ((Q rows base 73).getD 3 0=9 ∧
      (Q rows base 73).getD 4 0∈[4,5,6,7,8] ∧
      (rows.getD ((base+80)%240) []).getD 2 0=1) := by
  obtain ⟨w,z,a,b,c,d,e,f,g,p⟩ :=
    caps_phase73_eleven_fifth_profile width rows hc base hb entry
  have nextThird := take_value _ _ 4 2 (by decide) p.qnext
  simpa only [Selected,p.wval,p.zval,←nextThird] using p.selected

theorem caps_phase73_eleven_fourth_next_pairs
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,11]) :
    ((Q rows base 73).getD 3 0=3 ∧
      (rows.getD ((base+80)%240) []).getD 2 0=6) ∨
    ((Q rows base 73).getD 3 0=4 ∧
      (rows.getD ((base+80)%240) []).getD 2 0=1) ∨
    ((Q rows base 73).getD 3 0=8 ∧
      (rows.getD ((base+80)%240) []).getD 2 0=6) ∨
    ((Q rows base 73).getD 3 0=9 ∧
      (rows.getD ((base+80)%240) []).getD 2 0=1) := by
  have selected := caps_phase73_eleven_fifth_selected width rows hc base hb entry
  rcases selected with ⟨h3,_,h6⟩ | ⟨h4,_,h1⟩ | ⟨h8,_,h6⟩ | ⟨h9,_,h1⟩
  · exact Or.inl ⟨h3,h6⟩
  · exact Or.inr (Or.inl ⟨h4,h1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h8,h6⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h9,h1⟩))

#print axioms caps_phase73_eleven_fifth_profile
#print axioms caps_phase73_eleven_fifth_selected
#print axioms caps_phase73_eleven_fourth_next_pairs
end W20ScalarT240.Terminal73ElevenFifth
