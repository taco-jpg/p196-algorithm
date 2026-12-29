import P196.W20ScalarT240.Terminal69OneZeroNineClosedAlgebra
import P196.W20ScalarT240.Terminal69OneFourthActual
import P196.W20ScalarT240.Terminal73FourteenClosedActual
import P196.W20ScalarT240.Terminal0ThirdCover
import P196.W20ScalarT240.WidthFive

namespace W20ScalarT240.Terminal69OneZeroNineClosed
open ColumnNormalization Terminal76Boundary ExceptionalPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev actual_edge := p196LateLowerEdge
private abbrev actual_cut := p196LateLowerCut
private abbrev take_value := p196SeventyThreeFourteenTakeValue
private abbrev take_three_shape := p196SeventyThreeClosedShape

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (a b c d e f g h i j k : Fin 2) : Prop where
  width5 : 5≤width
  prior69 : ∃ w : Fin 19, ∃ A B C D : Fin 2,
    Terminal69OneFourth.ActualProfile rows base w A B C D
  prior73 : ∃ z : Fin 19, ∃ d72 a73 b74 c75 e76 : Fin 2,
    Terminal73PairFrom72.ActualProfile rows base z d72 a73 b74 c75 e76
  acut : a.val=highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 5
  bcut : b.val=highCarryAt (rows.getD (base+70) []) (scalarCarry (base+70)) 5
  ccut : c.val=highCarryAt (rows.getD (base+71) []) (scalarCarry (base+71)) 5
  dcut : d.val=highCarryAt (rows.getD (base+72) []) (scalarCarry (base+72)) 5
  ecut : e.val=highCarryAt (rows.getD (base+73) []) (scalarCarry (base+73)) 4
  fcut : f.val=highCarryAt (rows.getD (base+74) []) (scalarCarry (base+74)) 4
  gcut : g.val=highCarryAt (rows.getD (base+75) []) (scalarCarry (base+75)) 4
  hcut : h.val=highCarryAt (rows.getD (base+76) []) (scalarCarry (base+76)) 4
  icut : i.val=highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 3
  jcut : j.val=highCarryAt (rows.getD (base+78) []) (scalarCarry (base+78)) 3
  kcut : k.val=highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 3
  q69 : (rows.getD (base+69) []).take 5=[12,10,1,0,9]
  q70 : (rows.getD (base+70) []).take 5=row70 a
  q71 : (rows.getD (base+71) []).take 5=row71 a b
  q72 : (rows.getD (base+72) []).take 5=row72 a b c
  q73raw : (rows.getD (base+73) []).take 4=row73 a b c d
  q74 : (rows.getD (base+74) []).take 4=late74 (row73 a b c d) e
  q75 : (rows.getD (base+75) []).take 4=late75 (row73 a b c d) e f
  q76 : (rows.getD (base+76) []).take 4=late76 (row73 a b c d) e f g
  q77 : (rows.getD (base+77) []).take 3=late77 (row73 a b c d) e f g h
  q78 : (rows.getD (base+78) []).take 3=late78 (row73 a b c d) e f g h i
  q79 : (rows.getD (base+79) []).take 3=late79 (row73 a b c d) e f g h i j
  qnext : (rows.getD ((base+80)%240) []).take 3=late80 (row73 a b c d) e f g h i j k
  cut75two : highCarryAt (rows.getD (base+75) []) (scalarCarry (base+75)) 2=1
  gate75 : ((late75 (row73 a b c d) e f).getD 2 0+
    ((late75 (row73 a b c d) e f).getD 3 0+g.val)/10)/10=1
  head78 : (late78 (row73 a b c d) e f g h i).getD 0 0=7
  next_pair : (late80 (row73 a b c d) e f g h i j k).take 2=[17,3] ∨
    (late80 (row73 a b c d) e f g h i j k).take 2=[17,12]
  next_third : (late80 (row73 a b c d) e f g h i j k).getD 2 0∈[1,6,10,15]
  selected : a.val=0 ∧ c.val=0
  q73 : (rows.getD (base+73) []).take 4=[11,12,14,15]

theorem caps_phase69_one_zero_nine_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+69) []).take 5=[12,10,1,0,9]) :
    ∃ a b c d e f g h i j k : Fin 2,
      ActualProfile width rows base a b c d e f g h i j k := by
  have hw5 : 5≤width := caps_width_five width rows hc
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) hw5
  have hw3 : 3≤width := Nat.le_trans (by decide : 3≤5) hw5
  have hw2 : 2≤width := Nat.le_trans (by decide : 2≤5) hw5
  have entry3 : (rows.getD (base+69) []).take 3=[12,10,1] := by
    have cropped := congrArg (List.take 3) entry
    simpa only [List.take_take] using cropped
  obtain ⟨w,A,B,C,D,prior69⟩ :=
    Terminal69OneFourth.caps_phase69_one_fourth_profile width rows hc base hb entry3
  obtain ⟨z72,d72,a73,b74,c75,e76,prior73⟩ :=
    Terminal73PairFrom72.caps_phase73_pair_profile width rows hc base hb
  have old75 : highCarryAt (rows.getD (base+75) []) (scalarCarry (base+75)) 2=1 :=
    prior73.ccut.symm.trans prior73.selected.2.2.2.2.2.2
  obtain ⟨a,acut,out69⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 69 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  have q70 : (rows.getD (base+70) []).take 5=row70 a := by
    simpa only [entry,row70] using out69
  obtain ⟨b,bcut,out70⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 70 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  have q71 : (rows.getD (base+71) []).take 5=row71 a b := by
    simpa only [q70,row71] using out70
  obtain ⟨c,ccut,out71⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 71 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  have q72 : (rows.getD (base+72) []).take 5=row72 a b c := by
    simpa only [q71,row72] using out71
  obtain ⟨d,dcut,out72⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 72 (by decide) (by decide) 5 (by decide) hw5 4 (by decide)
  have q73raw : (rows.getD (base+73) []).take 4=row73 a b c d := by
    simpa only [q72,row73] using out72
  obtain ⟨e,ecut,out73⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 73 (by decide) (by decide) 4 (by decide) hw4 4 (by decide)
  have q74 : (rows.getD (base+74) []).take 4=late74 (row73 a b c d) e := by
    simpa only [q73raw,late74] using out73
  obtain ⟨f,fcut,out74⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 74 (by decide) (by decide) 4 (by decide) hw4 4 (by decide)
  have q75 : (rows.getD (base+75) []).take 4=late75 (row73 a b c d) e f := by
    simpa only [q74,late75] using out74
  obtain ⟨g,gcut,out75⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 75 (by decide) (by decide) 4 (by decide) hw4 4 (by decide)
  have q76 : (rows.getD (base+76) []).take 4=late76 (row73 a b c d) e f g := by
    simpa only [q75,late76] using out75
  obtain ⟨h,hcut,out76⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 76 (by decide) (by decide) 4 (by decide) hw4 3 (by decide)
  have q77 : (rows.getD (base+77) []).take 3=late77 (row73 a b c d) e f g h := by
    simpa only [q76,late77] using out76
  obtain ⟨i,icut,out77⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 77 (by decide) (by decide) 3 (by decide) hw3 3 (by decide)
  have q78 : (rows.getD (base+78) []).take 3=late78 (row73 a b c d) e f g h i := by
    simpa only [q77,late78] using out77
  obtain ⟨j,jcut,out78⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 78 (by decide) (by decide) 3 (by decide) hw3 3 (by decide)
  have q79 : (rows.getD (base+79) []).take 3=late79 (row73 a b c d) e f g h i j := by
    simpa only [q78,late79] using out78
  obtain ⟨k,kactual,edge79⟩ := LatePrefixBoundary.caps_phase79_inlet
    width rows hc base hb 3 (by decide) hw3
  have kcut : k.val=highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 3 :=
    kactual
  have qnext : (rows.getD ((base+80)%240) []).take 3=
      late80 (row73 a b c d) e f g h i j k := by
    have image := (ActualPrefixForward.partial_edge_forward 79 _ _ k.val edge79).2
    change (rows.getD ((base+80)%240) []).take 3=
      step 79 ((rows.getD (base+79) []).take 3) k.val at image
    have cropped := congrArg (List.take 3) image
    simpa only [List.take_take,Nat.min_self,q79,late80] using cropped
  have rec75three := actual_cut width rows hc (base+75) (by omega) 3 hw4
    (late75 (row73 a b c d) e f) q75 g gcut
  have ports75 := edge_ports width (base+75) _ _
    (actual_edge width rows hc (base+75) (by omega))
  have idx75 : 2<(rows.getD (base+75) []).length := by rw [ports75.1]; omega
  have rec75two := highCarryAt_eq (rows.getD (base+75) [])
    (scalarCarry (base+75)) 2 idx75
  change highCarryAt (rows.getD (base+75) []) (scalarCarry (base+75)) 2=
    ((rows.getD (base+75) []).getD 2 0+
      highCarryAt (rows.getD (base+75) []) (scalarCarry (base+75)) 3)/10 at rec75two
  rw [old75,take_value _ (late75 (row73 a b c d) e f) 4 2 (by decide) q75,
    rec75three] at rec75two
  have gate75 : ((late75 (row73 a b c d) e f).getD 2 0+
      ((late75 (row73 a b c d) e f).getD 3 0+g.val)/10)/10=1 := rec75two.symm
  have hg78 := LatePrefixTransport.caps_late_head_guard width rows hc base hb
    78 (by decide) (by decide) 3 (by decide)
  have hm78 : headDigit ((rows.getD (base+78) []).take 3)∈headDomain 78 :=
    of_decide_eq_true hg78
  have domain78 : headDomain 78=[7] := rfl
  have head78actual : headDigit ((rows.getD (base+78) []).take 3)=7 := by
    simpa only [domain78,List.mem_singleton] using hm78
  have head78 : (late78 (row73 a b c d) e f g h i).getD 0 0=7 := by
    rw [q78] at head78actual
    exact head78actual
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
  have zb : (rows.getD ((base+80)%240) []).getD 2 0≤18 :=
    portsNext.2.2.1 _ (List.mem_of_mem_take (by rw [shape]; simp))
  have pairActual : (rows.getD ((base+80)%240) []).take 2=
      [17,(rows.getD ((base+80)%240) []).getD 1 0] := by
    have cropped := congrArg (List.take 2) shape
    simpa only [List.take_take,Nat.min_eq_left (by decide : 2≤3)] using cropped
  have nextPair := Terminal76Boundary.caps_next_base_second width rows hc base hb hw2
    ((rows.getD ((base+80)%240) []).getD 1 0) xb pairActual
  have nextThird := Terminal0ThirdCover.caps_next_base_pair_third_cover
    width rows hc base hb hw3
    ((rows.getD ((base+80)%240) []).getD 1 0)
    ((rows.getD ((base+80)%240) []).getD 2 0) nextPair zb shape
  have pairModel : (late80 (row73 a b c d) e f g h i j k).take 2=[17,3] ∨
      (late80 (row73 a b c d) e f g h i j k).take 2=[17,12] := by
    have cropped := congrArg (List.take 2) qnext
    have crop : (rows.getD ((base+80)%240) []).take 2=
        (late80 (row73 a b c d) e f g h i j k).take 2 := by
      simpa only [List.take_take,Nat.min_eq_left (by decide : 2≤3)] using cropped
    rcases nextPair with p3 | p12
    · left
      exact crop.symm.trans (by simpa only [p3] using pairActual)
    · right
      exact crop.symm.trans (by simpa only [p12] using pairActual)
  have thirdModel : (late80 (row73 a b c d) e f g h i j k).getD 2 0∈[1,6,10,15] := by
    have domain : (rows.getD ((base+80)%240) []).getD 2 0∈[1,6,10,15] := by
      simpa only [List.mem_cons,List.not_mem_nil,or_false] using nextThird
    rw [take_value _ (late80 (row73 a b c d) e f g h i j k) 3 2 (by decide) qnext] at domain
    exact domain
  have selected := late_selection a b c d e f g h i j k
    gate75 head78 pairModel thirdModel
  exact ⟨a,b,c,d,e,f,g,h,i,j,k,{
    width5 := hw5
    prior69 := ⟨w,A,B,C,D,prior69⟩
    prior73 := ⟨z72,d72,a73,b74,c75,e76,prior73⟩
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    fcut := fcut
    gcut := gcut
    hcut := hcut
    icut := icut
    jcut := jcut
    kcut := kcut
    q69 := entry
    q70 := q70
    q71 := q71
    q72 := q72
    q73raw := q73raw
    q74 := q74
    q75 := q75
    q76 := q76
    q77 := q77
    q78 := q78
    q79 := q79
    qnext := qnext
    cut75two := old75
    gate75 := gate75
    head78 := head78
    next_pair := pairModel
    next_third := thirdModel
    selected := ⟨selected.1,selected.2.1⟩
    q73 := q73raw.trans selected.2.2 }⟩

theorem caps_phase69_one_zero_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+69) []).take 5=[12,10,1,0,9]) : False := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,p⟩ :=
    caps_phase69_one_zero_nine_profile width rows hc base hb entry
  have entry73 : (rows.getD (base+73) []).take 3=[11,12,14] := by
    have cropped := congrArg (List.take 3) p.q73
    simpa only [List.take_take] using cropped
  exact Terminal73FourteenClosed.caps_phase73_fourteen_excluded
    width rows hc base hb entry73

#print axioms caps_phase69_one_zero_nine_profile
#print axioms caps_phase69_one_zero_nine_excluded
end W20ScalarT240.Terminal69OneZeroNineClosed
