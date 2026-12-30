import Lean
import P196.W20ScalarT240.Terminal73TwelveFourClosedAlgebra
import P196.W20ScalarT240.Terminal73TwelveNextPortsActual
import P196.W20ScalarT240.Terminal0SixFourthReturn

namespace W20ScalarT240.Terminal73TwelveFourClosed
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

private abbrev take_value := p196TwelvePortsValue
private abbrev take_succ_getD := p196TwelvePortsTakeSucc
private abbrev actual_edge := p196TwelvePortsEdge
private abbrev actual_cut := p196TwelvePortsCut

private theorem crop (q p : List Nat) (n k : Nat) (hk : k≤n)
    (h : q.take n=p) : q.take k=p.take k := by
  simpa only [List.take_take,Nat.min_eq_left hk] using congrArg (List.take k) h

theorem caps_phase73_twelve_four_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 4=[11,12,12,4]) : False := by
  have triple : (Q rows base 73).take 3=[11,12,12] := by
    simpa only [List.take_take] using congrArg (List.take 3) entry
  have parent := Terminal73TwelveNextPorts.caps_phase73_twelve_next_profile
    width rows hc base hb triple
  have four : (Q rows base 73).getD 3 0=4 :=
    take_value _ _ 4 3 (by decide) entry
  have fifthZero := parent.four_fifth four
  obtain ⟨w,A,B,C,D,E,F,G,prior⟩ := parent.prior
  have wfour : w.val=4 := prior.prior.wval.trans four
  have sourcePort := prior.source
  have earlyCuts : A.val=0 ∧ B.val=0 := by
    unfold Terminal73TwelveFourthPorts.SourcePort at sourcePort
    rcases sourcePort with low | high
    · exact low.2
    · omega
  have zero73 : H rows base 73 4=0 := prior.prior.acut.symm.trans earlyCuts.1
  have zero74 : H rows base 74 4=0 := prior.prior.bcut.symm.trans earlyCuts.2
  have hw5 : 5≤width := caps_width_five width rows hc
  have hw4 : 4≤width := by omega
  have ports73 := edge_ports width (base+73) _ _
    (actual_edge width rows hc (base+73) (by omega))
  have q73 : (Q rows base 73).take 5=[11,12,12,4,0] := by
    calc
      _ = (Q rows base 73).take 4 ++ [(Q rows base 73).getD 4 0] :=
        take_succ_getD _ 4 (by rw [ports73.1]; omega)
      _ = [11,12,12,4,0] := by rw [entry,fifthZero]
  obtain ⟨a,acut,out73⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 73 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  have q74 : (Q rows base 74).take 5=row74 a := by
    simpa only [q73,row74] using out73
  obtain ⟨b,bcut,out74⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 74 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  have q75 : (Q rows base 75).take 5=row75 a b := by
    simpa only [q74,row75] using out74
  obtain ⟨c,ccut,out75⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 75 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  have q76 : (Q rows base 76).take 5=row76 a b c := by
    simpa only [q75,row76] using out75
  obtain ⟨d,dcut,out76⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 76 (by decide) (by decide) 5 (by decide) hw5 4 (by decide)
  have q77 : (Q rows base 77).take 4=row77 a b c d := by
    simpa only [q76,row77] using out76
  obtain ⟨e,ecut,out77⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 77 (by decide) (by decide) 4 (by decide) hw4 4 (by decide)
  have q78 : (Q rows base 78).take 4=row78 a b c d e := by
    simpa only [q77,row78] using out77
  obtain ⟨f,fcut,out78⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 78 (by decide) (by decide) 4 (by decide) hw4 4 (by decide)
  have q79 : (Q rows base 79).take 4=row79 a b c d e f := by
    simpa only [q78,row79] using out78
  obtain ⟨g,gcut,edge79⟩ := LatePrefixBoundary.caps_phase79_inlet
    width rows hc base hb 4 (by decide) hw4
  have qnext : (rows.getD ((base+80)%240) []).take 4=row80 a b c d e f g := by
    have image := (ActualPrefixForward.partial_edge_forward 79 _ _ g.val edge79).2
    change (rows.getD ((base+80)%240) []).take 4=
      step 79 ((Q rows base 79).take 4) g.val at image
    have cropped := congrArg (List.take 4) image
    simpa only [List.take_take,Nat.min_self,q79,row80] using cropped
  have rec73 := actual_cut width rows hc (base+73) (by omega) 4 hw5 _ q73 a acut
  have rec74 := actual_cut width rows hc (base+74) (by omega) 4 hw5 _ q74 b bcut
  have rec75 := actual_cut width rows hc (base+75) (by omega) 4 hw5 _ q75 c ccut
  have rec76 := actual_cut width rows hc (base+76) (by omega) 4 hw5 _ q76 d dcut
  have rec77 := actual_cut width rows hc (base+77) (by omega) 3 hw4 _ q77 e ecut
  have rec79 := actual_cut width rows hc (base+79) (by omega) 3 hw4 _ q79 g gcut
  change H rows base 73 4=(0+a.val)/10 at rec73
  change H rows base 74 4=((row74 a).getD 4 0+b.val)/10 at rec74
  change H rows base 75 4=((row75 a b).getD 4 0+c.val)/10 at rec75
  change H rows base 76 4=((row76 a b c).getD 4 0+d.val)/10 at rec76
  change H rows base 77 3=((row77 a b c d).getD 3 0+e.val)/10 at rec77
  change H rows base 79 3=((row79 a b c d e f).getD 3 0+g.val)/10 at rec79
  have shape75 : (row75 a b).take 4=[10,10,11,14] :=
    (crop _ _ 5 4 (by decide) q75).symm.trans prior.q75
  have shape76 : (row76 a b c).take 4=[1,2,4,9] :=
    (crop _ _ 5 4 (by decide) q76).symm.trans prior.q76
  have shape77 : (row77 a b c d).take 3=[3,6,14] :=
    (crop _ _ 4 3 (by decide) q77).symm.trans prior.q77
  have shape78 : (row78 a b c d e).take 3=[7,13,8] :=
    (crop _ _ 4 3 (by decide) q78).symm.trans prior.q78
  have shape79 : (row79 a b c d e f).take 3=[8,11,12] :=
    (crop _ _ 4 3 (by decide) q79).symm.trans prior.q79
  have shapeNext : (row80 a b c d e f g).take 3=[17,3,6] :=
    (crop _ _ 4 3 (by decide) qnext).symm.trans prior.qnext
  let x := (rows.getD ((base+80)%240) []).getD 3 0
  have portsNext := edge_ports width ((base+80)%240) _ _
    (actual_edge width rows hc ((base+80)%240) (Nat.mod_lt _ (by decide)))
  have actualNext : (rows.getD ((base+80)%240) []).take 4=[17,3,6,x] := by
    calc
      _ = (rows.getD ((base+80)%240) []).take 3 ++ [x] :=
        take_succ_getD _ 3 (by rw [portsNext.1]; omega)
      _ = [17,3,6,x] := by rw [prior.qnext]
  have xb : x≤18 := portsNext.2.2.1 x
    (List.mem_of_mem_take (by rw [actualNext]; simp))
  have cover := Terminal0SixFourthReturn.caps_next_base_1736_fourth_cover_refined
    width rows hc base hb hw4 x xb actualNext
  have nextMember : x∈[0,1,2,10,11] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    exact cover
  have nextValue : x=(row80 a b c d e f g).getD 3 0 :=
    take_value _ _ 4 3 (by decide) qnext
  have allowed : (row80 a b c d e f g).getD 3 0∈[0,1,2,10,11] := by
    rw [←nextValue]
    exact nextMember
  have gate : Gate a b c d e f g :=
    ⟨rec73.symm.trans zero73,rec74.symm.trans zero74,
      rec75.symm.trans prior.cut75_four,rec76.symm.trans prior.cut76_four,
      rec77.symm.trans prior.cut77_three,rec79.symm.trans prior.cut79_three,
      shape75,shape76,shape77,shape78,shape79,shapeNext,allowed⟩
  exact fifth_zero_closed a b c d e f g gate

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal73TwelveNextPorts.ActualProfile width rows base
  q73 : (Q rows base 73).take 4=[11,12,12,8]
  cut73_four : H rows base 73 4=1

theorem caps_phase73_twelve_eight_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,12]) :
    ActualProfile width rows base := by
  have prior := Terminal73TwelveNextPorts.caps_phase73_twelve_next_profile
    width rows hc base hb entry
  have ports73 := edge_ports width (base+73) _ _
    (actual_edge width rows hc (base+73) (by omega))
  have hw5 := caps_width_five width rows hc
  have extension : (Q rows base 73).take 4=
      [11,12,12,(Q rows base 73).getD 3 0] := by
    have h := take_succ_getD (Q rows base 73) 3 (by rw [ports73.1]; omega)
    rw [entry] at h
    exact h
  have choices := prior.fourths
  simp only [List.mem_cons,List.not_mem_nil,or_false] at choices
  have eight : (Q rows base 73).getD 3 0=8 := by
    rcases choices with four | eight
    · have qfour : (Q rows base 73).take 4=[11,12,12,4] := by
        simpa only [four] using extension
      exact False.elim (caps_phase73_twelve_four_excluded width rows hc base hb qfour)
    · exact eight
  have q73 : (Q rows base 73).take 4=[11,12,12,8] := by
    simpa only [eight] using extension
  obtain ⟨w,A,B,C,D,E,F,G,old⟩ := prior.prior
  have wEight : w.val=8 := old.prior.wval.trans eight
  have sourcePort := old.source
  have aOne : A.val=1 := by
    unfold Terminal73TwelveFourthPorts.SourcePort at sourcePort
    rcases sourcePort with low | high
    · omega
    · exact high.2
  exact ⟨prior,q73,old.prior.acut.symm.trans aOne⟩

#print axioms caps_phase73_twelve_four_excluded
#print axioms caps_phase73_twelve_eight_profile
end W20ScalarT240.Terminal73TwelveFourClosed
