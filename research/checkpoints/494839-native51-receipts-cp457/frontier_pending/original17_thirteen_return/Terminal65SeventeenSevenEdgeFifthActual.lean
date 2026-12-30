import Lean
import P196.W20ScalarT240.Terminal65SeventeenSevenEdgeFifthAlgebra
import P196.W20ScalarT240.Terminal65SeventeenSevenSmallFifthActual

namespace W20ScalarT240.Terminal65SeventeenSevenEdgeFifth
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
open Terminal65SeventeenSevenSmallFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196SixtyFiveEdgeActualEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenSevenSmallFifthActual
    `W20ScalarT240.Terminal65SeventeenSevenSmallFifth.actual_edge)
private abbrev actual_edge := p196SixtyFiveEdgeActualEdge

elab "p196SixtyFiveEdgePhaseLt" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenSevenSmallFifthActual
    `W20ScalarT240.Terminal65SeventeenSevenSmallFifth.phase_lt)
private abbrev phase_lt := p196SixtyFiveEdgePhaseLt

elab "p196SixtyFiveEdgeActualForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenSevenSmallFifthActual
    `W20ScalarT240.Terminal65SeventeenSevenSmallFifth.actual_forward)
private abbrev actual_forward := p196SixtyFiveEdgeActualForward

elab "p196SixtyFiveEdgeActualCut" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenSevenSmallFifthActual
    `W20ScalarT240.Terminal65SeventeenSevenSmallFifth.actual_cut)
private abbrev actual_cut := p196SixtyFiveEdgeActualCut

elab "p196SixtyFiveEdgeGetDBound" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenSevenSmallFifthActual
    `W20ScalarT240.Terminal65SeventeenSevenSmallFifth.getD_bound)
private abbrev getD_bound := p196SixtyFiveEdgeGetDBound

elab "p196SixtyFiveEdgeImageValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenSevenSmallFifthActual
    `W20ScalarT240.Terminal65SeventeenSevenSmallFifth.image_value)
private abbrev image_value := p196SixtyFiveEdgeImageValue

elab "p196SixtyFiveEdgeExtendFive" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenSevenSmallFifthActual
    `W20ScalarT240.Terminal65SeventeenSevenSmallFifth.extend_five)
private abbrev extend_five := p196SixtyFiveEdgeExtendFive

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base x : Nat)
    (e f g h k : Fin 2) : Prop where
  prior : ∃ w : Fin 19, ∃ A B C D : Fin 2,
    Terminal65SeventeenClean.ActualProfile rows base w A B C D
  width_six : 6≤width
  q65 : (Q rows base 65).take 5=[5,17,17,7,x]
  ecut : e.val=H rows base 65 5
  fcut : f.val=H rows base 66 5
  gcut : g.val=H rows base 67 5
  hcut : h.val=H rows base 68 5
  kcut : k.val=H rows base 69 4
  q66 : (Q rows base 66).take 5=row66 x e
  q67 : (Q rows base 67).take 5=row67 x e f
  q68 : (Q rows base 68).take 5=row68 x e f g
  q69 : (Q rows base 69).take 4=row69 x e f g h
  cut67_four_one : H rows base 67 4=1
  cut69_three_zero : H rows base 69 3=0
  middle_link : ((row67 x e f).getD 4 0+g.val)/10=1
  target_link : ((row69 x e f g h).getD 3 0+k.val)/10=0
  selected : EdgeSelected x e.val g.val (row69 x e f g h)

theorem caps_phase65_seventeen_seven_edge_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw : 6≤width) (x : Nat) (hx : x=7 ∨ x=8 ∨ x=15 ∨ x=16 ∨ x=17)
    (entry : (Q rows base 65).take 5=[5,17,17,7,x]) :
    ∃ e f g h k : Fin 2, ActualProfile width rows base x e f g h k := by
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤6) hw
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤6) hw
  have entry3 : (Q rows base 65).take 3=[5,17,17] := by
    simpa only [List.take_take] using congrArg (List.take 3) entry
  obtain ⟨w,A,B,C,D,old⟩ :=
    Terminal65SeventeenClean.caps_phase65_seventeen_seventeen_clean_profile
      width rows hc base hb entry3
  have cut67one : H rows base 67 4=1 := old.prior.trace.ccut.symm.trans old.selected.1
  have cut69zero : H rows base 69 3=0 := old.cut69_three_zero
  obtain ⟨e,ecut,out65⟩ := actual_forward width rows hc base hb
    65 (by decide) 5 (by decide) hw5 5 (by decide)
  have q66 : (Q rows base 66).take 5=row66 x e := by
    change (Q rows base 66).take 5=
      (step 65 ((Q rows base 65).take 5) e.val).take 5 at out65
    simpa only [entry,row66] using out65
  obtain ⟨f,fcut,out66⟩ := actual_forward width rows hc base hb
    66 (by decide) 5 (by decide) hw5 5 (by decide)
  have q67 : (Q rows base 67).take 5=row67 x e f := by
    change (Q rows base 67).take 5=
      (step 66 ((Q rows base 66).take 5) f.val).take 5 at out66
    simpa only [q66,row67] using out66
  obtain ⟨g,gcut,out67⟩ := actual_forward width rows hc base hb
    67 (by decide) 5 (by decide) hw5 5 (by decide)
  have q68 : (Q rows base 68).take 5=row68 x e f g := by
    change (Q rows base 68).take 5=
      (step 67 ((Q rows base 67).take 5) g.val).take 5 at out67
    simpa only [q67,row68] using out67
  obtain ⟨h,hcut,out68⟩ := actual_forward width rows hc base hb
    68 (by decide) 5 (by decide) hw5 4 (by decide)
  have q69 : (Q rows base 69).take 4=row69 x e f g h := by
    change (Q rows base 69).take 4=
      (step 68 ((Q rows base 68).take 5) h.val).take 4 at out68
    simpa only [q68,row69] using out68
  have ports69 := edge_ports width (base+69) _ _
    (actual_edge width rows hc _ (phase_lt base 69 hb (by decide)))
  let k : Fin 2 := ⟨H rows base 69 4,Nat.lt_succ_of_le (ports69.2.2.2.2.1 4)⟩
  have kcut : k.val=H rows base 69 4 := rfl
  have middle := actual_cut width rows hc (base+67)
    (phase_lt base 67 hb (by decide)) 4 hw5 _ q67 g gcut
  have target := actual_cut width rows hc (base+69)
    (phase_lt base 69 hb (by decide)) 3 hw4 _ q69 k kcut
  have middleLink : ((row67 x e f).getD 4 0+g.val)/10=1 :=
    middle.symm.trans cut67one
  have targetLink : ((row69 x e f g h).getD 3 0+k.val)/10=0 :=
    target.symm.trans cut69zero
  have selected := edge_certificate x hx e f g h k middleLink targetLink
  exact ⟨e,f,g,h,k,{
    prior := ⟨w,A,B,C,D,old⟩
    width_six := hw
    q65 := entry
    ecut := ecut
    fcut := fcut
    gcut := gcut
    hcut := hcut
    kcut := kcut
    q66 := q66
    q67 := q67
    q68 := q68
    q69 := q69
    cut67_four_one := cut67one
    cut69_three_zero := cut69zero
    middle_link := middleLink
    target_link := targetLink
    selected := selected }⟩

theorem caps_phase66_eleven_fifteen_eleven_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw : 6≤width)
    (entry66 : (Q rows base 66).take 5=[11,15,15,16,11])
    (entry67 : (Q rows base 67).take 5=[11,8,12,13,9])
    (entry68 : (Q rows base 68).take 5=[3,18,5,8,0])
    (cut67five : H rows base 67 5=1)
    (cut69four : H rows base 69 4=1) : False := by
  let u := (Q rows base 66).getD 5 0
  let v := (Q rows base 67).getD 5 0
  let w := (Q rows base 68).getD 5 0
  have ports66 := edge_ports width (base+66) _ _
    (actual_edge width rows hc _ (phase_lt base 66 hb (by decide)))
  have ub : u≤18 := getD_bound _ ports66.2.2.1 5
  have raw66 : (Q rows base 66).take 6=[11,15,15,16,11,u] :=
    extend_five width rows hc base hb 66 (by decide) hw _ entry66
  have raw67 : (Q rows base 67).take 6=[11,8,12,13,9,v] :=
    extend_five width rows hc base hb 67 (by decide) hw _ entry67
  have raw68 : (Q rows base 68).take 6=[3,18,5,8,0,w] :=
    extend_five width rows hc base hb 68 (by decide) hw _ entry68
  obtain ⟨f,fcut,out66⟩ := actual_forward width rows hc base hb
    66 (by decide) 6 (by decide) hw 6 (by decide)
  change (Q rows base 67).take 6=
    (step 66 ((Q rows base 66).take 6) f.val).take 6 at out66
  have veq : v=(u+1)%10+(11+(u+f.val)/10)%10 := by
    have image := image_value _ _ 6 5 (by decide) out66
    rw [raw66,sixth67_eleven_image] at image
    exact image
  have bounds := middle_eleven_bound u f.val ub (Nat.le_of_lt_succ f.isLt)
  have vb : v≤12 := by
    rw [veq]
    exact Nat.le_trans bounds (by decide : 11≤12)
  obtain ⟨g,gcut,out67⟩ := actual_forward width rows hc base hb
    67 (by decide) 6 (by decide) hw 6 (by decide)
  change (Q rows base 68).take 6=
    (step 67 ((Q rows base 67).take 6) g.val).take 6 at out67
  have weq : w=(v+1)%10+(v+g.val)%10 := by
    have image := image_value _ _ 6 5 (by decide) out67
    rw [raw67,sixth68_image] at image
    exact image
  have cut67 := actual_cut width rows hc (base+67)
    (phase_lt base 67 hb (by decide)) 5 hw _ raw67 g gcut
  change H rows base 67 5=(v+g.val)/10 at cut67
  have middle : (v+g.val)/10=1 := cut67.symm.trans cut67five
  obtain ⟨h,hcut,out68⟩ := actual_forward width rows hc base hb
    68 (by decide) 6 (by decide) hw 5 (by decide)
  change (Q rows base 69).take 5=
    (step 68 ((Q rows base 68).take 6) h.val).take 5 at out68
  have output : (Q rows base 69).getD 4 0=w%10+((w+h.val)/10)%10 := by
    have image := image_value _ _ 5 4 (by decide) out68
    rw [raw68,fifth69_image] at image
    exact image
  have final := final_bound v g.val h.val vb
    (Nat.le_of_lt_succ g.isLt) (Nat.le_of_lt_succ h.isLt) middle
  dsimp only at final
  have fifthBound : (Q rows base 69).getD 4 0≤6 := by
    rw [output,weq]
    exact final.2.2
  have ports69 := edge_ports width (base+69) _ _
    (actual_edge width rows hc _ (phase_lt base 69 hb (by decide)))
  have nextBound : H rows base 69 5≤1 := ports69.2.2.2.2.1 5
  have hi : 4<(Q rows base 69).length := by
    change 4<(rows.getD (base+69) []).length
    rw [ports69.1]
    exact Nat.lt_of_lt_of_le (by decide : 4<6) hw
  have link : H rows base 69 4=
      ((Q rows base 69).getD 4 0+H rows base 69 5)/10 :=
    highCarryAt_eq _ _ 4 hi
  have small : (Q rows base 69).getD 4 0+H rows base 69 5<10 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add fifthBound nextBound) (by decide : 6+1<10)
  have zero : H rows base 69 4=0 := link.trans (Nat.div_eq_of_lt small)
  exact Nat.zero_ne_one (zero.symm.trans cut69four)

private theorem late_eleven_non_six_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (x : Nat) (hx : x=7 ∨ x=9)
    (entry : (Q rows base 69).take 4=[12,14,11,x]) : False := by
  have sourcePort : Terminal65SeventeenTwoThreeFuture.SourcePort 0 x := by
    rcases hx with rfl | rfl <;>
      simp [Terminal65SeventeenTwoThreeFuture.SourcePort]
  obtain ⟨A69,B70,C71,D72,later⟩ :=
    Terminal65SeventeenTwoThreeFuture.caps_phase69_fourteen_small_late_profile
      width rows hc base hb (0 : Fin 2) x entry sourcePort
  have selection := later.selected
  change Terminal65SeventeenTwoThreeFuture.FinalPort 0 x A69.val _ at selection
  unfold Terminal65SeventeenTwoThreeFuture.FinalPort at selection
  rcases selection with bad | bad
  · have impossible := bad.2.1
    omega
  · have impossible := bad.1
    omega

theorem caps_phase65_seventeen_seven_edge_fifth_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw : 6≤width) (x : Nat)
    (hx : x=7 ∨ x=8 ∨ x=15 ∨ x=16 ∨ x=17)
    (entry : (Q rows base 65).take 5=[5,17,17,7,x]) : False := by
  obtain ⟨e,f,g,h,k,p⟩ := caps_phase65_seventeen_seven_edge_fifth_profile
    width rows hc base hb hw x hx entry
  rcases p.selected with first | second | third | fourth
  · exact late_eleven_non_six_excluded width rows hc base hb 9 (Or.inr rfl)
      (p.q69.trans first.2.2.2)
  · exact late_eleven_non_six_excluded width rows hc base hb 7 (Or.inl rfl)
      (p.q69.trans second.2.2.2)
  · obtain ⟨hx,he,hg,model69⟩ := third
    have entry69 : (Q rows base 69).take 4=[12,14,13,8] := p.q69.trans model69
    have sourcePort : Terminal65SeventeenTwoThreeFuture.SourcePort 1 8 := by
      simp [Terminal65SeventeenTwoThreeFuture.SourcePort]
    obtain ⟨A69,B70,C71,D72,later⟩ :=
      Terminal65SeventeenTwoThreeFuture.caps_phase69_fourteen_small_late_profile
        width rows hc base hb (1 : Fin 2) 8 entry69 sourcePort
    have aone : A69.val=1 := by
      have selection := later.selected
      change Terminal65SeventeenTwoThreeFuture.FinalPort 1 8 A69.val _ at selection
      unfold Terminal65SeventeenTwoThreeFuture.FinalPort at selection
      rcases selection with bad | good
      · have impossible := bad.1
        omega
      · rcases good.2.1 with chosen | bad
        · exact chosen.2
        · have impossible := bad.1
          omega
    have eOne : e=(1 : Fin 2) := Fin.ext he
    have gOne : g=(1 : Fin 2) := Fin.ext hg
    have literal := fifteen_rows f h
    have entry66 : (Q rows base 66).take 5=[11,15,15,16,11] :=
      p.q66.trans (by simpa only [hx,eOne] using literal.1)
    have entry67 : (Q rows base 67).take 5=[11,8,12,13,9] :=
      p.q67.trans (by simpa only [hx,eOne] using literal.2.1)
    have entry68 : (Q rows base 68).take 5=[3,18,5,8,0] :=
      p.q68.trans (by simpa only [hx,eOne,gOne] using literal.2.2.1)
    exact caps_phase66_eleven_fifteen_eleven_excluded width rows hc base hb hw
      entry66 entry67 entry68 (p.gcut.symm.trans hg) (later.acut.symm.trans aone)
  · have entry69 : (Q rows base 69).take 4=[12,14,13,9] :=
      p.q69.trans fourth.2.2.2
    obtain ⟨v,a,b,c,d,later⟩ :=
      Terminal69FourteenThirteenNineFifth.caps_phase69_fourteen_thirteen_nine_refined_profile
        width rows hc base hb entry69
    exact Terminal73TwelveEightTailClosed.caps_phase73_twelve_excluded
      width rows hc base hb later.q73three

theorem caps_phase65_seventeen_seven_bounded_fifth_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw : 6≤width) (x : Nat) (lower : 7≤x) (upper : x≤17)
    (entry : (Q rows base 65).take 5=[5,17,17,7,x]) : False := by
  by_cases middle : 9≤x ∧ x≤14
  · exact Terminal65SeventeenSevenSmallFifth.caps_phase65_seventeen_seven_small_fifth_excluded
      width rows hc base hb hw x middle.1 middle.2 entry
  · have edge : x=7 ∨ x=8 ∨ x=15 ∨ x=16 ∨ x=17 := by omega
    exact caps_phase65_seventeen_seven_edge_fifth_excluded
      width rows hc base hb hw x edge entry

#print axioms caps_phase65_seventeen_seven_edge_fifth_profile
#print axioms caps_phase66_eleven_fifteen_eleven_excluded
#print axioms caps_phase65_seventeen_seven_edge_fifth_excluded
#print axioms caps_phase65_seventeen_seven_bounded_fifth_excluded
end W20ScalarT240.Terminal65SeventeenSevenEdgeFifth
