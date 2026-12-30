import Lean
import P196.W20ScalarT240.Terminal65SeventeenThreeClosedAlgebra
import P196.W20ScalarT240.Terminal65SeventeenSevenEdgeFifthActual

namespace W20ScalarT240.Terminal65SeventeenThreeClosed
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
open Terminal65SeventeenSevenSmallFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196SixtyFiveThreeActualEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenSevenSmallFifthActual
    `W20ScalarT240.Terminal65SeventeenSevenSmallFifth.actual_edge)
private abbrev actual_edge := p196SixtyFiveThreeActualEdge

elab "p196SixtyFiveThreePhaseLt" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenSevenSmallFifthActual
    `W20ScalarT240.Terminal65SeventeenSevenSmallFifth.phase_lt)
private abbrev phase_lt := p196SixtyFiveThreePhaseLt

elab "p196SixtyFiveThreeActualForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenSevenSmallFifthActual
    `W20ScalarT240.Terminal65SeventeenSevenSmallFifth.actual_forward)
private abbrev actual_forward := p196SixtyFiveThreeActualForward

elab "p196SixtyFiveThreeActualCut" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenSevenSmallFifthActual
    `W20ScalarT240.Terminal65SeventeenSevenSmallFifth.actual_cut)
private abbrev actual_cut := p196SixtyFiveThreeActualCut

elab "p196SixtyFiveThreeTakeValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenSevenSmallFifthActual
    `W20ScalarT240.Terminal65SeventeenSevenSmallFifth.take_value)
private abbrev take_value := p196SixtyFiveThreeTakeValue

elab "p196SixtyFiveThreeGetDBound" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenSevenSmallFifthActual
    `W20ScalarT240.Terminal65SeventeenSevenSmallFifth.getD_bound)
private abbrev getD_bound := p196SixtyFiveThreeGetDBound

elab "p196SixtyFiveThreeImageValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenSevenSmallFifthActual
    `W20ScalarT240.Terminal65SeventeenSevenSmallFifth.image_value)
private abbrev image_value := p196SixtyFiveThreeImageValue

elab "p196SixtyFiveThreeExtendFive" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenSevenSmallFifthActual
    `W20ScalarT240.Terminal65SeventeenSevenSmallFifth.extend_five)
private abbrev extend_five := p196SixtyFiveThreeExtendFive

elab "p196SixtyFiveThreeExtendOne" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal57FiveFifteenFourteenNextActual
    `W20ScalarT240.Terminal57FiveFifteenFourteenNext.extend_one)
private abbrev extend_one := p196SixtyFiveThreeExtendOne

theorem caps_phase66_seven_two_eleven_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw : 6≤width) (x : Nat) (hx : x=2 ∨ x=11)
    (entry66 : (Q rows base 66).take 5=[11,15,15,7,x])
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
  have raw66 : (Q rows base 66).take 6=[11,15,15,7,x,u] :=
    extend_five width rows hc base hb 66 (by decide) hw _ entry66
  have raw67 : (Q rows base 67).take 6=[11,8,12,13,9,v] :=
    extend_five width rows hc base hb 67 (by decide) hw _ entry67
  have raw68 : (Q rows base 68).take 6=[3,18,5,8,0,w] :=
    extend_five width rows hc base hb 68 (by decide) hw _ entry68
  obtain ⟨f,fcut,out66⟩ := actual_forward width rows hc base hb
    66 (by decide) 6 (by decide) hw 6 (by decide)
  change (Q rows base 67).take 6=
    (step 66 ((Q rows base 66).take 6) f.val).take 6 at out66
  have vb : v≤12 := by
    have image := image_value _ _ 6 5 (by decide) out66
    rcases hx with two | eleven
    · rw [raw66,two,sixth67_two_image] at image
      change v=u%10+(2+(u+f.val)/10)%10 at image
      rw [image]
      have bound := middle_bound u f.val ub (Nat.le_of_lt_succ f.isLt)
      rw [bound.1]
      exact bound.2
    · rw [raw66,eleven,sixth67_eleven_image] at image
      change v=(u+1)%10+(11+(u+f.val)/10)%10 at image
      rw [image]
      exact Nat.le_trans
        (Terminal65SeventeenSevenEdgeFifth.middle_eleven_bound
          u f.val ub (Nat.le_of_lt_succ f.isLt)) (by decide : 11≤12)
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

theorem profile_three_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (w : Fin 19) (e : Fin 2) (x : Fin 19) (a b c d : Fin 2)
    (later : Terminal65SeventeenTwoThreeFuture.LateProfile
      width rows base (1 : Fin 2) w e x a b c d) : False := by
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤6) hw
  have selection := later.late69.selected
  change Terminal65SeventeenTwoThreeFuture.FinalPort 1 x.val a.val _ at selection
  unfold Terminal65SeventeenTwoThreeFuture.FinalPort at selection
  rcases selection with impossible | selected
  · have bad := impossible.1
    omega
  · rcases selected.2.1 with eight | nine
    · have xEight : x.val=8 := eight.1
      have cut69 : H rows base 69 4=1 := later.late69.acut.symm.trans eight.2
      have q68eight : (Q rows base 68).take 5=[3,18,5,8,w.val] := later.prior.q68
      have value69 : (Q rows base 69).getD 3 0=
          w.val%10+(8+(w.val+e.val)/10)%10 := by
        have image := image_value _ _ 4 3 (by decide) later.prior.image69
        change (Q rows base 69).getD 3 0=
          (step 68 [3,18,5,8,w.val] e.val).getD 3 0 at image
        rw [fourth69_image] at image
        exact image
      have wZero : w.val=0 := fourth69_eight_inverse w.val e.val
        (Nat.le_of_lt_succ w.isLt) (Nat.le_of_lt_succ e.isLt)
        (value69.symm.trans (later.prior.xval.symm.trans xEight))
      have entry68 : (Q rows base 68).take 5=[3,18,5,8,0] := by
        simpa only [wZero] using q68eight
      obtain ⟨r,A,B,C,D,old⟩ := later.prior.prior65
      have rThree : r.val=3 := old.prior.trace.wval.trans
        (take_value _ _ 4 3 (by decide) later.prior.q65)
      have ports := Terminal65SeventeenTwoThreeFuture.clean_ports
        (1 : Fin 2) r.val A.val C.val _ rThree old.selected
      have rEq : r=(3 : Fin 19) := Fin.ext rThree
      have aEq : A=(0 : Fin 2) := Fin.ext ports.1
      have fixed := first_rows B
      have entry66four : (Q rows base 66).take 4=[11,15,15,7] :=
        old.prior.trace.q66.trans (by simpa only [rEq,aEq] using fixed.1)
      have entry67four : (Q rows base 67).take 4=[11,8,12,13] :=
        old.prior.trace.q67.trans (by simpa only [rEq,aEq] using fixed.2)
      obtain ⟨v,vval,raw67⟩ := extend_one width rows hc (base+67)
        (phase_lt base 67 hb (by decide)) 4 hw5 _ entry67four
      have q67five : (Q rows base 67).take 5=[11,8,12,13,v.val] := raw67
      obtain ⟨G,Gcut,out67⟩ := actual_forward width rows hc base hb
        67 (by decide) 5 (by decide) hw5 5 (by decide)
      change (Q rows base 68).take 5=
        (step 67 ((Q rows base 67).take 5) G.val).take 5 at out67
      have value68 : (Q rows base 68).getD 4 0=
          (v.val+1)%10+(v.val+G.val)%10 := by
        have image := image_value _ _ 5 4 (by decide) out67
        rw [q67five,fifth68_image] at image
        exact image
      have targetZero : (Q rows base 68).getD 4 0=0 :=
        take_value _ _ 5 4 (by decide) entry68
      have middle := fifth68_zero_inverse v.val G.val
        (Nat.le_of_lt_succ v.isLt) (Nat.le_of_lt_succ G.isLt)
        (value68.symm.trans targetZero)
      have entry67 : (Q rows base 67).take 5=[11,8,12,13,9] := by
        simpa only [middle.1] using q67five
      obtain ⟨u,uval,raw66⟩ := extend_one width rows hc (base+66)
        (phase_lt base 66 hb (by decide)) 4 hw5 _ entry66four
      have entry66 : (Q rows base 66).take 5=[11,15,15,7,u.val] := raw66
      obtain ⟨F,Fcut,out66⟩ := actual_forward width rows hc base hb
        66 (by decide) 5 (by decide) hw5 5 (by decide)
      change (Q rows base 67).take 5=
        (step 66 ((Q rows base 66).take 5) F.val).take 5 at out66
      have value67 : (Q rows base 67).getD 4 0=
          u.val%10+(7+(u.val+F.val)/10)%10 := by
        have image := image_value _ _ 5 4 (by decide) out66
        rw [entry66,fifth67_image] at image
        exact image
      have targetNine : (Q rows base 67).getD 4 0=9 :=
        take_value _ _ 5 4 (by decide) entry67
      have sourceCases := fifth67_nine_inverse u.val F.val
        (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ F.isLt)
        (value67.symm.trans targetNine)
      exact caps_phase66_seven_two_eleven_excluded width rows hc base hb hw
        u.val sourceCases entry66 entry67 entry68
        (Gcut.symm.trans middle.2) cut69
    · have entry69 : (Q rows base 69).take 4=[12,14,13,9] := by
        simpa only [nine.1] using later.prior.q69
      obtain ⟨v,A,B,C,D,profile⟩ :=
        Terminal69FourteenThirteenNineFifth.caps_phase69_fourteen_thirteen_nine_refined_profile
          width rows hc base hb entry69
      exact Terminal73TwelveEightTailClosed.caps_phase73_twelve_excluded
        width rows hc base hb profile.q73three

theorem caps_phase65_seventeen_seventeen_three_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (entry : (Q rows base 65).take 4=[5,17,17,3]) : False := by
  obtain ⟨w,e,x,a,b,c,d,later⟩ :=
    Terminal65SeventeenTwoThreeFuture.caps_phase65_seventeen_two_three_late_profile
      width rows hc base hb (1 : Fin 2) entry
  exact profile_three_excluded width rows hc base hb hw w e x a b c d later

#print axioms caps_phase66_seven_two_eleven_excluded
#print axioms profile_three_excluded
#print axioms caps_phase65_seventeen_seventeen_three_excluded
end W20ScalarT240.Terminal65SeventeenThreeClosed
