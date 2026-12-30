import Lean
import P196.W20ScalarT240.Tail
import P196.W20ScalarT240.Terminal69FourteenThirteenNineThreeClosedAlgebra
import P196.W20ScalarT240.Terminal69FourteenThirteenNineNextActual
import P196.W20ScalarT240.Terminal73TwelveEightFifthActual

namespace W20ScalarT240.Terminal69FourteenThirteenNineThreeClosed
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

private abbrev actual_edge := p196TwelvePortsEdge
private abbrev take_value := p196TwelvePortsValue
private abbrev take_succ_getD := p196TwelvePortsTakeSucc
private abbrev actual_cut := p196TwelvePortsCut

theorem profile_three_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (v0 : Fin 10) (a b c d : Fin 2)
    (prior : Terminal69FourteenThirteenNineNext.ActualProfile width rows base v0 a b c d)
    (entry : (Q rows base 69).take 5=[12,14,13,9,3])
    (fifth73 : (Q rows base 73).getD 4 0∈[9,14]) : False := by
  have fifth69 : (Q rows base 69).getD 4 0=3 :=
    take_value _ _ 5 4 (by decide) entry
  have vThree : v0.val=3 := prior.prior.prior.vval.trans fifth69
  have selected := prior.selected
  unfold Terminal69FourteenThirteenNineNext.Selected at selected
  have aZero : a.val=0 := by omega
  have cZero : c.val=0 := by omega
  have vfix : v0=(3 : Fin 10) := Fin.ext vThree
  have afix : a=(0 : Fin 2) := Fin.ext aZero
  have cfix : c=(0 : Fin 2) := Fin.ext cZero
  have q70 : (Q rows base 70).take 5=[5,10,7,9,7] := by
    have image := prior.prior.prior.q70
    rw [vfix,afix] at image
    exact image.trans row70_three
  have q71 : (Q rows base 71).take 5=[13,6,8,16,16] := by
    have image := prior.prior.prior.q71
    rw [vfix,afix] at image
    exact image.trans (row71_three b)
  have q72 : (Q rows base 72).take 5=[7,13,17,13,13] := by
    have image := prior.prior.prior.q72
    rw [vfix,afix,cfix] at image
    exact image.trans (row72_three b)
  have cut71zero : H rows base 71 5=0 := prior.prior.prior.ccut.symm.trans cZero
  have hw5 := prior.prior.prior.width_five
  have choice : (Q rows base 73).getD 4 0=9 ∨ (Q rows base 73).getD 4 0=14 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using fifth73
  have hw6 : 6≤width := by
    by_cases enough : 6≤width
    · exact enough
    · have fixed : width=5 := by omega
      have tail := caps_scalar_tail width rows hc (base+73) (by omega)
      rw [fixed] at tail
      change (Q rows base 73).getD 4 0=scalar (base+73) at tail
      rcases hb with rfl | rfl | rfl
      · change (Q rows 0 73).getD 4 0=16 at tail
        omega
      · change (Q rows 80 73).getD 4 0=10 at tail
        omega
      · change (Q rows 160 73).getD 4 0=4 at tail
        omega
  have ports70 := edge_ports width (base+70) _ _
    (actual_edge width rows hc (base+70) (by omega))
  have ports71 := edge_ports width (base+71) _ _
    (actual_edge width rows hc (base+71) (by omega))
  have ports72 := edge_ports width (base+72) _ _
    (actual_edge width rows hc (base+72) (by omega))
  let u := (Q rows base 70).getD 5 0
  let v := (Q rows base 71).getD 5 0
  let w := (Q rows base 72).getD 5 0
  let z := (Q rows base 73).getD 4 0
  have q70six : (Q rows base 70).take 6=[5,10,7,9,7,u] := by
    have extension := take_succ_getD (Q rows base 70) 5 (by rw [ports70.1]; omega)
    rw [q70] at extension
    exact extension
  have q71six : (Q rows base 71).take 6=[13,6,8,16,16,v] := by
    have extension := take_succ_getD (Q rows base 71) 5 (by rw [ports71.1]; omega)
    rw [q71] at extension
    exact extension
  have q72six : (Q rows base 72).take 6=[7,13,17,13,13,w] := by
    have extension := take_succ_getD (Q rows base 72) 5 (by rw [ports72.1]; omega)
    rw [q72] at extension
    exact extension
  have ub : u≤18 := ports70.2.2.1 u
    (List.mem_of_mem_take (by rw [q70six]; simp))
  obtain ⟨f,fcut,out70⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 70 (by decide) (by decide) 6 (by decide) hw6 6 (by decide)
  have image71 : (Q rows base 71).take 6=
      (step 70 [5,10,7,9,7,u] f.val).take 6 := by
    simpa only [q70six] using out70
  have value71 : v=((step 70 [5,10,7,9,7,u] f.val).take 6).getD 5 0 :=
    take_value _ _ 6 5 (by decide) image71
  have lower71 : 7≤v := by
    rw [value71]
    exact shifted70_lower u f.val ub (Nat.le_of_lt_succ f.isLt)
  obtain ⟨g,gcut,out71⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 71 (by decide) (by decide) 6 (by decide) hw6 6 (by decide)
  have image72actual : (Q rows base 72).take 6=
      (step 71 [13,6,8,16,16,v] g.val).take 6 := by
    simpa only [q71six] using out71
  have wImage : w=(v+1)%10+(v+g.val)%10 :=
    (take_value _ _ 6 5 (by decide) image72actual).trans (image72 v g.val)
  have recurrence := actual_cut width rows hc (base+71) (by omega) 5 hw6 _ q71six g gcut
  change H rows base 71 5=(v+g.val)/10 at recurrence
  have sourceZero : (v+g.val)/10=0 := recurrence.symm.trans cut71zero
  obtain ⟨h,hcut,out72⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 72 (by decide) (by decide) 6 (by decide) hw6 5 (by decide)
  have image73actual : (Q rows base 73).take 5=
      (step 72 [7,13,17,13,13,w] h.val).take 5 := by
    simpa only [q72six] using out72
  have zImage : z=(w+1)%10+(13+(w+h.val)/10)%10 :=
    (take_value _ _ 5 4 (by decide) image73actual).trans (image73 w h.val)
  exact tail_excluded v g.val w h.val z lower71
    (Nat.le_of_lt_succ g.isLt) (Nat.le_of_lt_succ h.isLt)
    sourceZero wImage zImage choice

theorem caps_phase69_fourteen_thirteen_nine_three_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 69).take 5=[12,14,13,9,3]) : False := by
  have entryFour : (Q rows base 69).take 4=[12,14,13,9] := by
    simpa only [List.take_take] using congrArg (List.take 4) entry
  obtain ⟨v,a,b,c,d,prior⟩ :=
    Terminal69FourteenThirteenNineNext.caps_phase69_fourteen_thirteen_nine_next_profile
      width rows hc base hb entryFour
  have eight := Terminal73TwelveFourClosed.caps_phase73_twelve_eight_profile
    width rows hc base hb prior.prior.q73three
  obtain ⟨x,A,B,C,D,E,F,G,late⟩ :=
    Terminal73TwelveEightFifth.caps_phase73_twelve_eight_fifth_profile
      width rows hc base hb eight.q73
  have fifth73 : (Q rows base 73).getD 4 0∈[9,14] := by
    rw [←late.xval]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    exact late.xvalues
  exact profile_three_excluded width rows hc base hb v a b c d prior entry fifth73

structure ZeroProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ∃ v : Fin 10, ∃ a b c d : Fin 2,
    Terminal69FourteenThirteenNineNext.ActualProfile width rows base v a b c d
  late73 : ∃ x : Fin 19, ∃ a b c d e f g : Fin 2,
    Terminal73TwelveEightFifth.ActualProfile width rows base x a b c d e f g
  q69 : (Q rows base 69).take 5=[12,14,13,9,0]
  cut69_five : H rows base 69 5=1
  cut71_five : H rows base 71 5=1
  q73 : (Q rows base 73).take 4=[11,12,12,8]
  cut73_four : H rows base 73 4=1
  cut73_five : H rows base 73 5=1
  fifth73_values : (Q rows base 73).getD 4 0∈[9,14]

theorem caps_phase69_fourteen_thirteen_nine_zero_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 69).take 4=[12,14,13,9]) :
    ZeroProfile width rows base := by
  obtain ⟨v,a,b,c,d,prior⟩ :=
    Terminal69FourteenThirteenNineNext.caps_phase69_fourteen_thirteen_nine_next_profile
      width rows hc base hb entry
  have eight := Terminal73TwelveFourClosed.caps_phase73_twelve_eight_profile
    width rows hc base hb prior.prior.q73three
  obtain ⟨x,A,B,C,D,E,F,G,late⟩ :=
    Terminal73TwelveEightFifth.caps_phase73_twelve_eight_fifth_profile
      width rows hc base hb eight.q73
  have fifth73 : (Q rows base 73).getD 4 0∈[9,14] := by
    rw [←late.xval]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    exact late.xvalues
  have fourth73 : (Q rows base 73).getD 3 0=8 :=
    take_value _ _ 4 3 (by decide) eight.q73
  have selected : v.val=0 ∧ a.val=1 ∧ c.val=1 := by
    have alternatives := prior.selected
    unfold Terminal69FourteenThirteenNineNext.Selected at alternatives
    rcases alternatives with zero | two | three
    · exact ⟨zero.1,zero.2.1,zero.2.2.1⟩
    · have value := two.2.2.2.2
      omega
    · have entryThree : (Q rows base 69).take 5=[12,14,13,9,3] := by
        simpa only [three.1] using prior.prior.prior.q69
      exact False.elim
        (profile_three_excluded width rows hc base hb v a b c d prior entryThree fifth73)
  have q69 : (Q rows base 69).take 5=[12,14,13,9,0] := by
    simpa only [selected.1] using prior.prior.prior.q69
  exact {
    prior := ⟨v,a,b,c,d,prior⟩
    late73 := ⟨x,A,B,C,D,E,F,G,late⟩
    q69 := q69
    cut69_five := prior.prior.prior.acut.symm.trans selected.2.1
    cut71_five := prior.prior.prior.ccut.symm.trans selected.2.2
    q73 := eight.q73
    cut73_four := eight.cut73_four
    cut73_five := late.cut73_five
    fifth73_values := fifth73 }

#print axioms profile_three_excluded
#print axioms caps_phase69_fourteen_thirteen_nine_three_excluded
#print axioms caps_phase69_fourteen_thirteen_nine_zero_profile
end W20ScalarT240.Terminal69FourteenThirteenNineThreeClosed
