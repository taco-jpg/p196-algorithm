import Lean
import P196.W20ScalarT240.Tail
import P196.W20ScalarT240.Terminal61EightElevenFifteenThreeEighteenClosedAlgebra
import P196.W20ScalarT240.Terminal61EightElevenFifteenSevenRefinedActual
import P196.W20ScalarT240.Terminal69FourteenThirteenNineFifthActual

namespace W20ScalarT240.Terminal61EightElevenFifteenThreeEighteenClosed
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

private abbrev actual_edge := p196ThirteenSevenLateEdge
private abbrev take_value := p196ThirteenSevenLateValue
private abbrev take_succ_getD := p196ThirteenSevenLateTakeSucc
private abbrev actual_cut := p196ThirteenSevenLateCut

private theorem small_le_three (n : Nat) (h : n∈[0,1,2,3]) : n≤3 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  omega

theorem profile_three_eighteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (prior : Terminal61EightElevenFifteenSevenRefined.ActualProfile width rows base)
    (entry65 : (Q rows base 65).take 5=[5,13,7,3,18]) : False := by
  have entryFour : (Q rows base 65).take 4=[5,13,7,3] := by
    simpa only [List.take_take] using congrArg (List.take 4) entry65
  obtain ⟨u64,k64,incoming⟩ := prior.prior.three_incoming entryFour
  have fifth65 : (Q rows base 65).getD 4 0=18 :=
    take_value _ _ 5 4 (by decide) entry65
  have u64eight : u64.val=8 := by
    have image := incoming.fifth65_image
    have upper := incoming.upper64
    rw [fifth65] at image
    omega
  have q64six : (Q rows base 64).take 6=[15,9,3,13,9,8] := by
    simpa only [u64eight] using incoming.q64six
  obtain ⟨m,p,A,B,C,D,x,old⟩ := prior.prior.future65
  have image66 : (Q rows base 66).take 5=row66five A := by
    simpa only [entry65,row66five] using old.prior.image66
  have image67 : (Q rows base 67).take 5=row67five A B := by
    simpa only [image66,row67five] using old.prior.image67
  have image68 : (Q rows base 68).take 5=row68five A B C := by
    simpa only [image67,row68five] using old.prior.image68
  have image69 : (Q rows base 69).take 4=row69four A B C D := by
    simpa only [image68,row69four] using old.prior.image69
  have possible69 : row69four A B C D=[12,14,13,8] ∨
      row69four A B C D=[12,14,13,9] := by
    rcases prior.selected.2.1 with eight | nine
    · exact Or.inl (image69.symm.trans eight.1)
    · exact Or.inr (image69.symm.trans nine.1)
  have ports := old_certificate A B C D possible69
  rcases ports with ⟨azero,cone,_row66,_row67,_row68,nine⟩
  have cut65zero : H rows base 65 5=0 := old.prior.acut.symm.trans azero
  have cut67one : H rows base 67 5=1 := old.prior.ccut.symm.trans cone
  have entry69 : (Q rows base 69).take 4=[12,14,13,9] := image69.trans nine
  have upper69 : (Q rows base 69).getD 4 0≤3 :=
    small_le_three _
      (Terminal69FourteenThirteenNineFifth.caps_phase69_fourteen_thirteen_nine_fifths
        width rows hc base hb entry69)
  have hw6 := incoming.width_six
  have ports65 := edge_ports width (base+65) _ _
    (actual_edge width rows hc (base+65) (by omega))
  let y := (Q rows base 65).getD 5 0
  have q65six : (Q rows base 65).take 6=[5,13,7,3,18,y] := by
    have extension := take_succ_getD (Q rows base 65) 5 (by rw [ports65.1]; omega)
    rw [entry65] at extension
    exact extension
  obtain ⟨a,acut,out65⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 65 (by decide) (by decide) 6 (by decide) hw6 6 (by decide)
  have cut65 := actual_cut width rows hc (base+65) (by omega) 5 hw6 _ q65six a acut
  change H rows base 65 5=(y+a.val)/10 at cut65
  have source : (y+a.val)/10=0 := cut65.symm.trans cut65zero
  have upper : y≤9 := by omega
  have hw7 : 7≤width := by
    by_cases h : 7≤width
    · exact h
    · have hwidth : width=6 := by omega
      have tail64 := caps_scalar_tail width rows hc (base+64) (by omega)
      have value64 : (Q rows base 64).getD 5 0=8 :=
        take_value _ _ 6 5 (by decide) q64six
      have scalar64Eight : scalar (base+64)=8 := by
        rw [hwidth] at tail64
        change (Q rows base 64).getD 5 0=scalar (base+64) at tail64
        exact tail64.symm.trans value64
      have tail65 := caps_scalar_tail width rows hc (base+65) (by omega)
      have scalar65Upper : scalar (base+65)≤9 := by
        rw [hwidth] at tail65
        change y=scalar (base+65) at tail65
        rw [←tail65]
        exact upper
      rcases hb with rfl | rfl | rfl
      · change (2 : Nat)=8 at scalar64Eight
        omega
      · change (16 : Nat)≤9 at scalar65Upper
        omega
      · change (14 : Nat)=8 at scalar64Eight
        omega
  have ports64 := edge_ports width (base+64) _ _
    (actual_edge width rows hc (base+64) (by omega))
  let s := (Q rows base 64).getD 6 0
  have q64seven : (Q rows base 64).take 7=[15,9,3,13,9,8,s] := by
    have extension := take_succ_getD (Q rows base 64) 6 (by rw [ports64.1]; omega)
    rw [q64six] at extension
    exact extension
  have sb : s≤18 := ports64.2.2.1 s
    (List.mem_of_mem_take (by rw [q64seven]; simp))
  obtain ⟨eta,etaCut,out64⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 64 (by decide) (by decide) 7 (by decide) hw7 6 (by decide)
  have image65 : (Q rows base 65).take 6=
      (step 64 [15,9,3,13,9,8,s] eta.val).take 6 := by
    simpa only [q64seven] using out64
  have yvalue : y=((step 64 [15,9,3,13,9,8,s] eta.val).take 6).getD 5 0 :=
    take_value _ _ 6 5 (by decide) image65
  have lower : 8≤y := by
    rw [yvalue]
    exact moving64_lower s eta.val sb (Nat.le_of_lt_succ eta.isLt)
  let u : Fin 2 := ⟨y-8,by omega⟩
  have yfix : y=8+u.val := by dsimp [u]; omega
  have q65model : (Q rows base 65).take 6=[5,13,7,3,18,8+u.val] := by
    simpa only [yfix] using q65six
  have q66 : (Q rows base 66).take 6=row66six u a := by
    simpa only [q65model,row66six] using out65
  obtain ⟨b,bcut,out66⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 66 (by decide) (by decide) 6 (by decide) hw6 6 (by decide)
  have q67 : (Q rows base 67).take 6=row67six u a b := by
    simpa only [q66,row67six] using out66
  obtain ⟨c,ccut,out67⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 67 (by decide) (by decide) 6 (by decide) hw6 6 (by decide)
  have q68 : (Q rows base 68).take 6=row68six u a b c := by
    simpa only [q67,row68six] using out67
  obtain ⟨d,dcut,out68⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 68 (by decide) (by decide) 6 (by decide) hw6 5 (by decide)
  have q69 : (Q rows base 69).take 5=row69five u a b c d := by
    simpa only [q68,row69five] using out68
  have cut67 := actual_cut width rows hc (base+67) (by omega) 5 hw6
    (row67six u a b) q67 c ccut
  have middle : ((row67six u a b).getD 5 0+c.val)/10=1 :=
    cut67.symm.trans cut67one
  have sourceModel : (8+u.val+a.val)/10=0 := by
    simpa only [yfix] using source
  have value69 : (Q rows base 69).getD 4 0=(row69five u a b c d).getD 4 0 :=
    take_value _ _ 5 4 (by decide) q69
  have target : (row69five u a b c d).getD 4 0≤3 := by
    rw [←value69]
    exact upper69
  have nextPort := next_certificate u a b c d ⟨sourceModel,middle,target⟩
  have yEight : y=8 := by
    simpa only [nextPort.1,Nat.add_zero] using yfix
  have sZero : s=0 := moving64_zero_preimage s eta.val sb
    (Nat.le_of_lt_succ eta.isLt) (yvalue.symm.trans yEight)
  obtain ⟨x61,A61,B62,C63,D64,E65,original⟩ := prior.prior.prior
  have model65 : Terminal61EightElevenFifteen.row65 x61.val A61 B62 C63 D64=
      [5,13,7,3] := original.prior.q65.symm.trans entryFour
  have earlier := source63_port x61.val A61 B62 C63 D64 E65
    original.prior.selected model65
  have q63five : (Q rows base 63).take 5=[7,14,11,6,4] :=
    original.prior.q63.trans earlier.2
  have cut63five : H rows base 63 5=1 := original.prior.ccut.symm.trans earlier.1
  have ports63 := edge_ports width (base+63) _ _
    (actual_edge width rows hc (base+63) (by omega))
  let t := (Q rows base 63).getD 5 0
  have q63six : (Q rows base 63).take 6=[7,14,11,6,4,t] := by
    have extension := take_succ_getD (Q rows base 63) 5 (by rw [ports63.1]; omega)
    rw [q63five] at extension
    exact extension
  have tb : t≤18 := ports63.2.2.1 t
    (List.mem_of_mem_take (by rw [q63six]; simp))
  obtain ⟨k63,k63Cut,out63⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 63 (by decide) (by decide) 6 (by decide) hw6 6 (by decide)
  have cut63 := actual_cut width rows hc (base+63) (by omega) 5 hw6 _ q63six k63 k63Cut
  change H rows base 63 5=(t+k63.val)/10 at cut63
  have source63 : (t+k63.val)/10=1 := cut63.symm.trans cut63five
  have image64 : (Q rows base 64).take 6=
      (step 63 [7,14,11,6,4,t] k63.val).take 6 := by
    simpa only [q63six] using out63
  have value64 : (Q rows base 64).getD 5 0=
      ((step 63 [7,14,11,6,4,t] k63.val).take 6).getD 5 0 :=
    take_value _ _ 6 5 (by decide) image64
  have actualEight : (Q rows base 64).getD 5 0=8 :=
    take_value _ _ 6 5 (by decide) q64six
  have inverse := source63_sixth t k63.val tb (Nat.le_of_lt_succ k63.isLt)
    source63 (value64.symm.trans actualEight)
  have q63fixed : (Q rows base 63).take 6=[7,14,11,6,4,14] := by
    simpa only [inverse.1] using q63six
  have cut63six : H rows base 63 6=0 := k63Cut.symm.trans inverse.2
  let r := (Q rows base 63).getD 6 0
  have q63seven : (Q rows base 63).take 7=[7,14,11,6,4,14,r] := by
    have extension := take_succ_getD (Q rows base 63) 6 (by rw [ports63.1]; omega)
    rw [q63fixed] at extension
    exact extension
  obtain ⟨j,jCut,out63seven⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 63 (by decide) (by decide) 7 (by decide) hw7 7 (by decide)
  have cut63next := actual_cut width rows hc (base+63) (by omega) 6 hw7
    _ q63seven j jCut
  change H rows base 63 6=(r+j.val)/10 at cut63next
  have nextZero : (r+j.val)/10=0 := cut63next.symm.trans cut63six
  have image64seven : (Q rows base 64).take 7=
      (step 63 [7,14,11,6,4,14,r] j.val).take 7 := by
    simpa only [q63seven] using out63seven
  have value64seven : s=((step 63 [7,14,11,6,4,14,r] j.val).take 7).getD 6 0 :=
    take_value _ _ 7 6 (by decide) image64seven
  have positive : 1≤s := by
    rw [value64seven]
    exact source63_seventh_positive r j.val nextZero
  have impossible : 1≤(0 : Nat) := by
    simpa only [sZero] using positive
  exact (by decide : ¬1≤(0 : Nat)) impossible

theorem caps_phase57_thirteen_eleven_three_eighteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11)
    (entry65 : (Q rows base 65).take 5=[5,13,7,3,18]) : False := by
  have hseven : (Q rows base 65).getD 2 0=7 :=
    take_value _ _ 5 2 (by decide) entry65
  have prior :=
    Terminal61EightElevenFifteenSevenRefined.caps_phase57_thirteen_eleven_seven_refined_profile
      width rows hc base hb hfive hthirteen heleven hseven
  exact profile_three_eighteen_excluded width rows hc base hb prior entry65

#print axioms profile_three_eighteen_excluded
#print axioms caps_phase57_thirteen_eleven_three_eighteen_excluded
end W20ScalarT240.Terminal61EightElevenFifteenThreeEighteenClosed
