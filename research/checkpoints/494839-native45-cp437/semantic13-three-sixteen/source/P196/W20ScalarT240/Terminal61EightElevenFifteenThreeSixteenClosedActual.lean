import Lean
import P196.W20ScalarT240.Tail
import P196.W20ScalarT240.Terminal61EightElevenFifteenThreeSixteenClosedAlgebra
import P196.W20ScalarT240.Terminal61EightElevenFifteenSevenRefinedActual
import P196.W20ScalarT240.Terminal69FourteenThirteenNineFifthActual

namespace W20ScalarT240.Terminal61EightElevenFifteenThreeSixteenClosed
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

theorem profile_three_sixteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (prior : Terminal61EightElevenFifteenSevenRefined.ActualProfile width rows base)
    (entry65 : (Q rows base 65).take 5=[5,13,7,3,16]) : False := by
  have entryFour : (Q rows base 65).take 4=[5,13,7,3] := by
    simpa only [List.take_take] using congrArg (List.take 4) entry65
  obtain ⟨u64,k64,incoming⟩ := prior.prior.three_incoming entryFour
  have fifth65 : (Q rows base 65).getD 4 0=16 :=
    take_value _ _ 5 4 (by decide) entry65
  have u64six : u64.val=6 := by
    have image := incoming.fifth65_image
    have upper := incoming.upper64
    rw [fifth65] at image
    omega
  have q64six : (Q rows base 64).take 6=[15,9,3,13,9,6] := by
    simpa only [u64six] using incoming.q64six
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
  rcases ports with ⟨azero,czero,_row66,_row67,_row68,nine⟩
  have cut65zero : H rows base 65 5=0 := old.prior.acut.symm.trans azero
  have cut67zero : H rows base 67 5=0 := old.prior.ccut.symm.trans czero
  have entry69 : (Q rows base 69).take 4=[12,14,13,9] := image69.trans nine
  have hw6 := incoming.width_six
  have hw7 : 7≤width := by
    by_cases h : 7≤width
    · exact h
    · have hwidth : width=6 := by omega
      have tail := caps_scalar_tail width rows hc (base+64) (by omega)
      have value : (Q rows base 64).getD 5 0=6 :=
        take_value _ _ 6 5 (by decide) q64six
      have scalarSix : scalar (base+64)=6 := by
        rw [hwidth] at tail
        change (Q rows base 64).getD 5 0=scalar (base+64) at tail
        exact tail.symm.trans value
      exact False.elim ((scalar64_ne_six base hb) scalarSix)
  have ports64 := edge_ports width (base+64) _ _
    (actual_edge width rows hc (base+64) (by omega))
  let s := (Q rows base 64).getD 6 0
  have q64seven : (Q rows base 64).take 7=[15,9,3,13,9,6,s] := by
    have extension := take_succ_getD (Q rows base 64) 6 (by rw [ports64.1]; omega)
    rw [q64six] at extension
    exact extension
  have sb : s≤18 := ports64.2.2.1 s
    (List.mem_of_mem_take (by rw [q64seven]; simp))
  obtain ⟨eta,etaCut,out64⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 64 (by decide) (by decide) 7 (by decide) hw7 6 (by decide)
  have image65 : (Q rows base 65).take 6=
      (step 64 [15,9,3,13,9,6,s] eta.val).take 6 := by
    simpa only [q64seven] using out64
  let y := (Q rows base 65).getD 5 0
  have yvalue : y=((step 64 [15,9,3,13,9,6,s] eta.val).take 6).getD 5 0 :=
    take_value _ _ 6 5 (by decide) image65
  have lower : 6≤y := by
    rw [yvalue]
    exact moving64_lower s eta.val sb (Nat.le_of_lt_succ eta.isLt)
  have ports65 := edge_ports width (base+65) _ _
    (actual_edge width rows hc (base+65) (by omega))
  have q65six : (Q rows base 65).take 6=[5,13,7,3,16,y] := by
    have extension := take_succ_getD (Q rows base 65) 5 (by rw [ports65.1]; omega)
    rw [entry65] at extension
    exact extension
  obtain ⟨a,acut,out65⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 65 (by decide) (by decide) 6 (by decide) hw6 6 (by decide)
  have cut65 := actual_cut width rows hc (base+65) (by omega) 5 hw6 _ q65six a acut
  change H rows base 65 5=(y+a.val)/10 at cut65
  have source : (y+a.val)/10=0 := cut65.symm.trans cut65zero
  have upper : y≤9 := by omega
  let u : Fin 4 := ⟨y-6,by omega⟩
  have yfix : y=6+u.val := by dsimp [u]; omega
  have q65model : (Q rows base 65).take 6=[5,13,7,3,16,6+u.val] := by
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
  have middle : ((row67six u a b).getD 5 0+c.val)/10=0 :=
    cut67.symm.trans cut67zero
  have sourceModel : (6+u.val+a.val)/10=0 := by
    simpa only [yfix] using source
  have nextLower := next_certificate u a b c d ⟨sourceModel,middle⟩
  have value69 : (Q rows base 69).getD 4 0=(row69five u a b c d).getD 4 0 :=
    take_value _ _ 5 4 (by decide) q69
  have lower69 : 6≤(Q rows base 69).getD 4 0 := by
    rw [value69]
    exact nextLower
  have upper69 : (Q rows base 69).getD 4 0≤3 :=
    small_le_three _
      (Terminal69FourteenThirteenNineFifth.caps_phase69_fourteen_thirteen_nine_fifths
        width rows hc base hb entry69)
  exact (Nat.not_le_of_gt (by decide : 3<6)) (Nat.le_trans lower69 upper69)

theorem caps_phase57_thirteen_eleven_three_sixteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11)
    (entry65 : (Q rows base 65).take 5=[5,13,7,3,16]) : False := by
  have hseven : (Q rows base 65).getD 2 0=7 :=
    take_value _ _ 5 2 (by decide) entry65
  have prior :=
    Terminal61EightElevenFifteenSevenRefined.caps_phase57_thirteen_eleven_seven_refined_profile
      width rows hc base hb hfive hthirteen heleven hseven
  exact profile_three_sixteen_excluded width rows hc base hb prior entry65

#print axioms profile_three_sixteen_excluded
#print axioms caps_phase57_thirteen_eleven_three_sixteen_excluded
end W20ScalarT240.Terminal61EightElevenFifteenThreeSixteenClosed
