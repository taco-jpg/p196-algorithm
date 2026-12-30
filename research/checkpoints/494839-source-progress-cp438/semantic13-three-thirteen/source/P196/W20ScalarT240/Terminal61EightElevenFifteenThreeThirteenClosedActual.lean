import Lean
import P196.W20ScalarT240.Terminal61EightElevenFifteenThreeThirteenClosedAlgebra
import P196.W20ScalarT240.Terminal61EightElevenFifteenSevenRefinedActual
import P196.W20ScalarT240.ShiftedColumnTrap

namespace W20ScalarT240.Terminal61EightElevenFifteenThreeThirteenClosed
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

theorem caps_phase62_one_nine_high_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry62 : (Q rows base 62).take 6=[15,17,3,12,1,9])
    (cut62 : H rows base 62 6=1) (cut63 : H rows base 63 6=1) : False := by
  have before : base+62-1=base+61 := by omega
  have next61 : (base+61+1)%240=base+62 := by omega
  have next62 : (base+62+1)%240=base+63 := by omega
  have edge61 := actual_edge width rows hc (base+61) (by omega)
  have edge62 := actual_edge width rows hc (base+62) (by omega)
  rw [next61] at edge61
  rw [next62] at edge62
  have ports62 := edge_ports width (base+62) _ _ edge62
  have hw6 : 6≤width := by
    have length := congrArg List.length entry62
    rw [List.length_take] at length
    change min 6 (Q rows base 62).length=6 at length
    rw [ports62.1] at length
    omega
  have lowBound : leftLow (base+62) (cut (base+62))≤1 := by
    simpa only [lowCarryAt_zero] using ports62.2.2.2.1 0
  have low62 : lowCarryAt (Q rows base 62)
      (leftLow (base+62) (cut (base+62))) 6=0 := by
    change (norm ((Q rows base 62).take 6)
      (leftLow (base+62) (cut (base+62)))).2=0
    rw [entry62]
    exact low62_six _ lowBound
  have index5 : 5<(Q rows base 62).length := by
    rw [ports62.1]
    exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6
  have value5 : (Q rows base 62).getD 5 0=9 :=
    take_value _ _ 6 5 (by decide) entry62
  have previous : highDigitAt (Q rows base 62) (scalarCarry (base+62)) (6-1)=0 := by
    change highDigitAt (Q rows base 62) (scalarCarry (base+62)) 5=0
    rw [highDigitAt_eq _ _ 5 index5,value5]
    change (9+H rows base 62 6)%10=0
    rw [cut62]
  have edgeA : edgeB width (base+62-1) (Q rows base 61) (Q rows base 62)=true := by
    simpa only [before] using edge61
  have clockA : clock (base+62-1)=0 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advanceA : advance (base+62-1)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have clockB : clock (base+62)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advanceB : advance (base+62)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have target : highCarryAt (Q rows base 63)
      (scalarCarry ((base+62+1)%240)) 6=1 := by
    simpa only [next62] using cut63
  exact ShiftedColumnTrap.shifted_no_trap width (base+62)
    (Q rows base 61) (Q rows base 62) (Q rows base 63)
    edgeA edge62 clockA advanceA clockB advanceB 6 (by decide)
    hw6 low62 cut62 target previous

theorem profile_three_thirteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (prior : Terminal61EightElevenFifteenSevenRefined.ActualProfile width rows base)
    (entry65 : (Q rows base 65).take 5=[5,13,7,3,13]) : False := by
  have entryFour : (Q rows base 65).take 4=[5,13,7,3] := by
    simpa only [List.take_take] using congrArg (List.take 4) entry65
  obtain ⟨u64,k64,incoming⟩ := prior.prior.three_incoming entryFour
  have fifth65 : (Q rows base 65).getD 4 0=13 :=
    take_value _ _ 5 4 (by decide) entry65
  have u64three : u64.val=3 := by
    have image := incoming.fifth65_image
    have upper := incoming.upper64
    rw [fifth65] at image
    omega
  have actualThree : (Q rows base 64).getD 5 0=3 :=
    incoming.uval.symm.trans u64three
  have hw6 := incoming.width_six
  obtain ⟨x61,A61,B62,C63,D64,E65,original⟩ := prior.prior.prior
  have model65 : Terminal61EightElevenFifteen.row65 x61.val A61 B62 C63 D64=
      [5,13,7,3] := original.prior.q65.symm.trans entryFour
  have earlier63 := Terminal61EightElevenFifteenThreeEighteenClosed.source63_port
    x61.val A61 B62 C63 D64 E65 original.prior.selected model65
  have q63five : (Q rows base 63).take 5=[7,14,11,6,4] :=
    original.prior.q63.trans earlier63.2
  have cut63five : H rows base 63 5=1 :=
    original.prior.ccut.symm.trans earlier63.1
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
  have inverse63 := source63_preimage t k63.val tb (Nat.le_of_lt_succ k63.isLt)
    source63 (value64.symm.trans actualThree)
  have actualEleven : (Q rows base 63).getD 5 0=11 := inverse63.1
  have cut63six : H rows base 63 6=1 := k63Cut.symm.trans inverse63.2
  have earlier62 := source62_port x61.val A61 B62 C63 D64 E65
    original.prior.selected model65
  have source62 : ∃ z : Nat, (z=1 ∨ z=10) ∧
      (Q rows base 62).take 5=[15,17,3,12,z] := by
    rcases earlier62 with one | ten
    · exact ⟨1,Or.inl rfl,original.prior.q62.trans one⟩
    · exact ⟨10,Or.inr rfl,original.prior.q62.trans ten⟩
  obtain ⟨z,zcase,q62five⟩ := source62
  have ports62 := edge_ports width (base+62) _ _
    (actual_edge width rows hc (base+62) (by omega))
  let u := (Q rows base 62).getD 5 0
  have q62six : (Q rows base 62).take 6=[15,17,3,12,z,u] := by
    have extension := take_succ_getD (Q rows base 62) 5 (by rw [ports62.1]; omega)
    rw [q62five] at extension
    exact extension
  have ub : u≤18 := ports62.2.2.1 u
    (List.mem_of_mem_take (by rw [q62six]; simp))
  obtain ⟨k62,k62Cut,out62⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 62 (by decide) (by decide) 6 (by decide) hw6 6 (by decide)
  have image63 : (Q rows base 63).take 6=
      (step 62 [15,17,3,12,z,u] k62.val).take 6 := by
    simpa only [q62six] using out62
  have value63 : (Q rows base 63).getD 5 0=
      ((step 62 [15,17,3,12,z,u] k62.val).take 6).getD 5 0 :=
    take_value _ _ 6 5 (by decide) image63
  have outputEleven : ((step 62 [15,17,3,12,z,u] k62.val).take 6).getD 5 0=11 :=
    value63.symm.trans actualEleven
  rcases zcase with rfl | rfl
  · have inverse62 := shifted62_one_preimage u k62.val ub
      (Nat.le_of_lt_succ k62.isLt) outputEleven
    have fixed62 : (Q rows base 62).take 6=[15,17,3,12,1,9] := by
      simpa only [inverse62.1] using q62six
    have cut62six : H rows base 62 6=1 := k62Cut.symm.trans inverse62.2
    exact caps_phase62_one_nine_high_excluded width rows hc base hb
      fixed62 cut62six cut63six
  · have upper := shifted62_ten_upper u k62.val ub (Nat.le_of_lt_succ k62.isLt)
    rw [outputEleven] at upper
    exact (by decide : ¬11≤(10 : Nat)) upper

theorem caps_phase57_thirteen_eleven_three_thirteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11)
    (entry65 : (Q rows base 65).take 5=[5,13,7,3,13]) : False := by
  have hseven : (Q rows base 65).getD 2 0=7 :=
    take_value _ _ 5 2 (by decide) entry65
  have prior :=
    Terminal61EightElevenFifteenSevenRefined.caps_phase57_thirteen_eleven_seven_refined_profile
      width rows hc base hb hfive hthirteen heleven hseven
  exact profile_three_thirteen_excluded width rows hc base hb prior entry65

#print axioms caps_phase62_one_nine_high_excluded
#print axioms profile_three_thirteen_excluded
#print axioms caps_phase57_thirteen_eleven_three_thirteen_excluded
end W20ScalarT240.Terminal61EightElevenFifteenThreeThirteenClosed
