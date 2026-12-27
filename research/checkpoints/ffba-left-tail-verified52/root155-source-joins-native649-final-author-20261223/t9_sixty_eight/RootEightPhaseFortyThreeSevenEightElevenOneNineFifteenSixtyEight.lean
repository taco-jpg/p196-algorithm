import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineFifteenSeventeenForced
import P196.UniformCapAccounting.AutomaticWidth

/-! Exact phase61--68 transport on the same returned cap.  The physical
collars and complete terminal equalities remain in every step. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightOpeningSources
open PhaseFortyThreeSevenEightElevenOneNine
open PhaseFortyThreeSevenEightElevenOneNineFifteen
open PhaseFortyThreeSevenEightElevenOneNineFifteenTerminal
open PhaseFortyThreeSevenEightElevenOneNineFifteenPhaseFortyFour
open PhaseFortyThreeSevenEightElevenOneNineFifteenFollowing
open PhaseFortyThreeTwoSameJ PhaseFortyNineSevenNineExclusion
open PhaseFiftyFourTrailingRaw PhaseFortyThreeThreeTrailingSources
open PhaseFortyThreeSevenEightFollowingSources
open PhaseFortyThreeSevenSixReverseZero PhaseFortyThreeSevenSevenSameJ
open PhaseFortyThreeSevenSevenSixtySources PhaseFortyThreeSevenSevenSixtyRefined
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ
open PhaseFortyThreeThreeFiveFollowing PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeSevenEightLeadingSources PhaseFortyThreeSevenSixZeroLateHeads
open PhaseFortyThreeSevenEightTwelveBound PhaseFortyThreeSevenEightTenFollowing
open PhaseFortyThreeSevenSixZeroLateRepeated PhaseFortyThreeSevenEightSixRemainingRows
open PhaseFortyThreeSevenSixZeroLateEleven
open PhaseFortyThreeSevenEightElevenZeroFollowing
open PhaseFortyThreeSevenEightElevenZeroLower PhaseFortyThreeSevenEightElevenZeroExclusion
open PhaseFortyThreeSevenEightElevenOneFollowing
open PhaseFortyThreeSevenEightElevenOneThirteen
open PhaseFortyThreeSevenSixZeroLateThirteen
open PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix
open PhaseFortyThreeSevenEightElevenOneNineOpeningRows
open PhaseFortyThreeSevenEightElevenOneNineSeventeen
open PhaseFortyThreeSevenEightElevenOneSixteenPreimages
open PhaseFortyThreeSevenEightElevenOneNineFifteenLatePorts
open PhaseFortyThreeSevenEightElevenOneNineFifteenLateZero
open PhaseFortyThreeSevenEightElevenOneNineFifteenFollowingZero
open PhaseFortyThreeSevenEightElevenOneNineFifteenFifthEleven
open PhaseFortyThreeSevenEightElevenOneNineFifteenFifthElevenLate
open PhaseFortyThreeSevenEightElevenOneNineFifteenFifthElevenPortOne
open PhaseFortyThreeSevenEightElevenOneNineFifteenPortOneContinuation
open PhaseFortyThreeSevenEightElevenOneNineFifteenPortOneHeads
open PhaseFortyThreeSevenEightElevenOneNineFifteenPortOneBoundary
open PhaseFortyThreeSevenEightElevenOneNineFifteenSeventeenLate
open PhaseFortyThreeSevenEightElevenOneNineFifteenSeventeenForced
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSevenEightElevenOneNineFifteenSixtyEight

private theorem prefix_of_append (P A Z T : List Nat)
    (hlen : P.length≤Z.length) (hmap : P++A=Z++T) :
    ∃ B : List Nat, Z=P++B := by
  induction P generalizing Z with
  | nil => exact ⟨Z,rfl⟩
  | cons a P ih =>
    cases Z with
    | nil =>
      simp only [List.length_cons,List.length_nil] at hlen
      omega
    | cons z Z =>
      have hh : a=z ∧ P++A=Z++T := by
        exact List.cons.inj (by simpa only [List.cons_append] using hmap)
      have hl : P.length≤Z.length := by
        simp only [List.length_cons] at hlen
        omega
      obtain ⟨B,hB⟩ := ih Z hl hh.2
      refine ⟨B,?_⟩
      simpa only [List.cons_append,hh.1,hB]

private theorem left_empty_window
    (f : CapFrame) (li hi d v : Nat) (A Z : List Nat)
    (h : Accept (leftFrame f hi d v) A Z)
    (hl : f.lowIn=li) (hH0 : f.highLeft0=[]) (hH1 : f.highLeft1=[])
    (hR0 : f.highRight0.length=1) (hR1 : f.highRight1.length=1)
    (hTL : f.targetLeft=[]) (hTR : f.targetRight.length=1) :
    window A li hi [d] [] [d]=Z++[v] := by
  simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR0,hR1,hTL,hTR,
    List.replicate_succ,List.replicate_zero,ite_self,List.nil_append,
    List.append_nil] using h.2.2.1

private theorem left_single_window
    (f : CapFrame) (li hi d v g0 g1 : Nat) (A Z : List Nat)
    (h : Accept (leftFrame f hi d v) A Z)
    (hl : f.lowIn=li) (hH0 : f.highLeft0=[g0]) (hH1 : f.highLeft1=[g1])
    (hR0 : f.highRight0.length=0) (hR1 : f.highRight1.length=0)
    (hTL : f.targetLeft=[]) (hTR : f.targetRight.length=1) :
    window A li hi [d]
      (if exitCarry A.reverse hi=0 then [g0] else [g1]) []=Z++[v] := by
  simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR0,hR1,hTL,hTR,
    List.replicate_succ,List.replicate_zero,ite_self,List.nil_append,List.append_nil] using h.2.2.1

/-- The full phase61 map carries the actual three-cell prefix across both
uniform collar cells; the following suffix may be empty. -/
theorem phase61_eighteen_nine_six (A Z : List Nat)
    (h : leftCapStep 61 0 (18::9::6::A) Z) :
    ∃ (c : Nat) (B : List Nat), Z=16::9::c::B ∧ (c=13 ∨ c=14) := by
  have hwidth := left_cap_step_width 61 0 (18::9::6::A) Z h
  have hlen : 3≤Z.length := by
    simp only [List.length_cons] at hwidth
    omega
  change Accept (leftFrame (tableFrame 61) 0 4 8)
    ((18::9::6::A)++[4,4]) (Z++[8,8]) at h
  let S := A++[4,4]
  have hS : bounded S := by
    intro x hx
    exact h.1 x (List.mem_cons_of_mem 18
      (List.mem_cons_of_mem 9 (List.mem_cons_of_mem 6 hx)))
  have hk : exitCarry S.reverse 0≤1 :=
    exit_bound S.reverse 0 (by decide) (fun x hx => hS x (List.mem_reverse.mp hx))
  have hbits : exitCarry S.reverse 0=0 ∨ exitCarry S.reverse 0=1 := by omega
  have hw := left_empty_window (tableFrame 61) 0 0 4 8
    ((18::9::6::A)++[4,4]) (Z++[8,8]) h rfl rfl rfl rfl rfl rfl rfl
  have hmap : window (18::9::6::S) 0 0 [4] [] [4]=Z++[8,8,8] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hw
  rcases hbits with hk0 | hk1
  · have hh : 16::9::13::(N152CarrySeparation.NeutralRunInverse.aligned S 0 0++[8])=Z++[8,8,8] := by
      simpa only [odd_window,aligned_cons,List.reverse_cons,exit_append,exitCarry,
        hk0,List.cons_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hmap
    obtain ⟨B,hB⟩ := prefix_of_append [16,9,13] (N152CarrySeparation.NeutralRunInverse.aligned S 0 0++[8]) Z
      [8,8,8] hlen hh
    exact ⟨13,B,hB,Or.inl rfl⟩
  · have hh : 16::9::14::(N152CarrySeparation.NeutralRunInverse.aligned S 0 0++[8])=Z++[8,8,8] := by
      simpa only [odd_window,aligned_cons,List.reverse_cons,exit_append,exitCarry,
        hk1,List.cons_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hmap
    obtain ⟨B,hB⟩ := prefix_of_append [16,9,14] (N152CarrySeparation.NeutralRunInverse.aligned S 0 0++[8]) Z
      [8,8,8] hlen hh
    exact ⟨14,B,hB,Or.inr rfl⟩

/-- The actual reverse exit selects high pad2 at phase62.  The complete
cut still ends in the three physical16 cells before prefix cancellation. -/
theorem phase62_sixteen_nine (c : Nat) (A Z : List Nat)
    (hc : c=13 ∨ c=14) (h : leftCapStep 62 0 (16::9::c::A) Z) :
    ∃ (e : Nat) (B : List Nat), Z=9::7::e::B ∧ (e=4 ∨ e=5) := by
  have hwidth := left_cap_step_width 62 0 (16::9::c::A) Z h
  have hlen : 3≤Z.length := by
    simp only [List.length_cons] at hwidth
    omega
  change Accept (leftFrame (tableFrame 62) 0 8 16)
    ((16::9::c::A)++[8,8]) (Z++[16,16]) at h
  let S := A++[8,8]
  have hS : bounded S := by
    intro x hx
    exact h.1 x (List.mem_cons_of_mem 16
      (List.mem_cons_of_mem 9 (List.mem_cons_of_mem c hx)))
  have hk : exitCarry S.reverse 0≤1 :=
    exit_bound S.reverse 0 (by decide) (fun x hx => hS x (List.mem_reverse.mp hx))
  have hbits : exitCarry S.reverse 0=0 ∨ exitCarry S.reverse 0=1 := by omega
  have htail : exitCarry (9::c::S).reverse 0≤1 :=
    ffba_seven_even_tail_bound (16::9::c::S) 0 h.1 (by decide)
  have hr : exitCarry (16::9::c::S).reverse 0=1 := by
    have hh : exitCarry (16::9::c::S).reverse 0=
        (16+exitCarry (9::c::S).reverse 0)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry]
    rw [hh]
    omega
  have hw := left_single_window (tableFrame 62) 1 0 8 16 1 2
    ((16::9::c::A)++[8,8]) (Z++[16,16]) h rfl rfl rfl rfl rfl rfl rfl
  have hpad : (if exitCarry (16::9::c::S).reverse 0=0 then [1] else [2])=[2] := by
    rw [hr] <;> decide
  have hmap : ffba_t9_fourteen_cut_word (16::9::c::S) 1 0 8 2=Z++[16,16,16] := by
    simpa only [window,ffba_t9_fourteen_cut_word,hpad,List.singleton_append,
      List.append_nil,List.append_assoc,List.cons_append,List.nil_append] using hw
  rcases hc with rfl | rfl <;> rcases hbits with hk0 | hk1
  · have hh : 9::7::4::(ffba_t9_fourteen_cut_word S 1 0 8 3)=Z++[16,16,16] := by
      simpa only [ffba_t9_fourteen_cut_cons,List.reverse_cons,exit_append,exitCarry,
        hk0,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hmap
    obtain ⟨B,hB⟩ := prefix_of_append [9,7,4]
      (ffba_t9_fourteen_cut_word S 1 0 8 3) Z [16,16,16] hlen hh
    exact ⟨4,B,hB,Or.inl rfl⟩
  · have hh : 9::7::4::(ffba_t9_fourteen_cut_word S 1 0 8 4)=Z++[16,16,16] := by
      simpa only [ffba_t9_fourteen_cut_cons,List.reverse_cons,exit_append,exitCarry,
        hk1,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hmap
    obtain ⟨B,hB⟩ := prefix_of_append [9,7,4]
      (ffba_t9_fourteen_cut_word S 1 0 8 4) Z [16,16,16] hlen hh
    exact ⟨4,B,hB,Or.inl rfl⟩
  · have hh : 9::7::5::(ffba_t9_fourteen_cut_word S 1 0 8 4)=Z++[16,16,16] := by
      simpa only [ffba_t9_fourteen_cut_cons,List.reverse_cons,exit_append,exitCarry,
        hk0,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hmap
    obtain ⟨B,hB⟩ := prefix_of_append [9,7,5]
      (ffba_t9_fourteen_cut_word S 1 0 8 4) Z [16,16,16] hlen hh
    exact ⟨5,B,hB,Or.inr rfl⟩
  · have hh : 9::7::5::(ffba_t9_fourteen_cut_word S 1 0 8 5)=Z++[16,16,16] := by
      simpa only [ffba_t9_fourteen_cut_cons,List.reverse_cons,exit_append,exitCarry,
        hk1,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hmap
    obtain ⟨B,hB⟩ := prefix_of_append [9,7,5]
      (ffba_t9_fourteen_cut_word S 1 0 8 5) Z [16,16,16] hlen hh
    exact ⟨5,B,hB,Or.inr rfl⟩

/-- Phase63 fixes the same actual next prefix9,15. -/
theorem phase63_nine_seven (c : Nat) (A Z : List Nat)
    (hc : c=4 ∨ c=5) (h : leftCapStep 63 0 (9::7::c::A) Z) :
    ∃ B : List Nat, Z=9::15::B := by
  have hwidth := left_cap_step_width 63 0 (9::7::c::A) Z h
  have hlen : 2≤Z.length := by
    simp only [List.length_cons] at hwidth
    omega
  change Accept (leftFrame (tableFrame 63) 1 7 14)
    ((9::7::c::A)++[16,16]) (Z++[14,14]) at h
  let S := A++[16,16]
  have hS : bounded S := by
    intro x hx
    exact h.1 x (List.mem_cons_of_mem 9
      (List.mem_cons_of_mem 7 (List.mem_cons_of_mem c hx)))
  have hk : exitCarry S.reverse 1≤1 :=
    exit_bound S.reverse 1 (by decide) (fun x hx => hS x (List.mem_reverse.mp hx))
  have hbits : exitCarry S.reverse 1=0 ∨ exitCarry S.reverse 1=1 := by omega
  have hw := left_empty_window (tableFrame 63) 1 1 7 14
    ((9::7::c::A)++[16,16]) (Z++[14,14]) h rfl rfl rfl rfl rfl rfl rfl
  have hmap : window (9::7::c::S) 1 1 [7] [] [7]=Z++[14,14,14] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hw
  rcases hc with rfl | rfl <;> rcases hbits with hk0 | hk1
  · have hh : 9::15::8::(N152CarrySeparation.NeutralRunInverse.aligned S 0 1++[14])=
        Z++[14,14,14] := by
      simpa only [odd_window,aligned_cons,List.reverse_cons,exit_append,exitCarry,
        hk0,List.cons_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hmap
    exact prefix_of_append [9,15]
      (8::(N152CarrySeparation.NeutralRunInverse.aligned S 0 1++[14])) Z
      [14,14,14] hlen hh
  · have hh : 9::15::9::(N152CarrySeparation.NeutralRunInverse.aligned S 0 1++[14])=
        Z++[14,14,14] := by
      simpa only [odd_window,aligned_cons,List.reverse_cons,exit_append,exitCarry,
        hk1,List.cons_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hmap
    exact prefix_of_append [9,15]
      (9::(N152CarrySeparation.NeutralRunInverse.aligned S 0 1++[14])) Z
      [14,14,14] hlen hh
  · have hh : 9::15::10::(N152CarrySeparation.NeutralRunInverse.aligned S 0 1++[14])=
        Z++[14,14,14] := by
      simpa only [odd_window,aligned_cons,List.reverse_cons,exit_append,exitCarry,
        hk0,List.cons_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hmap
    exact prefix_of_append [9,15]
      (10::(N152CarrySeparation.NeutralRunInverse.aligned S 0 1++[14])) Z
      [14,14,14] hlen hh
  · have hh : 9::15::11::(N152CarrySeparation.NeutralRunInverse.aligned S 0 1++[14])=
        Z++[14,14,14] := by
      simpa only [odd_window,aligned_cons,List.reverse_cons,exit_append,exitCarry,
        hk1,List.cons_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hmap
    exact prefix_of_append [9,15]
      (11::(N152CarrySeparation.NeutralRunInverse.aligned S 0 1++[14])) Z
      [14,14,14] hlen hh

/-- The same complete phase64 map fixes both leading coefficients. -/
theorem phase64_nine_fifteen (A Z : List Nat)
    (h : leftCapStep 64 0 (9::15::A) Z) :
    ∃ B : List Nat, Z=13::5::B := by
  have hwidth := left_cap_step_width 64 0 (9::15::A) Z h
  have hlen : 2≤Z.length := by
    simp only [List.length_cons] at hwidth
    omega
  change Accept (leftFrame (tableFrame 64) 1 5 10)
    ((9::15::A)++[14,14]) (Z++[10,10]) at h
  let S := A++[14,14]
  have hS : bounded S := by
    intro x hx
    exact h.1 x (List.mem_cons_of_mem 9 (List.mem_cons_of_mem 15 hx))
  have hk : exitCarry S.reverse 1≤1 :=
    exit_bound S.reverse 1 (by decide) (fun x hx => hS x (List.mem_reverse.mp hx))
  have hbits : exitCarry S.reverse 1=0 ∨ exitCarry S.reverse 1=1 := by omega
  have hr : exitCarry (9::15::S).reverse 1=1 := by
    rcases hbits with hk0 | hk1
    · simp only [List.reverse_cons,exit_append,exitCarry,hk0,
        Nat.reduceAdd,Nat.reduceDiv]
    · simp only [List.reverse_cons,exit_append,exitCarry,hk1,
        Nat.reduceAdd,Nat.reduceDiv]
  have hw := left_single_window (tableFrame 64) 0 1 5 10 3 4
    ((9::15::A)++[14,14]) (Z++[10,10]) h rfl rfl rfl rfl rfl rfl rfl
  have hpad : (if exitCarry (9::15::S).reverse 1=0 then [3] else [4])=[4] := by
    rw [hr] <;> decide
  have hmap : ffba_t9_fourteen_cut_word (9::15::S) 0 1 5 4=Z++[10,10,10] := by
    simpa only [window,ffba_t9_fourteen_cut_word,hpad,List.singleton_append,
      List.append_nil,List.append_assoc,List.cons_append,List.nil_append] using hw
  rcases hbits with hk0 | hk1
  · have hh : 13::5::(ffba_t9_fourteen_cut_word S 1 1 5 5)=Z++[10,10,10] := by
      simpa only [ffba_t9_fourteen_cut_cons,List.reverse_cons,exit_append,exitCarry,
        hk0,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hmap
    exact prefix_of_append [13,5] (ffba_t9_fourteen_cut_word S 1 1 5 5) Z
      [10,10,10] hlen hh
  · have hh : 13::5::(ffba_t9_fourteen_cut_word S 1 1 5 6)=Z++[10,10,10] := by
      simpa only [ffba_t9_fourteen_cut_cons,List.reverse_cons,exit_append,exitCarry,
        hk1,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hmap
    exact prefix_of_append [13,5] (ffba_t9_fourteen_cut_word S 1 1 5 6) Z
      [10,10,10] hlen hh

/-- The actual following5 fixes the reflected inlet at the source13. -/
theorem phase65_thirteen_five (A Z : List Nat)
    (h : leftCapStep 65 0 (13::5::A) Z) :
    ∃ B : List Nat, Z=6::B := by
  have hwidth := left_cap_step_width 65 0 (13::5::A) Z h
  have hlen : 1≤Z.length := by
    simp only [List.length_cons] at hwidth
    omega
  change Accept (leftFrame (tableFrame 65) 1 1 2)
    ((13::5::A)++[10,10]) (Z++[2,2]) at h
  let S := A++[10,10]
  have hS : bounded S := by
    intro x hx
    exact h.1 x (List.mem_cons_of_mem 13 (List.mem_cons_of_mem 5 hx))
  have hk : exitCarry S.reverse 1≤1 :=
    exit_bound S.reverse 1 (by decide) (fun x hx => hS x (List.mem_reverse.mp hx))
  have hr5 : exitCarry (5::S).reverse 1=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry]
    omega
  have hw := left_empty_window (tableFrame 65) 0 1 1 2
    ((13::5::A)++[10,10]) (Z++[2,2]) h rfl rfl rfl rfl rfl rfl rfl
  have hmap : window (13::5::S) 0 1 [1] [] [1]=Z++[2,2,2] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hw
  have hh : 6::(N152CarrySeparation.NeutralRunInverse.aligned (5::S) 1 1++[2])=
      Z++[2,2,2] := by
    have hm := hmap
    rw [odd_window,aligned_cons] at hm
    simpa only [hr5,List.cons_append,List.zipWith_cons_cons,List.zipWith_nil_left,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hm
  exact prefix_of_append [6]
    (N152CarrySeparation.NeutralRunInverse.aligned (5::S) 1 1++[2]) Z
    [2,2,2] hlen hh

/-- The phase66 physical high pad is7 because the SAME source begins6. -/
theorem phase66_six (A Z : List Nat) (h : leftCapStep 66 0 (6::A) Z) :
    ∃ B : List Nat, Z=14::B := by
  have hwidth := left_cap_step_width 66 0 (6::A) Z h
  have hlen : 1≤Z.length := by
    simp only [List.length_cons] at hwidth
    omega
  change Accept (leftFrame (tableFrame 66) 0 2 4)
    ((6::A)++[2,2]) (Z++[4,4]) at h
  let S := A++[2,2]
  have hS : bounded S := by
    intro x hx
    exact h.1 x (List.mem_cons_of_mem 6 hx)
  have hk : exitCarry S.reverse 0≤1 :=
    exit_bound S.reverse 0 (by decide) (fun x hx => hS x (List.mem_reverse.mp hx))
  have hr : exitCarry (6::S).reverse 0=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry]
    omega
  have hw := left_single_window (tableFrame 66) 1 0 2 4 7 8
    ((6::A)++[2,2]) (Z++[4,4]) h rfl rfl rfl rfl rfl rfl rfl
  have hpad : (if exitCarry (6::S).reverse 0=0 then [7] else [8])=[7] := by
    rw [hr] <;> decide
  have hmap : ffba_t9_fourteen_cut_word (6::S) 1 0 2 7=Z++[4,4,4] := by
    simpa only [window,ffba_t9_fourteen_cut_word,hpad,List.singleton_append,
      List.append_nil,List.append_assoc,List.cons_append,List.nil_append] using hw
  have hh : 14::(ffba_t9_fourteen_cut_word S 0 0 2
        ((6+exitCarry S.reverse 0)%10))=Z++[4,4,4] := by
    simpa only [ffba_t9_fourteen_cut_cons,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] using hmap
  exact prefix_of_append [14]
    (ffba_t9_fourteen_cut_word S 0 0 2 ((6+exitCarry S.reverse 0)%10)) Z
    [4,4,4] hlen hh

/-- Phase67 preserves the complete terminal8 equality.  Both values use the
actual reverse-zero outlet of the same collared suffix. -/
theorem phase67_fourteen (A Z : List Nat) (h : leftCapStep 67 0 (14::A) Z) :
    ∃ (a : Nat) (B : List Nat), Z=a::B ∧ (a=9 ∨ a=10) := by
  have hwidth := left_cap_step_width 67 0 (14::A) Z h
  have hlen : 1≤Z.length := by
    simp only [List.length_cons] at hwidth
    omega
  change Accept (leftFrame (tableFrame 67) 0 4 8)
    ((14::A)++[4,4]) (Z++[8,8]) at h
  let S := A++[4,4]
  have hS : bounded S := by
    intro x hx
    exact h.1 x (List.mem_cons_of_mem 14 hx)
  have hk : exitCarry S.reverse 0≤1 :=
    exit_bound S.reverse 0 (by decide) (fun x hx => hS x (List.mem_reverse.mp hx))
  have hbits : exitCarry S.reverse 0=0 ∨ exitCarry S.reverse 0=1 := by omega
  have hw := left_empty_window (tableFrame 67) 1 0 4 8
    ((14::A)++[4,4]) (Z++[8,8]) h rfl rfl rfl rfl rfl rfl rfl
  have hmap : window (14::S) 1 0 [4] [] [4]=Z++[8,8,8] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hw
  rcases hbits with hk0 | hk1
  · have hh : 9::(N152CarrySeparation.NeutralRunInverse.aligned S 1 0++[8])=
        Z++[8,8,8] := by
      simpa only [odd_window,aligned_cons,hk0,List.cons_append,
        List.zipWith_cons_cons,List.zipWith_nil_left,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hmap
    obtain ⟨B,hB⟩ := prefix_of_append [9]
      (N152CarrySeparation.NeutralRunInverse.aligned S 1 0++[8]) Z
      [8,8,8] hlen hh
    exact ⟨9,B,hB,Or.inl rfl⟩
  · have hh : 10::(N152CarrySeparation.NeutralRunInverse.aligned S 1 0++[8])=
        Z++[8,8,8] := by
      simpa only [odd_window,aligned_cons,hk1,List.cons_append,
        List.zipWith_cons_cons,List.zipWith_nil_left,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hmap
    obtain ⟨B,hB⟩ := prefix_of_append [10]
      (N152CarrySeparation.NeutralRunInverse.aligned S 1 0++[8]) Z
      [8,8,8] hlen hh
    exact ⟨10,B,hB,Or.inr rfl⟩

/-- The real phase68 prefix guard selects high pad9.  Its consumed17 is
compared with the full output, including both target16 collar cells.  No
nonempty assumption is imposed on A or on the target Z. -/
theorem phase68_nine_ten_impossible (a : Nat) (A Z : List Nat)
    (ha : a=9 ∨ a=10) (h : leftCapStep 68 0 (a::A) Z) : False := by
  change Accept (leftFrame (tableFrame 68) 0 8 16)
    ((a::A)++[8,8]) (Z++[16,16]) at h
  let S := A++[8,8]
  have hr : exitCarry (a::S).reverse 0=0 := by
    by_cases hx : exitCarry (a::S).reverse 0=0
    · exact hx
    · have hp := h.2.1
      change (if exitCarry (a::S).reverse 0=0 then true else false)=true at hp
      simp [hx] at hp
  have hl : (tableFrame 68).lowIn=1 := rfl
  have hH0 : (tableFrame 68).highLeft0=[9] := rfl
  have hH1 : (tableFrame 68).highLeft1=[0] := rfl
  have hR0 : (tableFrame 68).highRight0.length=0 := rfl
  have hR1 : (tableFrame 68).highRight1.length=0 := rfl
  have hTL : (tableFrame 68).targetLeft=[17] := rfl
  have hTR : (tableFrame 68).targetRight.length=0 := rfl
  have hpad : (if exitCarry (a::S).reverse 0=0 then [9] else [0])=[9] := by
    rw [hr] <;> decide
  have hwhole : window (a::S) 1 0 [8] [9] []=17::(Z++[16,16]) := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR0,hR1,hTL,hTR,
      List.replicate_zero,ite_self,hpad,List.nil_append,List.append_nil,
      List.singleton_append] using h.2.2.1
  have hcut : ffba_t9_fourteen_cut_word (a::S) 1 0 8 9=
      17::(Z++[16,16]) := by
    simpa only [window,ffba_t9_fourteen_cut_word,List.singleton_append,
      List.append_nil] using hwhole
  have hfirst := congrArg (fun X : List Nat => X.headD 0) hcut
  rcases ha with rfl | rfl
  · have he : (9:Nat)=17 := by
      simpa only [ffba_t9_fourteen_cut_cons,List.headD_cons,
        Nat.reduceAdd,Nat.reduceMod] using hfirst
    omega
  · have he : (10:Nat)=17 := by
      simpa only [ffba_t9_fourteen_cut_cons,List.headD_cons,
        Nat.reduceAdd,Nat.reduceMod] using hfirst
    omega

/-- A single original cap cannot have phase61 prefix18,9,6.  Every edge
below is the corresponding complete ReturningLeftCap transition. -/
theorem returning_phase61_eighteen_nine_six_impossible
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (A : List Nat) (h61word : Q 61=18::9::6::A) : False := by
  have h61 := h 61 (by decide)
  change leftCapStep 61 0 (Q 61) (Q 62) at h61
  rw [h61word] at h61
  obtain ⟨c,A62,h62word,hc⟩ := phase61_eighteen_nine_six A (Q 62) h61
  have h62 := h 62 (by decide)
  change leftCapStep 62 0 (Q 62) (Q 63) at h62
  rw [h62word] at h62
  obtain ⟨e,A63,h63word,he⟩ := phase62_sixteen_nine c A62 (Q 63) hc h62
  have h63 := h 63 (by decide)
  change leftCapStep 63 0 (Q 63) (Q 64) at h63
  rw [h63word] at h63
  obtain ⟨A64,h64word⟩ := phase63_nine_seven e A63 (Q 64) he h63
  have h64 := h 64 (by decide)
  change leftCapStep 64 0 (Q 64) (Q 65) at h64
  rw [h64word] at h64
  obtain ⟨A65,h65word⟩ := phase64_nine_fifteen A64 (Q 65) h64
  have h65 := h 65 (by decide)
  change leftCapStep 65 0 (Q 65) (Q 66) at h65
  rw [h65word] at h65
  obtain ⟨A66,h66word⟩ := phase65_thirteen_five A65 (Q 66) h65
  have h66 := h 66 (by decide)
  change leftCapStep 66 0 (Q 66) (Q 67) at h66
  rw [h66word] at h66
  obtain ⟨A67,h67word⟩ := phase66_six A66 (Q 67) h66
  have h67 := h 67 (by decide)
  change leftCapStep 67 0 (Q 67) (Q 68) at h67
  rw [h67word] at h67
  obtain ⟨a,A68,h68word,ha⟩ := phase67_fourteen A67 (Q 68) h67
  have h68 := h 68 (by decide)
  change leftCapStep 68 0 (Q 68) (Q 69) at h68
  rw [h68word] at h68
  exact phase68_nine_ten_impossible a A68 (Q 69) ha h68

/-- The forced phase61 word is on the identical Q retained by the complete
t9 record.  The prior trace itself remains available to the caller. -/
theorem nine_fifteen_seventeen_head_impossible
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hForced : NineFifteenSeventeenForcedTrace Q) :
    (Q 57).tail.tail.tail.headD 0≠17 := by
  intro h17
  obtain ⟨V,B,A,N,D,X,K,E,P,J,L,H,T,n,q,s,hWords,hFacts⟩ := hForced.2 h17
  obtain ⟨hLate,hX9,hKhead,hu,hKlo,hKhi,hEword,hPword,
    hHdef,hHlen,hTlen,hH,hT,hHne,hTne,hHlo,hHhi,hHr,hTailCut,
    hTlo,hThi,hTr,hsOne,hJ14,hL6⟩ := hWords
  obtain ⟨h58,hYdef,h60,hY,hC,hJdef,hJ,hL,hPf,hYword,hCword,
    hLdef,hJlen,hLlen,hLne⟩ := hLate.1
  obtain ⟨l,U,hLword⟩ := List.exists_cons_of_ne_nil hLne
  have hl : l=6 := by
    simpa only [hLword,List.headD_cons] using hL6
  have h61word : Q 61=18::9::6::U := by
    simpa only [hLword,hl] using hCword
  exact returning_phase61_eighteen_nine_six_impossible Q h U h61word

abbrev NineFifteenSixtyEightTrace (Q : Nat → List Nat) : Prop :=
  NineFifteenSeventeenForcedTrace Q ∧ (Q 57).tail.tail.tail.headD 0≠17

theorem nine_fifteen_sixty_eight_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hForced : NineFifteenSeventeenForcedTrace Q) :
    NineFifteenSixtyEightTrace Q :=
  ⟨hForced,nine_fifteen_seventeen_head_impossible Q h hForced⟩

/-- The entire prior physical output is the literal first conjunct. -/
theorem returning_phase43_seven_eight_eleven_one_nine_fifteen_sixty_eight
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (
  (
(
  (
  (
(
  (
(
(
(
  (
  (((  (  (  (  ((
    (
    (
    (
    (((((((((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q) ∧ SevenEightFollowingHeadFacts Q) ∧
      SevenEightLeadingTrace Q ∧ SevenEightFollowingPortFacts Q) ∧
      (Q 49).tail.tail.headD 0≠13 ∧ (Q 49).tail.tail.headD 0≤12 ∧
      (Q 53).tail.tail.headD 0≠9 ∧ (Q 53).tail.tail.headD 0≠14 ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        exitCarry (Q 51).tail.tail.tail.reverse 1=0)) ∧
      ((Q 49).tail.tail.headD 0=10 →
        SevenEightTenFollowingTrace Q ∧ (Q 53).tail.tail.tail.headD 0≤4 ∧
          exitCarry (Q 53).tail.tail.tail.reverse 1=0)) ∧ SevenEightSixRemainingRowsFacts Q
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroFollowingTrace Q ∧
        (Q 49).tail.tail.tail.headD 0≤7 ∧ (Q 49).tail.tail.tail.tail≠[])
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenPhase48Trace Q ∧
        (Q 49).tail.tail.tail.headD 0=7 ∧ 9≤(Q 53).tail.tail.tail.headD 0)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroJointTrace Q ∧ False)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        (
    SevenEightLeadingTrace Q ∧ SevenEightSixRemainingRowsFacts Q ∧
      SevenEightElevenOneFollowingTrace Q ∧
      9≤(Q 49).tail.tail.tail.headD 0 ∧ (Q 49).tail.tail.tail.headD 0≤17 ∧
      (Q 49).tail.tail.tail.headD 0≠13 ∧
      4≤(Q 53).tail.tail.tail.headD 0 ∧ (Q 53).tail.tail.tail.headD 0≤13
        ) ∧ (
    SevenEightElevenOneFollowingTrace Q ∧ SevenEvenOpeningTrace Q ∧
      SevenEightOpeningFacts Q ∧ SevenEightElevenPhase48Trace Q
        ))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      ElevenOneThirteenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 → ElevenOneNineJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      ((ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13) ∧
          (ElevenOneEarlierSources Q ∧ ElevenPhase46ActualRows Q) ∧
          NinePhase46ActualRows Q) ∧
          (Q 45).tail.tail.tail.headD 0≠17 ∧ NinePhase46TwoActualRows Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
    (((ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13) ∧
      (ElevenOneEarlierSources Q ∧ ElevenPhase46ActualRows Q) ∧
      NinePhase46ActualRows Q) ∧
      (Q 45).tail.tail.tail.headD 0≠17 ∧ NinePhase46TwoActualRows Q) ∧
      NineFifteenBoundaryTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenTerminalTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenPhase44LeadingTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFollowingOneTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFollowingZeroTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFifthElevenTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFifthElevenLateTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFifthElevenPortOneTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenPortOneContinuationTrace Q ∧
        (Q 61).headD 0=18 ∧ (Q 61).tail.headD 0=9)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenPortOneHeadTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenPortOneBoundaryTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenSeventeenLateTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenSeventeenForcedTrace Q) 
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenSixtyEightTrace Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_nine_fifteen_seventeen_forced Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone ht9 h15
  exact nine_fifteen_sixty_eight_sources Q h (hKeep.2 h11 hone ht9 h15)

/-- The entire prior physical output is the literal first conjunct. -/
theorem returning_phase12_two_second9_seven_eight_eleven_one_nine_fifteen_sixty_eight
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (
  (
(
  (
  (
(
  (
(
(
(
  (
  (((  (  (  (  ((
    (
    (
    (
    (((((((((((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧
      (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
      SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q) ∧ SevenEightFollowingHeadFacts Q) ∧
      SevenEightLeadingTrace Q ∧ SevenEightFollowingPortFacts Q) ∧
      (Q 49).tail.tail.headD 0≠13 ∧ (Q 49).tail.tail.headD 0≤12 ∧
      (Q 53).tail.tail.headD 0≠9 ∧ (Q 53).tail.tail.headD 0≠14 ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        exitCarry (Q 51).tail.tail.tail.reverse 1=0)) ∧
      ((Q 49).tail.tail.headD 0=10 →
        SevenEightTenFollowingTrace Q ∧ (Q 53).tail.tail.tail.headD 0≤4 ∧
          exitCarry (Q 53).tail.tail.tail.reverse 1=0)) ∧ SevenEightSixRemainingRowsFacts Q
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroFollowingTrace Q ∧
        (Q 49).tail.tail.tail.headD 0≤7 ∧ (Q 49).tail.tail.tail.tail≠[])
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenPhase48Trace Q ∧
        (Q 49).tail.tail.tail.headD 0=7 ∧ 9≤(Q 53).tail.tail.tail.headD 0)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroJointTrace Q ∧ False)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        (
    SevenEightLeadingTrace Q ∧ SevenEightSixRemainingRowsFacts Q ∧
      SevenEightElevenOneFollowingTrace Q ∧
      9≤(Q 49).tail.tail.tail.headD 0 ∧ (Q 49).tail.tail.tail.headD 0≤17 ∧
      (Q 49).tail.tail.tail.headD 0≠13 ∧
      4≤(Q 53).tail.tail.tail.headD 0 ∧ (Q 53).tail.tail.tail.headD 0≤13
        ) ∧ (
    SevenEightElevenOneFollowingTrace Q ∧ SevenEvenOpeningTrace Q ∧
      SevenEightOpeningFacts Q ∧ SevenEightElevenPhase48Trace Q
        ))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      ElevenOneThirteenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 → ElevenOneNineJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      ((ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13) ∧
          (ElevenOneEarlierSources Q ∧ ElevenPhase46ActualRows Q) ∧
          NinePhase46ActualRows Q) ∧
          (Q 45).tail.tail.tail.headD 0≠17 ∧ NinePhase46TwoActualRows Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
    (((ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13) ∧
      (ElevenOneEarlierSources Q ∧ ElevenPhase46ActualRows Q) ∧
      NinePhase46ActualRows Q) ∧
      (Q 45).tail.tail.tail.headD 0≠17 ∧ NinePhase46TwoActualRows Q) ∧
      NineFifteenBoundaryTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenTerminalTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenPhase44LeadingTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFollowingOneTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFollowingZeroTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFifthElevenTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFifthElevenLateTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFifthElevenPortOneTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenPortOneContinuationTrace Q ∧
        (Q 61).headD 0=18 ∧ (Q 61).tail.headD 0=9)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenPortOneHeadTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenPortOneBoundaryTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenSeventeenLateTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenSeventeenForcedTrace Q) 
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenSixtyEightTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_nine_fifteen_seventeen_forced Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone ht9 h15
  exact nine_fifteen_sixty_eight_sources Q h (hKeep.2 h11 hone ht9 h15)

#print axioms phase61_eighteen_nine_six
#print axioms phase62_sixteen_nine
#print axioms phase63_nine_seven
#print axioms phase64_nine_fifteen
#print axioms phase65_thirteen_five
#print axioms phase66_six
#print axioms phase67_fourteen
#print axioms phase68_nine_ten_impossible
#print axioms returning_phase61_eighteen_nine_six_impossible
#print axioms nine_fifteen_seventeen_head_impossible
#print axioms nine_fifteen_sixty_eight_sources
#print axioms returning_phase43_seven_eight_eleven_one_nine_fifteen_sixty_eight
#print axioms returning_phase12_two_second9_seven_eight_eleven_one_nine_fifteen_sixty_eight
end PhaseFortyThreeSevenEightElevenOneNineFifteenSixtyEight
end UniformCapLeftTailDynamics
