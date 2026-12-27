import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineFifteenSixtyEight

/-! The actual phase61 prefix18,9 is incompatible with the complete
phase61--68 maps.  Every suffix and carry is retained on that same cap. -/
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

open PhaseFortyThreeSevenEightElevenOneNineFifteenSixtyEight


macro "ffba_t9_sixty_eight_prefix" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineFifteenSixtyEight
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenSixtyEight.prefix_of_append))

macro "ffba_t9_sixty_eight_empty" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineFifteenSixtyEight
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenSixtyEight.left_empty_window))

macro "ffba_t9_sixty_eight_single" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineFifteenSixtyEight
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenSixtyEight.left_single_window))

namespace PhaseFortyThreeSevenEightElevenOneNineFifteenSixtyOneExclusion

/-- Both alternatives retain the actual two-cell target prefix. -/
theorem phase61_eighteen_nine (A Z : List Nat)
    (h : leftCapStep 61 0 (18::9::A) Z) :
    (∃ B : List Nat, Z=16::9::B) ∨ (∃ B : List Nat, Z=17::0::B) := by
  have hwidth := left_cap_step_width 61 0 (18::9::A) Z h
  have hlen : 2≤Z.length := by
    simp only [List.length_cons] at hwidth
    omega
  change Accept (leftFrame (tableFrame 61) 0 4 8)
    ((18::9::A)++[4,4]) (Z++[8,8]) at h
  let S := A++[4,4]
  have hS : bounded S := by
    intro x hx
    exact h.1 x (List.mem_cons_of_mem 18 (List.mem_cons_of_mem 9 hx))
  have hk : exitCarry S.reverse 0≤1 :=
    exit_bound S.reverse 0 (by decide) (fun x hx => hS x (List.mem_reverse.mp hx))
  have hbits : exitCarry S.reverse 0=0 ∨ exitCarry S.reverse 0=1 := by omega
  have hw := ffba_t9_sixty_eight_empty (tableFrame 61) 0 0 4 8
    ((18::9::A)++[4,4]) (Z++[8,8]) h rfl rfl rfl rfl rfl rfl rfl
  have hmap : window (18::9::S) 0 0 [4] [] [4]=Z++[8,8,8] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hw
  rcases hbits with hk0 | hk1
  · have hh : 16::9::(N152CarrySeparation.NeutralRunInverse.aligned S 1 0++[8])=
        Z++[8,8,8] := by
      simpa only [odd_window,aligned_cons,List.reverse_cons,exit_append,exitCarry,
        hk0,List.cons_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hmap
    exact Or.inl (ffba_t9_sixty_eight_prefix [16,9]
      (N152CarrySeparation.NeutralRunInverse.aligned S 1 0++[8]) Z
      [8,8,8] hlen hh)
  · have hh : 17::0::(N152CarrySeparation.NeutralRunInverse.aligned S 1 0++[8])=
        Z++[8,8,8] := by
      simpa only [odd_window,aligned_cons,List.reverse_cons,exit_append,exitCarry,
        hk1,List.cons_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hmap
    exact Or.inr (ffba_t9_sixty_eight_prefix [17,0]
      (N152CarrySeparation.NeutralRunInverse.aligned S 1 0++[8]) Z
      [8,8,8] hlen hh)

/-- The other phase61 alternative gives the actual phase63 head10. -/
theorem phase62_seventeen_zero (A Z : List Nat)
    (h : leftCapStep 62 0 (17::0::A) Z) :
    ∃ B : List Nat, Z=10::B := by
  have hwidth := left_cap_step_width 62 0 (17::0::A) Z h
  have hlen : 1≤Z.length := by
    simp only [List.length_cons] at hwidth
    omega
  change Accept (leftFrame (tableFrame 62) 0 8 16)
    ((17::0::A)++[8,8]) (Z++[16,16]) at h
  let S := A++[8,8]
  have htail : exitCarry (0::S).reverse 0≤1 :=
    ffba_seven_even_tail_bound (17::0::S) 0 h.1 (by decide)
  have hr : exitCarry (17::0::S).reverse 0=1 := by
    have hh : exitCarry (17::0::S).reverse 0=
        (17+exitCarry (0::S).reverse 0)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry]
    rw [hh]
    omega
  have hw := ffba_t9_sixty_eight_single (tableFrame 62) 1 0 8 16 1 2
    ((17::0::A)++[8,8]) (Z++[16,16]) h rfl rfl rfl rfl rfl rfl rfl
  have hpad : (if exitCarry (17::0::S).reverse 0=0 then [1] else [2])=[2] := by
    rw [hr] <;> decide
  have hmap : ffba_t9_fourteen_cut_word (17::0::S) 1 0 8 2=Z++[16,16,16] := by
    simpa only [window,ffba_t9_fourteen_cut_word,hpad,List.singleton_append,
      List.append_nil,List.append_assoc,List.cons_append,List.nil_append] using hw
  have hh : 10::(ffba_t9_fourteen_cut_word (0::S) 1 0 8
      ((17+exitCarry (0::S).reverse 0)%10))=Z++[16,16,16] := by
    simpa only [ffba_t9_fourteen_cut_cons,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] using hmap
  exact ffba_t9_sixty_eight_prefix [10]
    (ffba_t9_fourteen_cut_word (0::S) 1 0 8
      ((17+exitCarry (0::S).reverse 0)%10)) Z [16,16,16] hlen hh

/-- The real phase63 prefix guard rejects this actual head10, including
the complete uniform source collar. -/
theorem phase63_ten_impossible (A Z : List Nat)
    (h : leftCapStep 63 0 (10::A) Z) : False := by
  change Accept (leftFrame (tableFrame 63) 1 7 14)
    ((10::A)++[16,16]) (Z++[14,14]) at h
  let S := A++[16,16]
  have hr : exitCarry (10::S).reverse 1=0 := by
    by_cases hx : exitCarry (10::S).reverse 1=0
    · exact hx
    · have hp := h.2.1
      change (if exitCarry (10::S).reverse 1=0 then true else false)=true at hp
      simp [hx] at hp
  have hh : (10+exitCarry S.reverse 1)/10=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hr
  omega

theorem phase62_sixteen_nine_prefix (A Z : List Nat)
    (h : leftCapStep 62 0 (16::9::A) Z) :
    ∃ (c : Nat) (B : List Nat), Z=9::c::B ∧ (c=6 ∨ c=7) := by
  have hwidth := left_cap_step_width 62 0 (16::9::A) Z h
  have hlen : 2≤Z.length := by
    simp only [List.length_cons] at hwidth
    omega
  change Accept (leftFrame (tableFrame 62) 0 8 16)
    ((16::9::A)++[8,8]) (Z++[16,16]) at h
  let S := A++[8,8]
  have hS : bounded S := by
    intro x hx
    exact h.1 x (List.mem_cons_of_mem 16 (List.mem_cons_of_mem 9 hx))
  have hk : exitCarry S.reverse 0≤1 :=
    exit_bound S.reverse 0 (by decide) (fun x hx => hS x (List.mem_reverse.mp hx))
  have hbits : exitCarry S.reverse 0=0 ∨ exitCarry S.reverse 0=1 := by omega
  have htail : exitCarry (9::S).reverse 0≤1 :=
    ffba_seven_even_tail_bound (16::9::S) 0 h.1 (by decide)
  have hr : exitCarry (16::9::S).reverse 0=1 := by
    have hh : exitCarry (16::9::S).reverse 0=
        (16+exitCarry (9::S).reverse 0)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry]
    rw [hh]
    omega
  have hw := ffba_t9_sixty_eight_single (tableFrame 62) 1 0 8 16 1 2
    ((16::9::A)++[8,8]) (Z++[16,16]) h rfl rfl rfl rfl rfl rfl rfl
  have hpad : (if exitCarry (16::9::S).reverse 0=0 then [1] else [2])=[2] := by
    rw [hr] <;> decide
  have hmap : ffba_t9_fourteen_cut_word (16::9::S) 1 0 8 2=Z++[16,16,16] := by
    simpa only [window,ffba_t9_fourteen_cut_word,hpad,List.singleton_append,
      List.append_nil,List.append_assoc,List.cons_append,List.nil_append] using hw
  rcases hbits with hk0 | hk1
  · have hh : 9::6::(ffba_t9_fourteen_cut_word S 1 0 8 9)=
        Z++[16,16,16] := by
      simpa only [ffba_t9_fourteen_cut_cons,List.reverse_cons,exit_append,exitCarry,
        hk0,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hmap
    obtain ⟨B,hB⟩ := ffba_t9_sixty_eight_prefix [9,6]
      (ffba_t9_fourteen_cut_word S 1 0 8 9) Z [16,16,16] hlen hh
    exact ⟨6,B,hB,Or.inl rfl⟩
  · have hh : 9::7::(ffba_t9_fourteen_cut_word S 1 0 8 0)=
        Z++[16,16,16] := by
      simpa only [ffba_t9_fourteen_cut_cons,List.reverse_cons,exit_append,exitCarry,
        hk1,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hmap
    obtain ⟨B,hB⟩ := ffba_t9_sixty_eight_prefix [9,7]
      (ffba_t9_fourteen_cut_word S 1 0 8 0) Z [16,16,16] hlen hh
    exact ⟨7,B,hB,Or.inr rfl⟩

/-- The same phase63 map fixes the actual next second cell between13 and16. -/
theorem phase63_nine_six_seven (c : Nat) (A Z : List Nat)
    (hc : c=6 ∨ c=7) (h : leftCapStep 63 0 (9::c::A) Z) :
    ∃ (e : Nat) (B : List Nat), Z=9::e::B ∧ 13≤e ∧ e≤16 := by
  have hwidth := left_cap_step_width 63 0 (9::c::A) Z h
  have hlen : 2≤Z.length := by
    simp only [List.length_cons] at hwidth
    omega
  change Accept (leftFrame (tableFrame 63) 1 7 14)
    ((9::c::A)++[16,16]) (Z++[14,14]) at h
  let S := A++[16,16]
  have hS : bounded S := by
    intro x hx
    exact h.1 x (List.mem_cons_of_mem 9 (List.mem_cons_of_mem c hx))
  have hk : exitCarry S.reverse 1≤1 :=
    exit_bound S.reverse 1 (by decide) (fun x hx => hS x (List.mem_reverse.mp hx))
  have hbits : exitCarry S.reverse 1=0 ∨ exitCarry S.reverse 1=1 := by omega
  have hw := ffba_t9_sixty_eight_empty (tableFrame 63) 1 1 7 14
    ((9::c::A)++[16,16]) (Z++[14,14]) h rfl rfl rfl rfl rfl rfl rfl
  have hmap : window (9::c::S) 1 1 [7] [] [7]=Z++[14,14,14] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hw
  rcases hc with rfl | rfl <;> rcases hbits with hk0 | hk1
  · have hh : 9::13::(N152CarrySeparation.NeutralRunInverse.aligned S 0 1++[14])=
        Z++[14,14,14] := by
      simpa only [odd_window,aligned_cons,List.reverse_cons,exit_append,exitCarry,
        hk0,List.cons_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hmap
    obtain ⟨B,hB⟩ := ffba_t9_sixty_eight_prefix [9,13]
      (N152CarrySeparation.NeutralRunInverse.aligned S 0 1++[14]) Z
      [14,14,14] hlen hh
    exact ⟨13,B,hB,by decide,by decide⟩
  · have hh : 9::14::(N152CarrySeparation.NeutralRunInverse.aligned S 0 1++[14])=
        Z++[14,14,14] := by
      simpa only [odd_window,aligned_cons,List.reverse_cons,exit_append,exitCarry,
        hk1,List.cons_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hmap
    obtain ⟨B,hB⟩ := ffba_t9_sixty_eight_prefix [9,14]
      (N152CarrySeparation.NeutralRunInverse.aligned S 0 1++[14]) Z
      [14,14,14] hlen hh
    exact ⟨14,B,hB,by decide,by decide⟩
  · have hh : 9::15::(N152CarrySeparation.NeutralRunInverse.aligned S 0 1++[14])=
        Z++[14,14,14] := by
      simpa only [odd_window,aligned_cons,List.reverse_cons,exit_append,exitCarry,
        hk0,List.cons_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hmap
    obtain ⟨B,hB⟩ := ffba_t9_sixty_eight_prefix [9,15]
      (N152CarrySeparation.NeutralRunInverse.aligned S 0 1++[14]) Z
      [14,14,14] hlen hh
    exact ⟨15,B,hB,by decide,by decide⟩
  · have hh : 9::16::(N152CarrySeparation.NeutralRunInverse.aligned S 0 1++[14])=
        Z++[14,14,14] := by
      simpa only [odd_window,aligned_cons,List.reverse_cons,exit_append,exitCarry,
        hk1,List.cons_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hmap
    obtain ⟨B,hB⟩ := ffba_t9_sixty_eight_prefix [9,16]
      (N152CarrySeparation.NeutralRunInverse.aligned S 0 1++[14]) Z
      [14,14,14] hlen hh
    exact ⟨16,B,hB,by decide,by decide⟩

/-- The complete phase64 cut selects an actual second cell from3 through6. -/
theorem phase64_nine_middle (c : Nat) (A Z : List Nat)
    (hc0 : 13≤c) (hc1 : c≤16) (h : leftCapStep 64 0 (9::c::A) Z) :
    ∃ (e : Nat) (B : List Nat), Z=13::e::B ∧ 3≤e ∧ e≤6 := by
  have hwidth := left_cap_step_width 64 0 (9::c::A) Z h
  have hlen : 2≤Z.length := by
    simp only [List.length_cons] at hwidth
    omega
  change Accept (leftFrame (tableFrame 64) 1 5 10)
    ((9::c::A)++[14,14]) (Z++[10,10]) at h
  let S := A++[14,14]
  have hS : bounded S := by
    intro x hx
    exact h.1 x (List.mem_cons_of_mem 9 (List.mem_cons_of_mem c hx))
  have hk : exitCarry S.reverse 1≤1 :=
    exit_bound S.reverse 1 (by decide) (fun x hx => hS x (List.mem_reverse.mp hx))
  have hcell : exitCarry (c::S).reverse 1=1 := by
    have hh : exitCarry (c::S).reverse 1=(c+exitCarry S.reverse 1)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry]
    rw [hh]
    omega
  have hr : exitCarry (9::c::S).reverse 1=1 := by
    rw [List.reverse_cons,exit_append]
    change (9+exitCarry (c::S).reverse 1)/10=1
    rw [hcell] <;> decide
  have hcdiv : c/10=1 := by omega
  have hcmod : 3≤c%10 ∧ c%10≤6 := by omega
  have hw := ffba_t9_sixty_eight_single (tableFrame 64) 0 1 5 10 3 4
    ((9::c::A)++[14,14]) (Z++[10,10]) h rfl rfl rfl rfl rfl rfl rfl
  have hpad : (if exitCarry (9::c::S).reverse 1=0 then [3] else [4])=[4] := by
    rw [hr] <;> decide
  have hmap : ffba_t9_fourteen_cut_word (9::c::S) 0 1 5 4=Z++[10,10,10] := by
    simpa only [window,ffba_t9_fourteen_cut_word,hpad,List.singleton_append,
      List.append_nil,List.append_assoc,List.cons_append,List.nil_append] using hw
  have hh : 13::(c%10)::(ffba_t9_fourteen_cut_word S 1 1 5
      ((c+exitCarry S.reverse 1)%10))=Z++[10,10,10] := by
    simpa only [ffba_t9_fourteen_cut_cons,hcell,hcdiv,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hmap
  obtain ⟨B,hB⟩ := ffba_t9_sixty_eight_prefix [13,c%10]
    (ffba_t9_fourteen_cut_word S 1 1 5 ((c+exitCarry S.reverse 1)%10)) Z
    [10,10,10] hlen hh
  exact ⟨c%10,B,hB,hcmod⟩

/-- The same phase65 source with a small following cell has actual head6. -/
theorem phase65_thirteen_small (c : Nat) (A Z : List Nat)
    (hc : c≤8) (h : leftCapStep 65 0 (13::c::A) Z) :
    ∃ B : List Nat, Z=6::B := by
  have hwidth := left_cap_step_width 65 0 (13::c::A) Z h
  have hlen : 1≤Z.length := by
    simp only [List.length_cons] at hwidth
    omega
  change Accept (leftFrame (tableFrame 65) 1 1 2)
    ((13::c::A)++[10,10]) (Z++[2,2]) at h
  let S := A++[10,10]
  have hS : bounded S := by
    intro x hx
    exact h.1 x (List.mem_cons_of_mem 13 (List.mem_cons_of_mem c hx))
  have hk : exitCarry S.reverse 1≤1 :=
    exit_bound S.reverse 1 (by decide) (fun x hx => hS x (List.mem_reverse.mp hx))
  have hr : exitCarry (c::S).reverse 1=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry]
    omega
  have hw := ffba_t9_sixty_eight_empty (tableFrame 65) 0 1 1 2
    ((13::c::A)++[10,10]) (Z++[2,2]) h rfl rfl rfl rfl rfl rfl rfl
  have hmap : window (13::c::S) 0 1 [1] [] [1]=Z++[2,2,2] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hw
  have hh : 6::(N152CarrySeparation.NeutralRunInverse.aligned (c::S) 1 1++[2])=
      Z++[2,2,2] := by
    have hm := hmap
    rw [odd_window,aligned_cons] at hm
    simpa only [hr,List.cons_append,List.zipWith_cons_cons,List.zipWith_nil_left,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hm
  exact ffba_t9_sixty_eight_prefix [6]
    (N152CarrySeparation.NeutralRunInverse.aligned (c::S) 1 1++[2]) Z
    [2,2,2] hlen hh

/-- The original returned cap cannot have phase61 prefix18,9.
The following suffix is arbitrary and may be empty. -/
theorem returning_phase61_eighteen_nine_impossible
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (A : List Nat) (h61word : Q 61=18::9::A) : False := by
  have h61 := h 61 (by decide)
  change leftCapStep 61 0 (Q 61) (Q 62) at h61
  rw [h61word] at h61
  rcases phase61_eighteen_nine A (Q 62) h61 with h16 | h17
  · obtain ⟨A62,h62word⟩ := h16
    have h62 := h 62 (by decide)
    change leftCapStep 62 0 (Q 62) (Q 63) at h62
    rw [h62word] at h62
    obtain ⟨c,A63,h63word,hc⟩ := phase62_sixteen_nine_prefix A62 (Q 63) h62
    have h63 := h 63 (by decide)
    change leftCapStep 63 0 (Q 63) (Q 64) at h63
    rw [h63word] at h63
    obtain ⟨e,A64,h64word,he0,he1⟩ := phase63_nine_six_seven c A63 (Q 64) hc h63
    have h64 := h 64 (by decide)
    change leftCapStep 64 0 (Q 64) (Q 65) at h64
    rw [h64word] at h64
    obtain ⟨d,A65,h65word,hd0,hd1⟩ := phase64_nine_middle e A64 (Q 65) he0 he1 h64
    have h65 := h 65 (by decide)
    change leftCapStep 65 0 (Q 65) (Q 66) at h65
    rw [h65word] at h65
    obtain ⟨A66,h66word⟩ := phase65_thirteen_small d A65 (Q 66) (by omega) h65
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
  · obtain ⟨A62,h62word⟩ := h17
    have h62 := h 62 (by decide)
    change leftCapStep 62 0 (Q 62) (Q 63) at h62
    rw [h62word] at h62
    obtain ⟨A63,h63word⟩ := phase62_seventeen_zero A62 (Q 63) h62
    have h63 := h 63 (by decide)
    change leftCapStep 63 0 (Q 63) (Q 64) at h63
    rw [h63word] at h63
    exact phase63_ten_impossible A63 (Q 64) h63

/-- The complete continuation already provides this prefix on the
identical phase61 word, without selecting an independent suffix. -/
theorem nine_fifteen_port_one_impossible
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hPort : NineFifteenPortOneContinuationTrace Q) : False := by
  obtain ⟨V,B,A,N,D,X,K,E,P,J,L,n,q,hWords⟩ := hPort.2
  obtain ⟨h58,hYdef,h60,hY,hC,hJdef,hJ,hL,hPf,hYword,hCword,
    hLdef,hJlen,hLlen,hLne⟩ := hWords
  exact returning_phase61_eighteen_nine_impossible Q h L hCword

/-- The entire reviewed physical producer remains the literal first conjunct. -/
theorem returning_phase43_seven_eight_eleven_one_nine_fifteen_exclusion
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
      NineFifteenSixtyEightTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0≠15) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_nine_fifteen_sixty_eight Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone ht9 h15
  have hTrace := hKeep.2 h11 hone ht9 h15
  exact nine_fifteen_port_one_impossible Q h hTrace.1.1.1.1.1

/-- The entire reviewed physical producer remains the literal first conjunct. -/
theorem returning_phase12_two_second9_seven_eight_eleven_one_nine_fifteen_exclusion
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
      NineFifteenSixtyEightTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0≠15) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_nine_fifteen_sixty_eight Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone ht9 h15
  have hTrace := hKeep.2 h11 hone ht9 h15
  exact nine_fifteen_port_one_impossible Q h hTrace.1.1.1.1.1

#print axioms phase61_eighteen_nine
#print axioms phase62_seventeen_zero
#print axioms phase63_ten_impossible
#print axioms phase62_sixteen_nine_prefix
#print axioms phase63_nine_six_seven
#print axioms phase64_nine_middle
#print axioms phase65_thirteen_small
#print axioms returning_phase61_eighteen_nine_impossible
#print axioms nine_fifteen_port_one_impossible
#print axioms returning_phase43_seven_eight_eleven_one_nine_fifteen_exclusion
#print axioms returning_phase12_two_second9_seven_eight_eleven_one_nine_fifteen_exclusion
end PhaseFortyThreeSevenEightElevenOneNineFifteenSixtyOneExclusion
end UniformCapLeftTailDynamics
