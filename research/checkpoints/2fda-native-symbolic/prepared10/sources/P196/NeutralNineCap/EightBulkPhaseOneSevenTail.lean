import Lean.PrivateName
import P196.NeutralNineCap.EightBulkSeventeenTail

/-! A phase1 entry obstruction for the same actual returned family.
No root row is replaced. The two inverse opening branches are followed
through their own prefix carries into the already proved physical
five/seven obstructions. -/
namespace NeutralNineCap.EightBulkPhaseOneSevenTail
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

macro "existingPhaseOneSevenImages" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSeventeenBranches
    `NeutralNineCap.EightBulkSeventeenBranches.phase_one_images))
macro "existingPhaseOneSevenInverse" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSeventeenRefinedPredecessors
    `NeutralNineCap.EightBulkSeventeenRefinedPredecessors.phase_two_inverse))
macro "existingPhaseOneSevenZeroInverse" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSeventeenRefinedPredecessors
    `NeutralNineCap.EightBulkSeventeenRefinedPredecessors.phase_one_zero_inverse))
macro "existingPhaseOneSevenOddDouble" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSeventeenRefinedPredecessors
    `NeutralNineCap.EightBulkSeventeenRefinedPredecessors.odd_one_double))
macro "existingPhaseOneSevenEvenNine" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSeventeenRefinedPredecessors
    `NeutralNineCap.EightBulkSeventeenRefinedPredecessors.even_two_nine))
macro "existingPhaseOneSevenThreeImage" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSeventeenSevenObstruction
    `NeutralNineCap.EightBulkSeventeenSevenObstruction.phase_three_image))
macro "existingPhaseOneSevenImagesNotSeven" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSeventeenSevenObstruction
    `NeutralNineCap.EightBulkSeventeenSevenObstruction.images_not_seven))
macro "existingPhaseOneSevenPrefixBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSeventeenSevenObstruction
    `NeutralNineCap.EightBulkSeventeenSevenObstruction.actual_prefix_bound))

private theorem actual_edge (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (t : Nat) (ht : t≤18) :
    Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t)
      (wordAt 0 (t+1)++R (t+1)) := by
  have he := existingCorridorMiddleEdge k R hk h t
    (Nat.lt_of_le_of_lt ht (by decide : 18<19))
  simpa only [wordAt_time,right_frame_time,cutShift,Nat.mul_zero,
    Nat.zero_mod,Nat.add_zero] using he

private theorem digit_carry_one (a c : Nat) (ha : a≤9) (hc : c≤1)
    (h : (a+c)/10=1) : a=9 ∧ c=1 := by omega

private theorem ten_image_is_seven (c e w D q : Nat)
    (hc : c≤1) (he : e≤1)
    (hw : w=(10+c)%10+10%10)
    (hD : D=5+(w+e)/10+(w+1)%10)
    (h : EightBulkElevenPredecessorArithmetic.Options D q) : D=7 := by
  have hm : (10+c)%10=c := by omega
  have hwc : w=c := by simpa only [hm,Nat.reduceMod,Nat.add_zero] using hw
  have hd : (w+e)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm' : (w+1)%10=w+1 := Nat.mod_eq_of_lt (by omega)
  have hD' : D=6+c := by omega
  rcases h with h5|h7|h8|h9|h10|h14 <;> omega

/-- This actual phase3 row already reaches the forbidden phase4 row.
Its prefix carry is the exit of the displayed actual prefix. -/
theorem returning_phase_three_nine_seven_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hsource : word 3++R 3=P++[9,7,7,3,7,5])
    (hcarry : exitCarry P 0=1) : False := by
  have hafter : exitCarry (P++[9]) 0=1 := by
    rw [exit_append]
    simp only [exitCarry,hcarry,Nat.reduceAdd,Nat.reduceDiv]
  obtain ⟨P4,w,_P5,_D,h4,hw,_h5,_hD⟩ :=
    existingPhaseOneSevenThreeImage k R hk h P 9 hsource hafter
  have hw9 : w=9 := by
    simpa only [hcarry,Nat.reduceAdd,Nat.reduceMod] using hw
  have hs4 : wordAt 0 4++R 4=P4++[9,15,14,6,14,10] := by
    simpa only [hw9] using h4
  exact EightBulkFiveTail.phase_four_nine_fifteen_impossible 0 R P4 hs4
    (fun t _htlo hthi => actual_edge k R hk h t hthi)

private theorem images_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (himages : EightBulkSeventeenSecondPredecessors.PhaseTwoThreeImages R) :
    False := by
  have hkeep := himages
  obtain ⟨_P2,_W,P3,S,_h2,_hW,h3,hS,_hformula,hafter⟩ := himages
  have hc3 : exitCarry P3 0≤1 :=
    existingPhaseOneSevenPrefixBound k R hk h 3 (by decide) P3 _ h3
  rcases hS with hS9|hS10
  · have hs3 : word 3++R 3=P3++[9,7,7,3,7,5] := by
      simpa only [hS9] using h3
    have hq : (9+exitCarry P3 0)/10=1 := by
      rw [hS9,exit_append] at hafter
      exact hafter
    have hc31 : exitCarry P3 0=1 := (digit_carry_one 9 _ (by decide) hc3 hq).2
    exact returning_phase_three_nine_seven_impossible k R hk h P3 hs3 hc31
  · obtain ⟨P4,w,P5,D,h4,hw,h5,hD⟩ :=
      existingPhaseOneSevenThreeImage k R hk h P3 S h3 hafter
    have hc4 : exitCarry P4 1≤1 :=
      existingPhaseOneSevenPrefixBound k R hk h 4 (by decide) P4 _ h4
    have hDlo : 5≤D := by rw [hD]; omega
    have hout := EightBulkElevenPredecessors.phase_five_eleven_predecessor_options
      0 R P5 D hDlo h5
      (fun t _htlo hthi => actual_edge k R hk h t hthi)
    have hw10 : w=(10+exitCarry P3 0)%10+10%10 := by
      simpa only [hS10] using hw
    have hD7 : D=7 := ten_image_is_seven _ _ w D _
      hc3 hc4 hw10 hD hout
    have hs5 : word 5++R 5=P5++[7,11,11,11,6] := by
      simpa only [hD7] using h5
    exact existingPhaseOneSevenImagesNotSeven k R hk h hkeep P5 hs5

/-- The actual phase1 suffix[7,10,1,2,5] is impossible in the same
positive whole-clock returned family, regardless of its root suffix.
Only actual opening rows and their own prefix exits are transported. -/
theorem returning_phase_one_seven_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (Q1 : List Nat) (hsource : word 1++R 1=Q1++[7,10,1,2,5]) : False := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  obtain ⟨hcQ1,_Q3,_hQ3,_hcQ3⟩ :=
    existingSeventeenBranchesPhaseOne k R hk h Q1 hsource
  obtain ⟨P3,h3,hcP3⟩ : ∃ P3,
      X 3=P3++[7,7,3,7,5] ∧ exitCarry P3 0=1 := by
    rcases existingPhaseOneSevenImages k R hk h Q1 hsource with h7|h8
    · exact h7
    · obtain ⟨P,hP,hcP⟩ := h8
      exact False.elim
        (EightBulkEightSevenTail.returning_phase_three_eight_seven_impossible
          k R hk h P hP hcP)
  have hQ1ne : Q1≠[] := by
    intro hz
    have hbad : (0:Nat)=1 := by simpa only [hz,exitCarry] using hcQ1
    exact Nat.zero_ne_one hbad
  obtain ⟨P1,s,hQ1⟩ : ∃ P1 s, Q1=P1++[s] := by
    rcases List.eq_nil_or_concat Q1 with hz|⟨P1,s,hP1⟩
    · exact False.elim (hQ1ne hz)
    · exact ⟨P1,s,by simpa only [List.concat_eq_append] using hP1⟩
  have h1 : X 1=P1++[s,7,10,1,2,5] := by
    simpa only [hQ1,List.append_assoc,List.singleton_append] using hsource
  have hs18 : s≤18 := hW.source_bounded 1 (by decide) s (by rw [h1]; simp)
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := exit_bound P1 (C 1) (hW.low_binary 1 (by decide)) (by
    intro z hz
    apply hW.source_bounded 1 (by decide) z
    rw [h1]
    exact List.mem_append_left [s,7,10,1,2,5] hz)
  have hq1 : (s+c1)/10=1 := by
    have hh := hcQ1
    rw [hQ1,exit_append] at hh
    simpa only [exitCarry,c1,C] using hh
  let t := (s+c1)%10+s%10
  have hw1 := hW.window1
  rw [h1] at hw1
  obtain ⟨V2,hV2⟩ := odd_window_split P1 [s,7,10,1,2,5] (C 1) 5
  have hs2 : X 2=V2++[t,16,0,3,4,10] := by
    have he := hV2.symm.trans hw1
    change V2++oddTail [s,7,10,1,2,5] c1 5=X 2++[10] at he
    have hf := existingThirteenOddPair s 7 c1 (by decide) (Nat.le_of_eq hq1)
    simp only [hq1,Nat.reduceMul,Nat.reduceAdd] at hf
    rw [hf] at he
    have hh : (V2++[t,16,0,3,4,10])++[10]=X 2++[10] := by
      simpa only [t,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have ht18 : t≤18 := hW.source_bounded 2 (by decide) t (by rw [hs2]; simp)
  let c2 := exitCarry V2 (C 2)
  have hc2 : c2≤1 := exit_bound V2 (C 2) (hW.low_binary 2 (by decide)) (by
    intro z hz
    apply hW.source_bounded 2 (by decide) z
    rw [hs2]
    exact List.mem_append_left [t,16,0,3,4,10] hz)
  let L := 6+(t+c2)/10+(t+1)%10
  have hw2 := hW.window2
  rw [hs2] at hw2
  obtain ⟨V3,hV3⟩ := even_window_split V2 [16,0,3,4,10] t (C 2) 1 0 9
  have hs3 : X 3=V3++[L,7,3,7,5] := by
    have he := hV3.symm.trans (by simpa only [Nat.zero_add] using hw2)
    change V3++evenTail [t,16,0,3,4,10] c2 1 0=X 3++[2] at he
    rw [existingSeventeenBranchesEvenTwo t c2 ht18 hc2] at he
    have hh : (V3++[L,7,3,7,5])++[2]=X 3++[2] := by
      simpa only [L,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hL7 : L=7 := by
    have he : (V3++[L])++[7,3,7,5]=(P3++[7])++[7,3,7,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hs3.symm.trans h3
    have hh := congrArg (fun A : List Nat => A.getLastD 0) (List.append_cancel_right he)
    simpa only [List.getLastD_concat] using hh
  have htcases := existingPhaseOneSevenInverse t c2 L ht18 hc2 rfl hL7
  have hP1ne : P1≠[] := by
    intro hz
    have hl := congrArg List.length h1
    have hb : (word 1).length=8 := by decide
    simp only [X,hz,List.length_append,List.length_cons,List.length_nil,hb] at hl
    omega
  obtain ⟨P0,B,hP1⟩ : ∃ P0 B, P1=P0++[B] := by
    rcases List.eq_nil_or_concat P1 with hz|⟨P0,B,hP0⟩
    · exact False.elim (hP1ne hz)
    · exact ⟨P0,B,by simpa only [List.concat_eq_append] using hP0⟩
  rcases htcases with ht0|⟨ht9,hc21⟩
  · obtain ⟨hs10,_hc10⟩ :=
      existingPhaseOneSevenZeroInverse s c1 t hs18 hc1 hq1 rfl ht0
    have h1ten : word 1++R 1=P0++[B,10,7,10,1,2,5] := by
      change X 1=P0++[B,10,7,10,1,2,5]
      simpa only [hP1,hs10,List.append_assoc,List.singleton_append] using h1
    have himages :=
      (EightBulkSeventeenSecondPredecessors.phase_one_ten_prefix_corridor
        k R hk h P0 B h1ten).2
    exact images_impossible k R hk h himages
  · let e1 := exitCarry P0 (C 1)
    have he1c : (B+e1)/10=c1 := by
      dsimp only [c1]
      rw [hP1,exit_append] <;> rfl
    have hqext : (s+(B+e1)/10)/10=1 := by
      simpa only [he1c] using hq1
    let W := (B+e1)%10+(B+s/10)%10
    have htrel : (s+c1)%10+s%10=9 := ht9
    have h1ext : X 1=P0++[B,s,7,10,1,2,5] := by
      simpa only [hP1,List.append_assoc,List.singleton_append] using h1
    have hw1ext := hW.window1
    rw [h1ext] at hw1ext
    obtain ⟨Q2,hQ2⟩ := odd_window_split P0 [B,s,7,10,1,2,5] (C 1) 5
    have hs2ext : X 2=Q2++[W,9,16,0,3,4,10] := by
      have he := hQ2.symm.trans hw1ext
      change Q2++oddTail [B,s,7,10,1,2,5] e1 5=X 2++[10] at he
      rw [existingPhaseOneSevenOddDouble B s e1 hqext] at he
      have hh : (Q2++[W,9,16,0,3,4,10])++[10]=X 2++[10] := by
        simpa only [W,he1c,htrel,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hpref2 : V2=Q2++[W] := by
      have he : V2++[9,16,0,3,4,10]=(Q2++[W])++[9,16,0,3,4,10] := by
        simpa only [ht9,List.append_assoc,List.singleton_append] using hs2.symm.trans hs2ext
      exact List.append_cancel_right he
    let e2 := exitCarry Q2 (C 2)
    have hqW : (W+e2)/10=1 := by
      have hh : exitCarry V2 (C 2)=1 := hc21
      rw [hpref2,exit_append] at hh
      simpa only [exitCarry,e2] using hh
    let S := (W+1)%10
    have hw2ext := hW.window2
    rw [hs2ext] at hw2ext
    obtain ⟨Q3,hQ3⟩ := even_window_split Q2 [9,16,0,3,4,10] W (C 2) 1 0 9
    have hs3ext : X 3=Q3++[S,7,7,3,7,5] := by
      have he := hQ3.symm.trans (by simpa only [Nat.zero_add] using hw2ext)
      change Q3++evenTail [W,9,16,0,3,4,10] e2 1 0=X 3++[2] at he
      rw [existingPhaseOneSevenEvenNine W e2 hqW] at he
      have hh : (Q3++[S,7,7,3,7,5])++[2]=X 3++[2] := by
        simpa only [S,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hpref3 : P3=Q3++[S] := by
      have he : P3++[7,7,3,7,5]=(Q3++[S])++[7,7,3,7,5] := by
        simpa only [List.append_assoc,List.singleton_append] using h3.symm.trans hs3ext
      exact List.append_cancel_right he
    have hqS : (S+exitCarry Q3 0)/10=1 := by
      rw [hpref3,exit_append] at hcP3
      exact hcP3
    have hcQ3 : exitCarry Q3 0≤1 := exit_bound Q3 0 (by decide) (by
      intro z hz
      apply hW.source_bounded 3 (by decide) z
      rw [hs3ext]
      exact List.mem_append_left [S,7,7,3,7,5] hz)
    have hSmax : S≤9 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
    obtain ⟨hS9,hcQ31⟩ := digit_carry_one S _ hSmax hcQ3 hqS
    have hs3nine : word 3++R 3=Q3++[9,7,7,3,7,5] := by
      simpa only [hS9] using hs3ext
    exact returning_phase_three_nine_seven_impossible k R hk h Q3 hs3nine hcQ31

#print axioms returning_phase_three_nine_seven_impossible
#print axioms returning_phase_one_seven_impossible
end NeutralNineCap.EightBulkPhaseOneSevenTail
