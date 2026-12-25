import Lean.PrivateName
import P196.NeutralNineCap.EightBulkTenOpeningImages
import P196.NeutralNineCap.EightBulkElevenTail

/-! The correlated eleven branch uses its actual ten opening image.
All later scalar and physical obstructions are imported unchanged.
The returned family and its closing edge are never replaced. -/
namespace NeutralNineCap.EightBulkElevenTenTail
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingTenElevenPhaseOne" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorrelatedPredecessors
    `NeutralNineCap.EightBulkCorrelatedPredecessors.phase_one_corridor))
macro "existingTenElevenOddOne" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorrelatedPredecessors
    `NeutralNineCap.EightBulkCorrelatedPredecessors.odd_one_pair))
macro "existingTenElevenEvenTwo" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorrelatedPredecessors
    `NeutralNineCap.EightBulkCorrelatedPredecessors.even_two_pair))
macro "existingTenElevenOddThree" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorrelatedPredecessors
    `NeutralNineCap.EightBulkCorrelatedPredecessors.odd_three_pair))
macro "existingTenElevenArithmetic" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorrelatedPredecessors
    `NeutralNineCap.EightBulkCorrelatedPredecessors.arithmetic_predecessor))

private theorem ten_one_six_options (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a u : Nat) (hu : u=1 ∨ u=6)
    (hroot : word 0++R 0=P++[a,10+u,9,0,1,10,4]) :
    (u=1 ∧ (a=7 ∨ a=16)) ∨ (u=6 ∧ (a=0 ∨ a=9)) := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hr : word 0++R 0=(P++[a])++[10+u,9,0,1,10,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  obtain ⟨Q1,hQ1⟩ := EightBulkTenOpeningImages.returning_ten_first_single
    k R hk h (P++[a]) u (by omega) hr
  obtain ⟨ho,Q3,Q4,hQ3,hcQ3,hQ4,hcQ4⟩ :=
    existingTenElevenPhaseOne k R hk h Q1 u hu hQ1
  change X 0=P++[a,10+u,9,0,1,10,4] at hroot
  have ha : a≤18 := hW.source_bounded 0 (by decide) a (by rw [hroot]; simp)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := exit_bound P (C 0) (hW.low_binary 0 (by decide)) (by
    intro z hz
    apply hW.source_bounded 0 (by decide) z
    rw [hroot]
    exact List.mem_append_left [a,10+u,9,0,1,10,4] hz)
  let s := u+(a+c0)/10+(a+1)%10
  obtain ⟨V1,hV1⟩ := EightBulkTenOpeningImages.returning_ten_first_pair
    k R hk h P a u (by omega) hroot
  have h1 : X 1=V1++[s,u,10,1,2,5] := by
    simpa [s,c0,C] using hV1
  let c1 := exitCarry V1 (C 1)
  have hc1 : c1≤1 := exit_bound V1 (C 1) (hW.low_binary 1 (by decide)) (by
    intro z hz
    apply hW.source_bounded 1 (by decide) z
    rw [h1]
    exact List.mem_append_left [s,u,10,1,2,5] hz)
  have hs18 : s≤18 := hW.source_bounded 1 (by decide) s (by rw [h1]; simp)
  have hprefix1 : Q1=V1++[s] := by
    have hh : Q1++[u,10,1,2,5]=(V1++[s])++[u,10,1,2,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ1.symm.trans h1
    exact List.append_cancel_right hh
  have hqo : (u=1 ∧ (s+c1)/10=1) ∨ (u=6 ∧ (s+c1)/10=0) := by
    rw [hprefix1,exit_append] at ho
    simpa only [exitCarry,c1,C] using ho
  let q := (s+c1)/10
  have hq : q≤1 := by dsimp only [q]; omega
  let t := (s+c1)%10+s%10
  let b := 2*u+q+1
  have hb : b=4 ∨ b=13 := by dsimp only [b,q]; omega
  have hw1 := hW.window1
  rw [h1] at hw1
  obtain ⟨V2,hV2⟩ := odd_window_split V1 [s,u,10,1,2,5] (C 1) 5
  have h2 : X 2=V2++[t,b,0,3,4,10] := by
    have he := hV2.symm.trans hw1
    change V2++oddTail [s,u,10,1,2,5] c1 5=X 2++[10] at he
    rw [existingTenElevenOddOne s u c1 (by omega) hq] at he
    have hh : (V2++[t,b,0,3,4,10])++[10]=X 2++[10] := by
      simpa only [t,b,q,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry V2 (C 2)
  have hc2 : c2≤1 := exit_bound V2 (C 2) (hW.low_binary 2 (by decide)) (by
    intro z hz
    apply hW.source_bounded 2 (by decide) z
    rw [h2]
    exact List.mem_append_left [t,b,0,3,4,10] hz)
  have ht18 : t≤18 := hW.source_bounded 2 (by decide) t (by rw [h2]; simp)
  let L := b%10+(t+c2)/10+(t+b/10)%10
  have hw2 := hW.window2
  rw [h2] at hw2
  obtain ⟨V3,hV3⟩ := even_window_split V2 [b,0,3,4,10] t (C 2) 1 0 9
  have h3 : X 3=V3++[L,4,3,7,5] := by
    have he := hV3.symm.trans (by simpa only [Nat.zero_add] using hw2)
    change V3++evenTail [t,b,0,3,4,10] c2 1 0=X 3++[2] at he
    rw [existingTenElevenEvenTwo t b c2 ht18 hb hc2] at he
    have hh : (V3++[L,4,3,7,5])++[2]=X 3++[2] := by
      simpa only [L,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c3 := exitCarry V3 (C 3)
  have hc3 : c3≤1 := exit_bound V3 (C 3) (hW.low_binary 3 (by decide)) (by
    intro z hz
    apply hW.source_bounded 3 (by decide) z
    rw [h3]
    exact List.mem_append_left [L,4,3,7,5] hz)
  have hprefix3 : Q3=V3++[L] := by
    have hh : Q3++[4,3,7,5]=(V3++[L])++[4,3,7,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ3.symm.trans h3
    exact List.append_cancel_right hh
  have hcarry3 : (L+c3)/10=1 := by
    rw [hprefix3,exit_append] at hcQ3
    simpa only [exitCarry,c3,C] using hcQ3
  let A := (L+c3)%10+L%10
  have hw3 := hW.window3
  rw [h3] at hw3
  obtain ⟨V4,hV4⟩ := odd_window_split V3 [L,4,3,7,5] (C 3) 2
  have h4 : X 4=V4++[A,9,6,14,10] := by
    have he := hV4.symm.trans hw3
    change V4++oddTail [L,4,3,7,5] c3 2=X 4++[4] at he
    rw [existingTenElevenOddThree L c3 hcarry3] at he
    have hh : (V4++[A,9,6,14,10])++[4]=X 4++[4] := by
      simpa only [A,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c4 := exitCarry V4 (C 4)
  have hc4 : c4≤1 := exit_bound V4 (C 4) (hW.low_binary 4 (by decide)) (by
    intro z hz
    apply hW.source_bounded 4 (by decide) z
    rw [h4]
    exact List.mem_append_left [A,9,6,14,10] hz)
  have hprefix4 : Q4=V4++[A] := by
    have hh : Q4++[9,6,14,10]=(V4++[A])++[9,6,14,10] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ4.symm.trans h4
    exact List.append_cancel_right hh
  have hcarry4 : (A+c4)/10=1 := by
    rw [hprefix4,exit_append] at hcQ4
    simpa only [exitCarry,c4,C] using hcQ4
  exact existingTenElevenArithmetic a u c0 c1 c2 c3 c4 s t b L
    ha hc0 hc1 hc2 hc3 hc4 ht18 rfl hqo rfl rfl rfl hcarry3 hcarry4

/-- The actual ten opening preserves the correlated predecessor alternatives. -/
theorem returning_full_eleven_ten_predecessors (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat)
    (hroot : word 0++R 0=P++[a,11,9,0,1,10,4]) : a=7 ∨ a=16 := by
  have hr : word 0++R 0=P++[a,10+1,9,0,1,10,4] := by
    simpa only [Nat.reduceAdd] using hroot
  have ho := ten_one_six_options k R hk h P a 1 (Or.inl rfl) hr
  rcases ho with h1|h6
  · exact h1.2
  · omega

/-- The actual ten-root phase2 suffix meets the existing all-cut obstruction. -/
theorem returning_full_not_eleven_ten_tail (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[11,9,0,1,10,4]) : False := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hPn : P≠[] := by
    intro hz
    have hl := congrArg List.length hroot
    change (wordAt 0 0++R 0).length=(P++[11,9,0,1,10,4]).length at hl
    simp only [hz,List.length_append,EightBulkWidth.wordAt_length,List.length_cons,List.length_nil] at hl
    omega
  rcases List.eq_nil_or_concat P with hz|⟨P0,a,hP⟩
  · exact False.elim (hPn hz)
  · rw [List.concat_eq_append] at hP
    have hs0 : X 0=P0++[a,11,9,0,1,10,4] := by
      simpa only [hP,List.append_assoc,List.singleton_append] using hroot
    have haopts := returning_full_eleven_ten_predecessors
      k R hk h P0 a hs0
    have ha : a≤18 := hW.source_bounded 0 (by decide) a (by rw [hs0]; simp)
    let c0 := exitCarry P0 (C 0)
    have hc0 : c0≤1 := exit_bound P0 (C 0) (hW.low_binary 0 (by decide)) (by
      intro b hb
      apply hW.source_bounded 0 (by decide) b
      rw [hs0]
      exact List.mem_append_left [a,11,9,0,1,10,4] hb)
    have hs : 1+(a+c0)/10+(a+1)%10=9 := by
      rcases haopts with ha7|ha16
      · have hd : (a+c0)/10=0 := Nat.div_eq_of_lt (by omega)
        rw [hd,ha7] <;> rfl
      · have hd : (a+c0)/10=1 := by omega
        rw [hd,ha16] <;> rfl
    have hr1 : word 0++R 0=P0++[a,10+1,9,0,1,10,4] := by
      simpa only [Nat.reduceAdd] using hs0
    obtain ⟨P1,hP1⟩ := EightBulkTenOpeningImages.returning_ten_first_pair
      k R hk h P0 a 1 (by decide) hr1
    have hs1 : X 1=P1++[9,1,10,1,2,5] := by
      change X 1=P1++[1+(a+c0)/10+(a+1)%10,1,10,1,2,5] at hP1
      simpa only [hs] using hP1
    have hQ1 : word 1++R 1=(P1++[9])++[1,10,1,2,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hs1
    have hphase1 := existingTenElevenPhaseOne k R hk h (P1++[9]) 1 (Or.inl rfl) hQ1
    have hcQ1 : exitCarry (P1++[9]) 0=1 := by
      rcases hphase1.1 with h1|h6
      · exact h1.2
      · omega
    let c1 := exitCarry P1 (C 1)
    have hc1 : c1≤1 := exit_bound P1 (C 1) (hW.low_binary 1 (by decide)) (by
      intro b hb
      apply hW.source_bounded 1 (by decide) b
      rw [hs1]
      exact List.mem_append_left [9,1,10,1,2,5] hb)
    have hcarry : (9+c1)/10=1 := by
      rw [exit_append] at hcQ1
      simpa only [exitCarry,c1,C] using hcQ1
    have hc11 : c1=1 := by omega
    have hw1 := hW.window1
    rw [hs1] at hw1
    obtain ⟨P2,hP2⟩ := odd_window_split P1 [9,1,10,1,2,5] (C 1) 5
    have hs2 : X 2=P2++[9,4,0,3,4,10] := by
      have he := hP2.symm.trans hw1
      change P2++oddTail [9,1,10,1,2,5] c1 5=X 2++[10] at he
      rw [hc11] at he
      have hf : oddTail [9,1,10,1,2,5] 1 5=[9,4,0,3,4,10,10] := rfl
      rw [hf] at he
      have hh : (P2++[9,4,0,3,4,10])++[10]=X 2++[10] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    apply EightBulkElevenTail.phase_two_nine_four_suffix_impossible 0 R P2 hs2
    intro t _ht0 ht1
    have hcut : rightFrameAtCut 0 t=rightFrameAt t := by
      simpa only [cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero]
        using right_frame_time 0 t
    have hword : ∀ u, wordAt 0 u=word u := by
      intro u
      simpa only [cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero]
        using wordAt_time 0 u
    simpa only [hcut,hword] using
      (existingCorridorMiddleEdge k R hk h t (by omega))


/-- The free-cap statement keeps the unchanged bulk in the full prefix. -/
theorem returning_cap_not_eleven_ten_tail (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[11,9,0,1,10,4]) : False := by
  apply returning_full_not_eleven_ten_tail k R hk h (word 0++P)
  rw [hroot,List.append_assoc]

#print axioms returning_full_eleven_ten_predecessors
#print axioms returning_full_not_eleven_ten_tail
#print axioms returning_cap_not_eleven_ten_tail
end NeutralNineCap.EightBulkElevenTenTail
