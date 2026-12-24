import Lean.PrivateName
import P196.NeutralNineCap.EightBulkSeventeenPredecessors
import P196.NeutralNineCap.EightBulkEightSevenTail

/-! An interface exposing the two correlated phase3 branches already
used in the root17 proof. The original root17 source is unchanged.
The later physical obstruction removes only its eight-seven branch. -/
namespace NeutralNineCap.EightBulkSeventeenBranches
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

macro "existingSeventeenBranchesPhaseOne" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSeventeenPredecessors
    `NeutralNineCap.EightBulkSeventeenPredecessors.phase_one_seven))
macro "existingSeventeenBranchesEvenTwo" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSeventeenPredecessors
    `NeutralNineCap.EightBulkSeventeenPredecessors.even_two_pair))
macro "existingSeventeenBranchesImages" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSeventeenPredecessors
    `NeutralNineCap.EightBulkSeventeenPredecessors.image_options))

private theorem six_lower (t c : Nat) : 6≤6+(t+c)/10+(t+1)%10 := by omega
private theorem zero_div_small (v : Nat) (h : v/10=0) : v≤9 := by omega
private theorem double_lower (L c : Nat) (h : 6≤L) : 12≤2*L+c := by omega

private theorem phase_one_images (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (Q1 : List Nat) (hQ1 : word 1++R 1=Q1++[7,10,1,2,5]) :
    (∃ P3, word 3++R 3=P3++[7,7,3,7,5] ∧ exitCarry P3 0=1) ∨
    (∃ P3, word 3++R 3=P3++[8,7,3,7,5] ∧ exitCarry P3 0=0) := by
  obtain ⟨hcQ1,Q3,hQ3,hcQ3⟩ :=
    existingSeventeenBranchesPhaseOne k R hk h Q1 hQ1
  have hn : Q1≠[] := by
    intro hz
    have hbad : (0:Nat)=1 := by simpa only [hz,exitCarry] using hcQ1
    exact Nat.zero_ne_one hbad
  rcases List.eq_nil_or_concat Q1 with hz|⟨P1,s,hP1⟩
  · exact False.elim (hn hz)
  · rw [List.concat_eq_append] at hP1
    let X : Nat → List Nat := fun t => word t++R t
    let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
    have hW : OpeningWindows X C (fun _ => 9) :=
      existingSevenTailOpeningWindows k R hk h
    have h1 : X 1=P1++[s,7,10,1,2,5] := by
      simpa only [hP1,List.append_assoc,List.singleton_append] using hQ1
    let c1 := exitCarry P1 (C 1)
    have hq1 : (s+c1)/10=1 := by
      rw [hP1,exit_append] at hcQ1
      simpa only [exitCarry,c1,C] using hcQ1
    let t := (s+c1)%10+s%10
    have hw1 := hW.window1
    rw [h1] at hw1
    obtain ⟨P2,hP2⟩ := odd_window_split P1 [s,7,10,1,2,5] (C 1) 5
    have h2 : X 2=P2++[t,16,0,3,4,10] := by
      have he := hP2.symm.trans hw1
      change P2++oddTail [s,7,10,1,2,5] c1 5=X 2++[10] at he
      have hf := existingThirteenOddPair s 7 c1 (by decide) (Nat.le_of_eq hq1)
      simp only [hq1,Nat.reduceMul,Nat.reduceAdd] at hf
      rw [hf] at he
      have hh : (P2++[t,16,0,3,4,10])++[10]=X 2++[10] := by
        simpa only [t,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    let c2 := exitCarry P2 (C 2)
    have hc2 : c2≤1 := exit_bound P2 (C 2) (hW.low_binary 2 (by decide)) (by
      intro z hz
      apply hW.source_bounded 2 (by decide) z
      rw [h2]
      exact List.mem_append_left [t,16,0,3,4,10] hz)
    have ht18 : t≤18 := hW.source_bounded 2 (by decide) t (by rw [h2]; simp)
    let L := 6+(t+c2)/10+(t+1)%10
    have hL6 : 6≤L := six_lower t c2
    have hw2 := hW.window2
    rw [h2] at hw2
    obtain ⟨P3,hP3⟩ := even_window_split P2 [16,0,3,4,10] t (C 2) 1 0 9
    have h3 : X 3=P3++[L,7,3,7,5] := by
      have he := hP3.symm.trans (by simpa only [Nat.zero_add] using hw2)
      change P3++evenTail [t,16,0,3,4,10] c2 1 0=X 3++[2] at he
      rw [existingSeventeenBranchesEvenTwo t c2 ht18 hc2] at he
      have hh : (P3++[L,7,3,7,5])++[2]=X 3++[2] := by
        simpa only [L,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    let c3 := exitCarry P3 (C 3)
    have hc3 : c3≤1 := exit_bound P3 (C 3) (hW.low_binary 3 (by decide)) (by
      intro z hz
      apply hW.source_bounded 3 (by decide) z
      rw [h3]
      exact List.mem_append_left [L,7,3,7,5] hz)
    have hpref3 : Q3=P3++[L] := by
      have he : Q3++[7,3,7,5]=(P3++[L])++[7,3,7,5] := by
        simpa only [List.append_assoc,List.singleton_append] using hQ3.symm.trans h3
      exact List.append_cancel_right he
    have hq3 : (L+c3)/10=0 := by
      rw [hpref3,exit_append] at hcQ3
      simpa only [exitCarry,c3,C] using hcQ3
    have hsmall : L+c3≤9 := zero_div_small (L+c3) hq3
    let A := 2*L+c3
    have hA12 : 12≤A := double_lower L c3 hL6
    have hw3 := hW.window3
    rw [h3] at hw3
    obtain ⟨P4,hP4⟩ := odd_window_split P3 [L,7,3,7,5] (C 3) 2
    have h4 : X 4=P4++[A,14,6,14,10] := by
      have he := hP4.symm.trans hw3
      change P4++oddTail [L,7,3,7,5] c3 2=X 4++[4] at he
      rw [existingSeventeenOddThreePair L c3 (Nat.lt_succ_of_le hsmall)] at he
      have hh : (P4++[A,14,6,14,10])++[4]=X 4++[4] := by
        simpa only [A,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hA18 : A≤18 := hW.source_bounded 4 (by decide) A (by rw [h4]; simp)
    let c4 := exitCarry P4 (C 4)
    have hc4 : c4≤1 := exit_bound P4 (C 4) (hW.low_binary 4 (by decide)) (by
      intro z hz
      apply hW.source_bounded 4 (by decide) z
      rw [h4]
      exact List.mem_append_left [A,14,6,14,10] hz)
    have hw4 := hW.window4
    rw [h4] at hw4
    obtain ⟨P5,hP5⟩ := even_window_split P4 [14,6,14,10] A (C 4) 0 4 9
    have h5 : X 5=P5++[A-4,11,11,6] := by
      have he := hP5.symm.trans hw4
      change P5++evenTail [A,14,6,14,10] c4 0 4=X 5++[5] at he
      rw [existingSeventeenEvenFourPair A c4 (Nat.le_trans (by decide : 10≤12) hA12) hA18 hc4] at he
      have hh : (P5++[A-4,11,11,6])++[5]=X 5++[5] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hsteps : ∀ t, 5≤t → t≤14 →
        Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t)
          (wordAt 0 (t+1)++R (t+1)) := by
      intro t _htlo hthi
      have he := existingCorridorMiddleEdge k R hk h t
        (Nat.lt_of_le_of_lt hthi (by decide : 14<19))
      simpa only [wordAt_time,right_frame_time,cutShift,Nat.mul_zero,
        Nat.zero_mod,Nat.add_zero] using he
    have hpairs := EightBulkDoubleElevenCorridor.phase_five_double_eleven_options
      0 R P5 (A-4) h5 hsteps
    have himages := existingSeventeenBranchesImages L A c3 (exitCarry P5 (lowInAt 0 5))
      hL6 hc3 hsmall rfl hA18 hpairs
    rcases himages with h7|h8
    · refine Or.inl ⟨P3,?_,h7.2.1⟩
      simpa only [h7.1] using h3
    · refine Or.inr ⟨P3,?_,h8.2.1⟩
      simpa only [h8.1] using h3

/-- Exact correlated phase3 alternatives for an arbitrary full root17 prefix. -/
theorem returning_full_seventeen_phase3 (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : word 0++R 0=P++[17,9,0,1,1,4]) :
    (∃ P3, word 3++R 3=P3++[7,7,3,7,5] ∧ exitCarry P3 0=1) ∨
    (∃ P3, word 3++R 3=P3++[8,7,3,7,5] ∧ exitCarry P3 0=0) := by
  have hr : word 0++R 0=P++[10+7,9,0,1,1,4] := by
    simpa only [Nat.reduceAdd] using hroot
  obtain ⟨P1,h1⟩ := existingCorrelatedFirstPrefix k R hk h P 7 (by decide) hr
  exact phase_one_images k R hk h P1 h1

/-- The complete physical continuation eliminates the eight-seven branch. -/
theorem returning_full_seventeen_seven_phase3 (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : word 0++R 0=P++[17,9,0,1,1,4]) :
    ∃ P3, word 3++R 3=P3++[7,7,3,7,5] ∧ exitCarry P3 0=1 := by
  rcases returning_full_seventeen_phase3 k R hk h P hroot with h7|h8
  · exact h7
  · obtain ⟨P3,h3,hc3⟩ := h8
    exact False.elim
      (EightBulkEightSevenTail.returning_phase_three_eight_seven_impossible
        k R hk h P3 h3 hc3)

/-- The same surviving phase3 branch for a free-cap root suffix. -/
theorem returning_cap_seventeen_seven_phase3 (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : R 0=P++[17,9,0,1,1,4]) :
    ∃ P3, word 3++R 3=P3++[7,7,3,7,5] ∧ exitCarry P3 0=1 := by
  apply returning_full_seventeen_seven_phase3 k R hk h (word 0++P)
  simp only [hroot,List.append_assoc]

#print axioms returning_full_seventeen_phase3
#print axioms returning_full_seventeen_seven_phase3
#print axioms returning_cap_seventeen_seven_phase3
end NeutralNineCap.EightBulkSeventeenBranches
