import Lean.PrivateName
import P196.NeutralNineCap.EightBulkTenOpeningImages
import P196.NeutralNineCap.EightBulkThirteenPredecessors
import P196.NeutralNineCap.EightBulkEightSevenTail

/-! Transfer the thirteen branch through its actual phase1 entry.
The existing correlated proof is reused after its first-image step;
the actual returned family and complete closing edge stay unchanged. -/
namespace NeutralNineCap.EightBulkTenThirteenTail
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingTenThirteenPhaseOne" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenPredecessors
    `NeutralNineCap.EightBulkThirteenPredecessors.phase_one_three))

macro "existingTenThirteenEvenPair" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenPredecessors
    `NeutralNineCap.EightBulkThirteenPredecessors.even_two_pair))

macro "existingTenThirteenPrefixShape" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenPredecessors
    `NeutralNineCap.EightBulkThirteenPredecessors.prefix_shape))

macro "existingTenThirteenOddThree" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenPredecessors
    `NeutralNineCap.EightBulkThirteenPredecessors.odd_three_pair))

macro "existingTenThirteenEvenFour" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenPredecessors
    `NeutralNineCap.EightBulkThirteenPredecessors.even_four_pair))

macro "existingTenThirteenSelectTwelve" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenPredecessors
    `NeutralNineCap.EightBulkThirteenPredecessors.select_twelve))

/-- The actual first image already forces the forbidden phase3 row.
No root suffix or independently changed temporal row is assumed. -/
theorem returning_phase_one_large_three_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P1 : List Nat) (s : Nat) (hs3 : 3≤s)
    (hsource : word 1++R 1=P1++[s,3,10,1,2,5]) : False := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have h1 : X 1=P1++[s,3,10,1,2,5] := hsource
  let Q1 := P1++[s]
  have hQ1 : word 1++R 1=Q1++[3,10,1,2,5] := by
    simpa only [Q1,List.append_assoc,List.singleton_append] using h1
  obtain ⟨hcQ1,Q3,hQ3,hcQ3⟩ :=
    existingTenThirteenPhaseOne k R hk h Q1 hQ1
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := exit_bound P1 (C 1) (hW.low_binary 1 (by decide)) (by
    intro z hz
    apply hW.source_bounded 1 (by decide) z
    rw [h1]
    exact List.mem_append_left [s,3,10,1,2,5] hz)
  have hpref1 : Q1=P1++[s] := by
    have he : Q1++[3,10,1,2,5]=(P1++[s])++[3,10,1,2,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ1.symm.trans h1
    exact List.append_cancel_right he
  have hq1 : (s+c1)/10=0 := by
    rw [hpref1,exit_append] at hcQ1
    simpa only [exitCarry,c1,C] using hcQ1
  have hsc : s+c1<10 := by omega
  have hm : s%10=s := Nat.mod_eq_of_lt (by omega)
  have hm' : (s+c1)%10=s+c1 := Nat.mod_eq_of_lt hsc
  let t := 2*s+c1
  have hsum : s+c1+s=t := by dsimp only [t]; omega
  have hw1 := hW.window1
  rw [h1] at hw1
  obtain ⟨P2,hP2⟩ := odd_window_split P1 [s,3,10,1,2,5] (C 1) 5
  have h2 : X 2=P2++[t,7,0,3,4,10] := by
    have he := hP2.symm.trans hw1
    change P2++oddTail [s,3,10,1,2,5] c1 5=X 2++[10] at he
    have hf := existingThirteenOddPair s 3 c1 (by decide) (by omega)
    simp only [hq1,hm,hm',hsum,Nat.reduceMul,Nat.add_zero,Nat.reduceAdd] at hf
    rw [hf] at he
    have hh : (P2++[t,7,0,3,4,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := exit_bound P2 (C 2) (hW.low_binary 2 (by decide)) (by
    intro z hz
    apply hW.source_bounded 2 (by decide) z
    rw [h2]
    exact List.mem_append_left [t,7,0,3,4,10] hz)
  have ht18 : t≤18 := hW.source_bounded 2 (by decide) t (by rw [h2]; simp)
  let L := 7+(t+c2)/10+t%10
  have hw2 := hW.window2
  rw [h2] at hw2
  obtain ⟨P3,hP3⟩ := even_window_split P2 [7,0,3,4,10] t (C 2) 1 0 9
  have h3 : X 3=P3++[L,7,3,7,5] := by
    have he := hP3.symm.trans (by simpa only [Nat.zero_add] using hw2)
    change P3++evenTail [t,7,0,3,4,10] c2 1 0=X 3++[2] at he
    rw [existingTenThirteenEvenPair t c2 ht18 hc2] at he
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
  have hsmall : L+c3≤9 := by omega
  let A := 2*L+c3
  have hshape := existingTenThirteenPrefixShape s t L A c1 c2 c3 hs3 hc1 hc2 hc3 rfl ht18 rfl hsmall rfl
  have hw3 := hW.window3
  rw [h3] at hw3
  obtain ⟨P4,hP4⟩ := odd_window_split P3 [L,7,3,7,5] (C 3) 2
  have h4 : X 4=P4++[A,14,6,14,10] := by
    have he := hP4.symm.trans hw3
    change P4++oddTail [L,7,3,7,5] c3 2=X 4++[4] at he
    rw [existingTenThirteenOddThree L c3 (by omega)] at he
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
    rw [existingTenThirteenEvenFour A c4 (by omega) hA18 hc4] at he
    have hh : (P5++[A-4,11,11,6])++[5]=X 5++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hpairs := EightBulkDoubleElevenCorridor.phase_five_double_eleven_options
    0 R P5 (A-4) h5 (fun t _htlo hthi => by
      have hcut : rightFrameAtCut 0 t=rightFrameAt t := by
        simpa only [cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero]
          using right_frame_time 0 t
      have hword : ∀ u, wordAt 0 u=word u := by
        intro u
        simpa only [cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero]
          using wordAt_time 0 u
      simpa only [hcut,hword] using
        (existingCorridorMiddleEdge k R hk h t (by omega)))
  have hsel := existingTenThirteenSelectTwelve A (exitCarry P5 (lowInAt 0 5)) hshape.2.2 hA18 hpairs
  have hprefixes : c1=0 ∧ L=8 ∧ c3=0 := by
    have hL := hshape.2.1
    have hA : 2*L+c3=16 := hsel.1
    omega
  have hs3' : word 3++R 3=P3++[8,7,3,7,5] := by
    simpa only [hprefixes.2.1] using h3
  exact EightBulkEightSevenTail.returning_phase_three_eight_seven_impossible
    k R hk h P3 hs3' hprefixes.2.2

/-- The genuine ten-root first image enters that same actual corridor. -/
theorem returning_full_not_thirteen_ten_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[13,9,0,1,10,4]) : False := by
  have hPne : P≠[] := by
    intro hz
    have hl := congrArg List.length hroot
    have hb : (word 0).length=8 := by decide
    simp only [hz,List.length_append,List.length_cons,List.length_nil,hb] at hl
    omega
  obtain ⟨Q,a,hP⟩ : ∃ Q a, P=Q++[a] := by
    rcases List.eq_nil_or_concat P with hz|⟨Q,a,hQ⟩
    · exact False.elim (hPne hz)
    · exact ⟨Q,a,by simpa only [List.concat_eq_append] using hQ⟩
  have hr : word 0++R 0=Q++[a,10+3,9,0,1,10,4] := by
    simpa only [hP,Nat.reduceAdd,List.append_assoc,List.singleton_append] using hroot
  obtain ⟨P1,h1⟩ := EightBulkTenOpeningImages.returning_ten_first_pair
    k R hk h Q a 3 (by decide) hr
  exact returning_phase_one_large_three_impossible k R hk h P1
    (3+(a+exitCarry Q 1)/10+(a+1)%10) (by omega) h1

/-- Free-cap form, retaining the complete physical collar. -/
theorem returning_cap_not_thirteen_ten_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[13,9,0,1,10,4]) : False := by
  apply returning_full_not_thirteen_ten_tail k R hk h (word 0++P)
  simp only [hroot,List.append_assoc]

end NeutralNineCap.EightBulkTenThirteenTail
#print axioms NeutralNineCap.EightBulkTenThirteenTail.returning_phase_one_large_three_impossible
#print axioms NeutralNineCap.EightBulkTenThirteenTail.returning_full_not_thirteen_ten_tail
#print axioms NeutralNineCap.EightBulkTenThirteenTail.returning_cap_not_thirteen_ten_tail
