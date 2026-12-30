import CompactFiveFlagBoundary
import CompactPositiveRows
import Lean.PrivateName

/-! Two exceptional original zero-cut five-flag windows. The source row
length hypotheses are on the SAME original compactRun history at time24 or44.
Positive-row boundedness and symmetry are supplied by CompactPositiveRows. -/
namespace Rec0Rotation.CompactExceptionalFlagWindows
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

macro "bfInlet" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactFiveFlagBoundary
    `Rec0Rotation.CompactFiveFlagBoundary.inlet))

macro "bfInletBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactFiveFlagBoundary
    `Rec0Rotation.CompactFiveFlagBoundary.inlet_bound))

macro "bfInletSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactFiveFlagBoundary
    `Rec0Rotation.CompactFiveFlagBoundary.inlet_succ))

macro "bfInletZero" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactFiveFlagBoundary
    `Rec0Rotation.CompactFiveFlagBoundary.inlet_zero))

macro "bfValueBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactFiveFlagBoundary
    `Rec0Rotation.CompactFiveFlagBoundary.value_bound))

macro "bfMirror" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactFiveFlagBoundary
    `Rec0Rotation.CompactFiveFlagBoundary.mirror_value))

macro "bfHeadValue" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactFiveFlagBoundary
    `Rec0Rotation.CompactFiveFlagBoundary.head_value))

macro "bfTailLength" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactFiveFlagBoundary
    `Rec0Rotation.CompactFiveFlagBoundary.tail_length))

macro "bfOutgoing" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactFiveFlagBoundary
    `Rec0Rotation.CompactFiveFlagBoundary.outgoing_at_head))

macro "bfPairHead" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactFiveFlagBoundary
    `Rec0Rotation.CompactFiveFlagBoundary.normalized_pair_head))

macro "bfTailHead" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactFiveFlagBoundary
    `Rec0Rotation.CompactFiveFlagBoundary.normalized_tail_head))

macro "bfAppendHead" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactFiveFlagBoundary
    `Rec0Rotation.CompactFiveFlagBoundary.normalized_append_head))

macro "bfNext" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactFiveFlagBoundary
    `Rec0Rotation.CompactFiveFlagBoundary.original_next))

macro "bfNormValue" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactFiveFlagBoundary
    `Rec0Rotation.CompactFiveFlagBoundary.norm_value))

private theorem tail_pair_head (P : List Nat) (c : Nat)
    (hs : P.reverse = P) (hl : 2 ≤ P.length) :
    gv (pairs (norm 10 P c).1.tail) 0 =
      (gv P 1 + (gv P 0+c)/10)%10 +
        (gv P 0 + (gv P 1+bfInlet P c (P.length-2))/10)%10 := by
  have hi : bfInlet P c 1 = (gv P 0+c)/10 := by
    simpa only [bfInletZero] using bfInletSucc P c 0 (by omega)
  have hm0 : gv P (P.length-1) = gv P 0 := by
    simpa only [Nat.sub_zero] using bfMirror P hs 0 (by omega)
  have hm1 : gv P (P.length-2) = gv P 1 := by
    have h := bfMirror P hs 1 (by omega)
    have he : P.length-1-1 = P.length-2 := by omega
    simpa only [he] using h
  have hend : bfInlet P c (P.length-1) =
      (gv P 1+bfInlet P c (P.length-2))/10 := by
    have h := bfInletSucc P c (P.length-2) (by omega)
    have he : P.length-2+1 = P.length-1 := by omega
    simpa only [he, hm1] using h
  have h := bfTailHead P c hl
  simpa only [hi, hm0, hend] using h

private theorem scalar_twenty_four (a beta X r Y q Z s : Nat)
    (ha : a ≤ 18) (hb : beta ≤ 1) (hr : r ≤ 1)
    (hq : q ≤ 1) (hs : s ≤ 1) (hYb : Y ≤ 18)
    (hX : X = (a+1)%10+4+(a+beta)/10)
    (hY : Y = X%10+(X+r)%10) (o1 : (X+r)/10 = 0)
    (o2 : (Y+q)/10 = 1) (hZ : Z = (Y+1)%10+6)
    (hW : 9 = Z%10+(Z+s)%10) (o3 : (Z+s)/10 = 1) :
    ((X = 6 ∧ Y = 12 ∧ Z = 9 ∧ (a = 1 ∨ a = 10) ∧ r = 0) ∨
      (X = 8 ∧ Y = 17 ∧ Z = 14 ∧ (a = 3 ∨ a = 12) ∧ r = 1)) ∧
      s = 1 := by
  have hquot : (a+beta)/10 ≤ 1 := by omega
  have hXb : 4 ≤ X ∧ X ≤ 14 := by omega
  have hYlo : 9 ≤ Y := by omega
  have hZb : 6 ≤ Z ∧ Z ≤ 15 := by omega
  have hZsplit : Z = 9 ∨ Z = 14 := by omega
  rcases hZsplit with hZ9 | hZ14
  · have hs1 : s = 1 := by omega
    have hY12 : Y = 12 := by omega
    have hX6 : X = 6 := by omega
    have hr0 : r = 0 := by omega
    have ha' : a = 1 ∨ a = 10 := by
      have hqa_bound : (a+1)/10 ≤ 1 := by omega
      have hqa : (a+1)/10 = 0 ∨ (a+1)/10 = 1 := by omega
      have hqb : (a+beta)/10 = 0 ∨ (a+beta)/10 = 1 := by omega
      have hmoda := Nat.mod_add_div (a+1) 10
      have hmodb := Nat.mod_add_div (a+beta) 10
      have hremb : (a+beta)%10 < 10 := Nat.mod_lt _ (by omega)
      rcases hqa with hqa | hqa <;> rcases hqb with hqb | hqb
      all_goals
        simp only [hqa, hqb, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at hmoda hmodb hX
        omega
    exact ⟨Or.inl ⟨hX6,hY12,hZ9,ha',hr0⟩,hs1⟩
  · have hs1 : s = 1 := by omega
    have hY17 : Y = 17 := by omega
    have hX8 : X = 8 := by omega
    have hr1 : r = 1 := by omega
    have ha' : a = 3 ∨ a = 12 := by
      have hqa_bound : (a+1)/10 ≤ 1 := by omega
      have hqa : (a+1)/10 = 0 ∨ (a+1)/10 = 1 := by omega
      have hqb : (a+beta)/10 = 0 ∨ (a+beta)/10 = 1 := by omega
      have hmoda := Nat.mod_add_div (a+1) 10
      have hmodb := Nat.mod_add_div (a+beta) 10
      have hremb : (a+beta)%10 < 10 := Nat.mod_lt _ (by omega)
      rcases hqa with hqa | hqa <;> rcases hqb with hqb | hqb
      all_goals
        simp only [hqa, hqb, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at hmoda hmodb hX
        omega
    exact ⟨Or.inr ⟨hX8,hY17,hZ14,ha',hr1⟩,hs1⟩

private theorem scalar_forty_four (a beta X r Y q Z s : Nat)
    (ha : a ≤ 18) (hb : beta ≤ 1) (hr : r ≤ 1)
    (hq : q ≤ 1) (hs : s ≤ 1) (hYb : Y ≤ 18)
    (hX : X = a%10+3+(a+beta)/10)
    (hY : Y = (X+1)%10+(X+r)%10) (o1 : (X+r)/10 = 0)
    (o2 : (Y+q)/10 = 1) (hZ : Z = Y%10+4)
    (hW : 7 = (Z+1)%10+(Z+s)%10) (o3 : (Z+s)/10 = 1) :
    ((X = 4 ∧ (a = 1 ∨ a = 10)) ∨
      (X = 9 ∧ (a = 6 ∨ a = 15))) ∧
      Y = 9 ∧ Z = 13 ∧ r = 0 ∧ s = 0 := by
  have hquot : (a+beta)/10 ≤ 1 := by omega
  have hXb : 3 ≤ X ∧ X ≤ 13 := by omega
  have hYlo : 9 ≤ Y := by omega
  have hZb : 4 ≤ Z ∧ Z ≤ 13 := by omega
  have hZ13 : Z = 13 := by omega
  have hs0 : s = 0 := by omega
  have hY9 : Y = 9 := by omega
  have hr0 : r = 0 := by omega
  have hXsplit : X = 4 ∨ X = 9 := by omega
  refine ⟨?_,hY9,hZ13,hr0,hs0⟩
  rcases hXsplit with hX4 | hX9
  · have ha' : a = 1 ∨ a = 10 := by
      have hqa_bound : (a)/10 ≤ 1 := by omega
      have hqa : (a)/10 = 0 ∨ (a)/10 = 1 := by omega
      have hqb : (a+beta)/10 = 0 ∨ (a+beta)/10 = 1 := by omega
      have hmoda := Nat.mod_add_div (a) 10
      have hmodb := Nat.mod_add_div (a+beta) 10
      have hremb : (a+beta)%10 < 10 := Nat.mod_lt _ (by omega)
      rcases hqa with hqa | hqa <;> rcases hqb with hqb | hqb
      all_goals
        simp only [hqa, hqb, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at hmoda hmodb hX
        omega
    exact Or.inl ⟨hX4,ha'⟩
  · have ha' : a = 6 ∨ a = 15 := by
      have hqa_bound : (a)/10 ≤ 1 := by omega
      have hqa : (a)/10 = 0 ∨ (a)/10 = 1 := by omega
      have hqb : (a+beta)/10 = 0 ∨ (a+beta)/10 = 1 := by omega
      have hmoda := Nat.mod_add_div (a) 10
      have hmodb := Nat.mod_add_div (a+beta) 10
      have hremb : (a+beta)%10 < 10 := Nat.mod_lt _ (by omega)
      rcases hqa with hqa | hqa <;> rcases hqb with hqb | hqb
      all_goals
        simp only [hqa, hqb, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at hmoda hmodb hX
        omega
    exact Or.inr ⟨hX9,ha'⟩

private theorem window_twenty_four (C0 C1 C2 C3 C4 : List Nat)
    (hs0 : C0.reverse = C0) (hs1 : C1.reverse = C1)
    (hs2 : C2.reverse = C2) (hs3 : C3.reverse = C3)
    (hs4 : C4.reverse = C4)
    (hb0 : Bounded C0) (hb1 : Bounded C1)
    (hb2 : Bounded C2) (hb3 : Bounded C3)
    (hl0 : 4 ≤ C0.length)
    (s0 : C1 = pairs (norm 10 C0 1).1.tail)
    (s1 : C2 = pairs (norm 10 C1 0).1)
    (s2 : C3 = pairs ((norm 10 C2 1).1 ++ [6]))
    (s3 : C4 = pairs (norm 10 C3 0).1)
    (o0 : (norm 10 C0 1).2 = 1)
    (d0 : (norm 10 C0 1).1.head? = some 5)
    (o1 : (norm 10 C1 0).2 = 0)
    (o2 : (norm 10 C2 1).2 = 1)
    (o3 : (norm 10 C3 0).2 = 1)
    (o4 : (norm 10 C4 1).2 = 0)
    (d4 : (norm 10 C4 1).1.head? = some 0) :
    (([gv C0 0,gv C1 0,gv C2 0,gv C3 0,gv C4 0] = [14,6,12,9,9] ∧
        (gv C0 1 = 1 ∨ gv C0 1 = 10) ∧ bfInlet C1 0 (C1.length-1) = 0) ∨
      ([gv C0 0,gv C1 0,gv C2 0,gv C3 0,gv C4 0] = [14,8,17,14,9] ∧
        (gv C0 1 = 3 ∨ gv C0 1 = 12) ∧ bfInlet C1 0 (C1.length-1) = 1)) ∧
      bfInlet C3 0 (C3.length-1) = 1 := by
  have l1 : C1.length = C0.length-1 := by
    rw [s0, length_pairs, bfTailLength, norm_length]
  have l2 : C2.length = C1.length := by rw [s1, length_pairs, norm_length]
  have l3 : C3.length = C2.length+1 := by
    simpa only [length_pairs, List.length_append, norm_length,
      List.length_singleton] using congrArg List.length s2
  have l4 : C4.length = C3.length := by rw [s3, length_pairs, norm_length]
  have hh0 := bfValueBound C0 0 hb0
  have hz0 := bfInletBound C0 1 (C0.length-1) hb0 (by decide)
  have hout0 := bfOutgoing C0 1 hs0 (by omega)
  have hhead0 := bfHeadValue (norm 10 C0 1).1 5 d0
  rw [bfNormValue C0 1 0 (by omega), bfInletZero] at hhead0
  have h14 : gv C0 0 = 14 := by omega
  have hb := bfInletBound C0 1 (C0.length-2) hb0 (by decide)
  have ha := bfValueBound C0 1 hb0
  have hk : (gv C0 1+bfInlet C0 1 (C0.length-2))/10 ≤ 1 := by omega
  have hX : gv C1 0 = (gv C0 1+1)%10+4+
      (gv C0 1+bfInlet C0 1 (C0.length-2))/10 := by
    have h := tail_pair_head C0 1 hs0 (by omega)
    rw [h14, show (14+1)/10 = 1 by decide] at h
    have hm : (14+(gv C0 1+bfInlet C0 1 (C0.length-2))/10)%10 =
        4+(gv C0 1+bfInlet C0 1 (C0.length-2))/10 := by omega
    rw [hm] at h
    rw [s0]
    omega
  have hY : gv C2 0 = gv C1 0%10+
      (gv C1 0+bfInlet C1 0 (C1.length-1))%10 := by
    rw [s1]
    simpa only [Nat.add_zero] using bfPairHead C1 0 hs1 (by omega)
  have ho1 : (gv C1 0+bfInlet C1 0 (C1.length-1))/10 = 0 :=
    (bfOutgoing C1 0 hs1 (by omega)).symm.trans o1
  have ho2 : (gv C2 0+bfInlet C2 1 (C2.length-1))/10 = 1 :=
    (bfOutgoing C2 1 hs2 (by omega)).symm.trans o2
  have hZ : gv C3 0 = (gv C2 0+1)%10+6 := by
    rw [s2]
    exact bfAppendHead C2 1 6 (by omega)
  have hW : gv C4 0 = gv C3 0%10+
      (gv C3 0+bfInlet C3 0 (C3.length-1))%10 := by
    rw [s3]
    simpa only [Nat.add_zero] using bfPairHead C3 0 hs3 (by omega)
  have ho3 : (gv C3 0+bfInlet C3 0 (C3.length-1))/10 = 1 :=
    (bfOutgoing C3 0 hs3 (by omega)).symm.trans o3
  have hout4 := bfOutgoing C4 1 hs4 (by omega)
  have hhead4 := bfHeadValue (norm 10 C4 1).1 0 d4
  rw [bfNormValue C4 1 0 (by omega), bfInletZero] at hhead4
  have h9 : gv C4 0 = 9 := by omega
  rw [h9] at hW
  obtain ⟨hcases,hs⟩ := scalar_twenty_four
    (gv C0 1) (bfInlet C0 1 (C0.length-2))
    (gv C1 0) (bfInlet C1 0 (C1.length-1))
    (gv C2 0) (bfInlet C2 1 (C2.length-1))
    (gv C3 0) (bfInlet C3 0 (C3.length-1))
    ha hb
    (bfInletBound C1 0 _ hb1 (by decide))
    (bfInletBound C2 1 _ hb2 (by decide))
    (bfInletBound C3 0 _ hb3 (by decide))
    (bfValueBound C2 0 hb2) hX hY ho1 ho2 hZ hW ho3
  refine ⟨?_,hs⟩
  rcases hcases with ⟨hx,hy,hz,ha',hr⟩ | ⟨hx,hy,hz,ha',hr⟩
  · exact Or.inl ⟨by simp only [h14,hx,hy,hz,h9],ha',hr⟩
  · exact Or.inr ⟨by simp only [h14,hx,hy,hz,h9],ha',hr⟩

private theorem window_forty_four (C0 C1 C2 C3 C4 : List Nat)
    (hs0 : C0.reverse = C0) (hs1 : C1.reverse = C1)
    (hs2 : C2.reverse = C2) (hs3 : C3.reverse = C3)
    (hs4 : C4.reverse = C4)
    (hb0 : Bounded C0) (hb1 : Bounded C1)
    (hb2 : Bounded C2) (hb3 : Bounded C3)
    (hl0 : 4 ≤ C0.length)
    (s0 : C1 = pairs (norm 10 C0 1).1.tail)
    (s1 : C2 = pairs (norm 10 C1 1).1)
    (s2 : C3 = pairs ((norm 10 C2 0).1 ++ [4]))
    (s3 : C4 = pairs (norm 10 C3 1).1)
    (o0 : (norm 10 C0 1).2 = 0)
    (d0 : (norm 10 C0 1).1.head? = some 4)
    (o1 : (norm 10 C1 1).2 = 0)
    (o2 : (norm 10 C2 0).2 = 1)
    (o3 : (norm 10 C3 1).2 = 1)
    (o4 : (norm 10 C4 0).2 = 0)
    (d4 : (norm 10 C4 0).1.head? = some 7) :
    (([gv C0 0,gv C1 0,gv C2 0,gv C3 0,gv C4 0] = [3,4,9,13,7] ∧
        (gv C0 1 = 1 ∨ gv C0 1 = 10)) ∨
      ([gv C0 0,gv C1 0,gv C2 0,gv C3 0,gv C4 0] = [3,9,9,13,7] ∧
        (gv C0 1 = 6 ∨ gv C0 1 = 15))) ∧
      bfInlet C1 1 (C1.length-1) = 0 ∧
      bfInlet C3 1 (C3.length-1) = 0 := by
  have l1 : C1.length = C0.length-1 := by
    rw [s0, length_pairs, bfTailLength, norm_length]
  have l2 : C2.length = C1.length := by rw [s1, length_pairs, norm_length]
  have l3 : C3.length = C2.length+1 := by
    simpa only [length_pairs, List.length_append, norm_length,
      List.length_singleton] using congrArg List.length s2
  have l4 : C4.length = C3.length := by rw [s3, length_pairs, norm_length]
  have hh0 := bfValueBound C0 0 hb0
  have hz0 := bfInletBound C0 1 (C0.length-1) hb0 (by decide)
  have hout0 := bfOutgoing C0 1 hs0 (by omega)
  have hhead0 := bfHeadValue (norm 10 C0 1).1 4 d0
  rw [bfNormValue C0 1 0 (by omega), bfInletZero] at hhead0
  have h3 : gv C0 0 = 3 := by omega
  have hb := bfInletBound C0 1 (C0.length-2) hb0 (by decide)
  have ha := bfValueBound C0 1 hb0
  have hk : (gv C0 1+bfInlet C0 1 (C0.length-2))/10 ≤ 1 := by omega
  have hX : gv C1 0 = gv C0 1%10+3+
      (gv C0 1+bfInlet C0 1 (C0.length-2))/10 := by
    have h := tail_pair_head C0 1 hs0 (by omega)
    rw [h3, show (3+1)/10 = 0 by decide, Nat.add_zero] at h
    have hm : (3+(gv C0 1+bfInlet C0 1 (C0.length-2))/10)%10 =
        3+(gv C0 1+bfInlet C0 1 (C0.length-2))/10 := by omega
    rw [hm] at h
    rw [s0]
    omega
  have hY : gv C2 0 = (gv C1 0+1)%10+
      (gv C1 0+bfInlet C1 1 (C1.length-1))%10 := by
    rw [s1]
    exact bfPairHead C1 1 hs1 (by omega)
  have ho1 : (gv C1 0+bfInlet C1 1 (C1.length-1))/10 = 0 :=
    (bfOutgoing C1 1 hs1 (by omega)).symm.trans o1
  have ho2 : (gv C2 0+bfInlet C2 0 (C2.length-1))/10 = 1 :=
    (bfOutgoing C2 0 hs2 (by omega)).symm.trans o2
  have hZ : gv C3 0 = gv C2 0%10+4 := by
    rw [s2]
    simpa only [Nat.add_zero] using bfAppendHead C2 0 4 (by omega)
  have hW : gv C4 0 = (gv C3 0+1)%10+
      (gv C3 0+bfInlet C3 1 (C3.length-1))%10 := by
    rw [s3]
    exact bfPairHead C3 1 hs3 (by omega)
  have ho3 : (gv C3 0+bfInlet C3 1 (C3.length-1))/10 = 1 :=
    (bfOutgoing C3 1 hs3 (by omega)).symm.trans o3
  have hout4 := bfOutgoing C4 0 hs4 (by omega)
  have hhead4 := bfHeadValue (norm 10 C4 0).1 7 d4
  rw [bfNormValue C4 0 0 (by omega), bfInletZero, Nat.add_zero] at hhead4
  have h7 : gv C4 0 = 7 := by omega
  rw [h7] at hW
  obtain ⟨hcases,hy,hz,hr,hs⟩ := scalar_forty_four
    (gv C0 1) (bfInlet C0 1 (C0.length-2))
    (gv C1 0) (bfInlet C1 1 (C1.length-1))
    (gv C2 0) (bfInlet C2 0 (C2.length-1))
    (gv C3 0) (bfInlet C3 1 (C3.length-1))
    ha hb
    (bfInletBound C1 1 _ hb1 (by decide))
    (bfInletBound C2 0 _ hb2 (by decide))
    (bfInletBound C3 1 _ hb3 (by decide))
    (bfValueBound C2 0 hb2) hX hY ho1 ho2 hZ hW ho3
  refine ⟨?_,hr,hs⟩
  rcases hcases with ⟨hx,ha'⟩ | ⟨hx,ha'⟩
  · exact Or.inl ⟨by simp only [h3,hx,hy,hz,h7],ha'⟩
  · exact Or.inr ⟨by simp only [h3,hx,hy,hz,h7],ha'⟩

private theorem port_24 :
    donorPort 0 24 = ({lo := 1, hi := 1, delay := 5} : W20Spatial.Port) := by
  decide +kernel

private theorem port_25 :
    donorPort 0 25 = ({lo := 0, hi := 0, delay := 0} : W20Spatial.Port) := by
  decide +kernel

private theorem port_26 :
    donorPort 0 26 = ({lo := 1, hi := 1, delay := 6} : W20Spatial.Port) := by
  decide +kernel

private theorem port_27 :
    donorPort 0 27 = ({lo := 0, hi := 1, delay := 0} : W20Spatial.Port) := by
  decide +kernel

private theorem port_28 :
    donorPort 0 28 = ({lo := 1, hi := 0, delay := 0} : W20Spatial.Port) := by
  decide +kernel

private theorem port_44 :
    donorPort 0 44 = ({lo := 1, hi := 0, delay := 4} : W20Spatial.Port) := by
  decide +kernel

private theorem port_45 :
    donorPort 0 45 = ({lo := 1, hi := 0, delay := 0} : W20Spatial.Port) := by
  decide +kernel

private theorem port_46 :
    donorPort 0 46 = ({lo := 0, hi := 1, delay := 4} : W20Spatial.Port) := by
  decide +kernel

private theorem port_47 :
    donorPort 0 47 = ({lo := 1, hi := 1, delay := 0} : W20Spatial.Port) := by
  decide +kernel

private theorem port_48 :
    donorPort 0 48 = ({lo := 0, hi := 0, delay := 7} : W20Spatial.Port) := by
  decide +kernel

private theorem flag_of_prefix (C : List Nat) (N t : Nat)
    (hf : (compactRun 0 C N).2 = true) (ht : t < N) :
    compactOK t (donorPort 0 t) (compactRun 0 C t).1 = true := by
  apply (compactOK_iff 0 t _).mpr
  simpa only [compactRun_fst] using (compactRun_snd 0 C N).mp hf t ht

/-- Original flags through time28 force exactly two correlated exceptional
head branches. Bounds and symmetry come from the positive-row supplier. -/
theorem compact_zero_window_twenty_four
    (C : List Nat) (hl : 4 ≤ (compactRun 0 C 24).1.length)
    (hf : (compactRun 0 C 29).2 = true) :
    (([gv (compactRun 0 C 24).1 0,gv (compactRun 0 C 25).1 0,
        gv (compactRun 0 C 26).1 0,gv (compactRun 0 C 27).1 0,
        gv (compactRun 0 C 28).1 0] = [14,6,12,9,9] ∧
        (gv (compactRun 0 C 24).1 1 = 1 ∨ gv (compactRun 0 C 24).1 1 = 10) ∧
        (norm 10 ((compactRun 0 C 25).1.take
          ((compactRun 0 C 25).1.length-1)) 0).2 = 0) ∨
      ([gv (compactRun 0 C 24).1 0,gv (compactRun 0 C 25).1 0,
        gv (compactRun 0 C 26).1 0,gv (compactRun 0 C 27).1 0,
        gv (compactRun 0 C 28).1 0] = [14,8,17,14,9] ∧
        (gv (compactRun 0 C 24).1 1 = 3 ∨ gv (compactRun 0 C 24).1 1 = 12) ∧
        (norm 10 ((compactRun 0 C 25).1.take
          ((compactRun 0 C 25).1.length-1)) 0).2 = 1)) ∧
      (norm 10 ((compactRun 0 C 27).1.take
        ((compactRun 0 C 27).1.length-1)) 0).2 = 1 := by
  generalize hC0 : (compactRun 0 C 24).1 = C0
  generalize hC1 : (compactRun 0 C 25).1 = C1
  generalize hC2 : (compactRun 0 C 26).1 = C2
  generalize hC3 : (compactRun 0 C 27).1 = C3
  generalize hC4 : (compactRun 0 C 28).1 = C4
  have hl0 : 4 ≤ C0.length := by simpa only [hC0] using hl
  have v0 : Bounded C0 ∧ C0.reverse = C0 := by
    simpa only [hC0] using
      Rec0Rotation.CompactPositiveRows.compactRun_positive_rows 0 C 23
  have v1 : Bounded C1 ∧ C1.reverse = C1 := by
    simpa only [hC1] using
      Rec0Rotation.CompactPositiveRows.compactRun_positive_rows 0 C 24
  have v2 : Bounded C2 ∧ C2.reverse = C2 := by
    simpa only [hC2] using
      Rec0Rotation.CompactPositiveRows.compactRun_positive_rows 0 C 25
  have v3 : Bounded C3 ∧ C3.reverse = C3 := by
    simpa only [hC3] using
      Rec0Rotation.CompactPositiveRows.compactRun_positive_rows 0 C 26
  have v4 : Bounded C4 ∧ C4.reverse = C4 := by
    simpa only [hC4] using
      Rec0Rotation.CompactPositiveRows.compactRun_positive_rows 0 C 27
  have s0 : C1 = pairs (norm 10 C0 1).1.tail := by
    have h := bfNext C 24
    rw [hC1,hC0] at h
    simpa only [compactStep,port_24,show 24%4 = 0 by decide,if_true] using h
  have s1 : C2 = pairs (norm 10 C1 0).1 := by
    have h := bfNext C 25
    rw [hC2,hC1] at h
    simpa only [compactStep,port_25,show 25%4 ≠ 0 by decide,
      show 25%2 ≠ 0 by decide,if_false] using h
  have s2 : C3 = pairs ((norm 10 C2 1).1 ++ [6]) := by
    have h := bfNext C 26
    rw [hC3,hC2] at h
    simpa only [compactStep,port_26,show 26%4 ≠ 0 by decide,
      show 26%2 = 0 by decide,if_false,if_true] using h
  have s3 : C4 = pairs (norm 10 C3 0).1 := by
    have h := bfNext C 27
    rw [hC4,hC3] at h
    simpa only [compactStep,port_27,show 27%4 ≠ 0 by decide,
      show 27%2 ≠ 0 by decide,if_false] using h
  have f0 : (norm 10 C0 1).2 = 1 ∧ (norm 10 C0 1).1.head? = some 5 := by
    have h := flag_of_prefix C 29 24 hf (by decide)
    rw [hC0] at h
    simpa only [port_24,compactOK,show 24%4 = 0 by decide,
      if_true,Bool.and_eq_true,decide_eq_true_eq] using h
  have f1 : (norm 10 C1 0).2 = 0 := by
    have h := flag_of_prefix C 29 25 hf (by decide)
    rw [hC1] at h
    simpa only [port_25,compactOK,show 25%4 ≠ 0 by decide,
      if_false,Bool.and_true,decide_eq_true_eq] using h
  have f2 : (norm 10 C2 1).2 = 1 := by
    have h := flag_of_prefix C 29 26 hf (by decide)
    rw [hC2] at h
    simpa only [port_26,compactOK,show 26%4 ≠ 0 by decide,
      if_false,Bool.and_true,decide_eq_true_eq] using h
  have f3 : (norm 10 C3 0).2 = 1 := by
    have h := flag_of_prefix C 29 27 hf (by decide)
    rw [hC3] at h
    simpa only [port_27,compactOK,show 27%4 ≠ 0 by decide,
      if_false,Bool.and_true,decide_eq_true_eq] using h
  have f4 : (norm 10 C4 1).2 = 0 ∧ (norm 10 C4 1).1.head? = some 0 := by
    have h := flag_of_prefix C 29 28 hf (by decide)
    rw [hC4] at h
    simpa only [port_28,compactOK,show 28%4 = 0 by decide,
      if_true,Bool.and_eq_true,decide_eq_true_eq] using h
  have h := window_twenty_four C0 C1 C2 C3 C4
    v0.2 v1.2 v2.2 v3.2 v4.2 v0.1 v1.1 v2.1 v3.1 hl0
    s0 s1 s2 s3 f0.1 f0.2 f1 f2 f3 f4.1 f4.2
  simpa only [bfInlet,entering] using h

/-- Original flags through time48 force the two time45 head alternatives
and their actual source-second and pre-final-carry restrictions. -/
theorem compact_zero_window_forty_four
    (C : List Nat) (hl : 4 ≤ (compactRun 0 C 44).1.length)
    (hf : (compactRun 0 C 49).2 = true) :
    (([gv (compactRun 0 C 44).1 0,gv (compactRun 0 C 45).1 0,
        gv (compactRun 0 C 46).1 0,gv (compactRun 0 C 47).1 0,
        gv (compactRun 0 C 48).1 0] = [3,4,9,13,7] ∧
        (gv (compactRun 0 C 44).1 1 = 1 ∨ gv (compactRun 0 C 44).1 1 = 10)) ∨
      ([gv (compactRun 0 C 44).1 0,gv (compactRun 0 C 45).1 0,
        gv (compactRun 0 C 46).1 0,gv (compactRun 0 C 47).1 0,
        gv (compactRun 0 C 48).1 0] = [3,9,9,13,7] ∧
        (gv (compactRun 0 C 44).1 1 = 6 ∨ gv (compactRun 0 C 44).1 1 = 15))) ∧
      (norm 10 ((compactRun 0 C 45).1.take
        ((compactRun 0 C 45).1.length-1)) 1).2 = 0 ∧
      (norm 10 ((compactRun 0 C 47).1.take
        ((compactRun 0 C 47).1.length-1)) 1).2 = 0 := by
  generalize hC0 : (compactRun 0 C 44).1 = C0
  generalize hC1 : (compactRun 0 C 45).1 = C1
  generalize hC2 : (compactRun 0 C 46).1 = C2
  generalize hC3 : (compactRun 0 C 47).1 = C3
  generalize hC4 : (compactRun 0 C 48).1 = C4
  have hl0 : 4 ≤ C0.length := by simpa only [hC0] using hl
  have v0 : Bounded C0 ∧ C0.reverse = C0 := by
    simpa only [hC0] using
      Rec0Rotation.CompactPositiveRows.compactRun_positive_rows 0 C 43
  have v1 : Bounded C1 ∧ C1.reverse = C1 := by
    simpa only [hC1] using
      Rec0Rotation.CompactPositiveRows.compactRun_positive_rows 0 C 44
  have v2 : Bounded C2 ∧ C2.reverse = C2 := by
    simpa only [hC2] using
      Rec0Rotation.CompactPositiveRows.compactRun_positive_rows 0 C 45
  have v3 : Bounded C3 ∧ C3.reverse = C3 := by
    simpa only [hC3] using
      Rec0Rotation.CompactPositiveRows.compactRun_positive_rows 0 C 46
  have v4 : Bounded C4 ∧ C4.reverse = C4 := by
    simpa only [hC4] using
      Rec0Rotation.CompactPositiveRows.compactRun_positive_rows 0 C 47
  have s0 : C1 = pairs (norm 10 C0 1).1.tail := by
    have h := bfNext C 44
    rw [hC1,hC0] at h
    simpa only [compactStep,port_44,show 44%4 = 0 by decide,if_true] using h
  have s1 : C2 = pairs (norm 10 C1 1).1 := by
    have h := bfNext C 45
    rw [hC2,hC1] at h
    simpa only [compactStep,port_45,show 45%4 ≠ 0 by decide,
      show 45%2 ≠ 0 by decide,if_false] using h
  have s2 : C3 = pairs ((norm 10 C2 0).1 ++ [4]) := by
    have h := bfNext C 46
    rw [hC3,hC2] at h
    simpa only [compactStep,port_46,show 46%4 ≠ 0 by decide,
      show 46%2 = 0 by decide,if_false,if_true] using h
  have s3 : C4 = pairs (norm 10 C3 1).1 := by
    have h := bfNext C 47
    rw [hC4,hC3] at h
    simpa only [compactStep,port_47,show 47%4 ≠ 0 by decide,
      show 47%2 ≠ 0 by decide,if_false] using h
  have f0 : (norm 10 C0 1).2 = 0 ∧ (norm 10 C0 1).1.head? = some 4 := by
    have h := flag_of_prefix C 49 44 hf (by decide)
    rw [hC0] at h
    simpa only [port_44,compactOK,show 44%4 = 0 by decide,
      if_true,Bool.and_eq_true,decide_eq_true_eq] using h
  have f1 : (norm 10 C1 1).2 = 0 := by
    have h := flag_of_prefix C 49 45 hf (by decide)
    rw [hC1] at h
    simpa only [port_45,compactOK,show 45%4 ≠ 0 by decide,
      if_false,Bool.and_true,decide_eq_true_eq] using h
  have f2 : (norm 10 C2 0).2 = 1 := by
    have h := flag_of_prefix C 49 46 hf (by decide)
    rw [hC2] at h
    simpa only [port_46,compactOK,show 46%4 ≠ 0 by decide,
      if_false,Bool.and_true,decide_eq_true_eq] using h
  have f3 : (norm 10 C3 1).2 = 1 := by
    have h := flag_of_prefix C 49 47 hf (by decide)
    rw [hC3] at h
    simpa only [port_47,compactOK,show 47%4 ≠ 0 by decide,
      if_false,Bool.and_true,decide_eq_true_eq] using h
  have f4 : (norm 10 C4 0).2 = 0 ∧ (norm 10 C4 0).1.head? = some 7 := by
    have h := flag_of_prefix C 49 48 hf (by decide)
    rw [hC4] at h
    simpa only [port_48,compactOK,show 48%4 = 0 by decide,
      if_true,Bool.and_eq_true,decide_eq_true_eq] using h
  have h := window_forty_four C0 C1 C2 C3 C4
    v0.2 v1.2 v2.2 v3.2 v4.2 v0.1 v1.1 v2.1 v3.1 hl0
    s0 s1 s2 s3 f0.1 f0.2 f1 f2 f3 f4.1 f4.2
  simpa only [bfInlet,entering] using h

#print axioms compact_zero_window_twenty_four
#print axioms compact_zero_window_forty_four
end Rec0Rotation.CompactExceptionalFlagWindows
