import P196.Direct196Nongrowth.NOneOneTwoTwoHighParents
import P196.Direct196Nongrowth.OElevenSavedRankCuts

/-!
SOURCE_ONLY_UNCOMPILED. Both exact dependency native gates remain pending.
Retain the complete existing N-high full12 conclusion and its SAME witnesses,
all widths, full output map and every correlated carry fact. At age at least5,
the eleven saved finite O cuts at predecessor age at least4 leave exactly
five correlated O words. The previous age1 result remains unchanged.
No inverse or rank computation and no actual original196 occurrence is added.
-/
namespace P196.Direct196Nongrowth.NHighFiveRemainingOParents
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

private theorem age_five_clock (t : Nat) (ht : 5 ≤ t) :
    4 ≤ t-1 := by omega

private theorem five_remaining (y a b c d : Nat)
    (hAB : (a=0 ∧ (b=2 ∨ b=11)) ∨ (a=9 ∧ b=11))
    (hCD : (c=0 ∧ ((y=8 ∧ (d=8 ∨ d=17)) ∨
      (y=9 ∧ (d=9 ∨ d=18)))) ∨
      (b=11 ∧ c=9 ∧ ((y=8 ∧ d=17) ∨ (y=9 ∧ d=18))))
    (hCut : ¬ ([10,a,b,c,d] : List Nat) ∈ OElevenSavedRankCuts.cutRoots) :
    (y=8 ∧ a=0 ∧ b=2 ∧ c=0 ∧ d=17) ∨
      (y=8 ∧ a=9 ∧ b=11 ∧ c=0 ∧ d=8) ∨
      (y=9 ∧ a=0 ∧ b=2 ∧ c=0 ∧ d=9) ∨
      (y=9 ∧ a=0 ∧ b=2 ∧ c=0 ∧ d=18) ∨
      (y=9 ∧ a=9 ∧ b=11 ∧ c=0 ∧ d=9) := by
  simp [OElevenSavedRankCuts.cutRoots] at hCut
  omega

theorem n_one_one_two_two_high_five_parents
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (a m : Nat → Nat) (N M : Nat)
    (ha : Canonical (orbit n (t - 1)) a N)
    (hm : Canonical (orbit n t) m M) (hM : 5 ≤ M)
    (hWord : columnSum m M 0 = 1 ∧ columnSum m M 1 = 1 ∧
      columnSum m M 2 = 2 ∧ columnSum m M 3 = 2 ∧
      (columnSum m M 4 = 8 ∨ columnSum m M 4 = 9)) :
    (9 ≤ M ∧ 8 ≤ N ∧ carry (columnSum a N) N = 1 ∧ M = N + 1 ∧
      nextWidth (columnSum a N) N = M ∧
      (∀ i, i < M → nextColumns (columnSum a N) N i = columnSum m M i) ∧
      (columnSum a N) 0 = 10 ∧ carry (columnSum a N) 1 = 1 ∧ backCarry (columnSum a N) N 5 ≤ 1 ∧
      (((columnSum a N) 1 = 0 ∧ carry (columnSum a N) 2 = 0 ∧ backCarry (columnSum a N) N 1 = 0 ∧
          (((columnSum a N) 2 = 2 ∧ carry (columnSum a N) 3 = 0 ∧ backCarry (columnSum a N) N 2 = 0) ∨
           ((columnSum a N) 2 = 11 ∧ carry (columnSum a N) 3 = 1 ∧ backCarry (columnSum a N) N 2 = 1))) ∨
       ((columnSum a N) 1 = 9 ∧ carry (columnSum a N) 2 = 1 ∧ backCarry (columnSum a N) N 1 = 1 ∧
          (columnSum a N) 2 = 11 ∧ carry (columnSum a N) 3 = 1 ∧ backCarry (columnSum a N) N 2 = 1)) ∧
      (((columnSum a N) 3 = 0 ∧ carry (columnSum a N) 4 = 0 ∧ backCarry (columnSum a N) N 3 = 0 ∧
          ((carry (columnSum a N) 5 = 0 ∧ backCarry (columnSum a N) N 4 = 0 ∧
              ((columnSum m M 4 = 8 ∧ (columnSum a N) 4 = 8) ∨
               (columnSum m M 4 = 9 ∧ (columnSum a N) 4 = 9 ∧ backCarry (columnSum a N) N 5 = 0))) ∨
           (carry (columnSum a N) 5 = 1 ∧ backCarry (columnSum a N) N 4 = 1 ∧
              ((columnSum m M 4 = 8 ∧ (columnSum a N) 4 = 17) ∨ (columnSum m M 4 = 9 ∧ (columnSum a N) 4 = 18))))) ∨
       ((columnSum a N) 2 = 11 ∧ (columnSum a N) 3 = 9 ∧ carry (columnSum a N) 4 = 1 ∧ backCarry (columnSum a N) N 3 = 1 ∧
          carry (columnSum a N) 5 = 1 ∧ backCarry (columnSum a N) N 4 = 1 ∧
          ((columnSum m M 4 = 8 ∧ (columnSum a N) 4 = 17) ∨ (columnSum m M 4 = 9 ∧ (columnSum a N) 4 = 18))))) ∧
    ((columnSum m M 4=8 ∧ (columnSum a N) 1=0 ∧ (columnSum a N) 2=2 ∧ (columnSum a N) 3=0 ∧ (columnSum a N) 4=17) ∨
      (columnSum m M 4=8 ∧ (columnSum a N) 1=9 ∧ (columnSum a N) 2=11 ∧ (columnSum a N) 3=0 ∧ (columnSum a N) 4=8) ∨
      (columnSum m M 4=9 ∧ (columnSum a N) 1=0 ∧ (columnSum a N) 2=2 ∧ (columnSum a N) 3=0 ∧ (columnSum a N) 4=9) ∨
      (columnSum m M 4=9 ∧ (columnSum a N) 1=0 ∧ (columnSum a N) 2=2 ∧ (columnSum a N) 3=0 ∧ (columnSum a N) 4=18) ∨
      (columnSum m M 4=9 ∧ (columnSum a N) 1=9 ∧ (columnSum a N) 2=11 ∧ (columnSum a N) 3=0 ∧ (columnSum a N) 4=9)) := by
  have hOld := NOneOneTwoTwoHighParents.n_one_one_two_two_high_parents
    n t hn (Nat.le_trans (by decide) ht) a m N M ha hm hM hWord
  refine ⟨hOld,?_⟩
  obtain ⟨_hM9,hN8,_hGrow,_hMode,_hWidth,_hMap,h0,_hLow1,_hBit5,hPhase,hTail⟩ :=
    hOld
  have hAB :
      ((columnSum a N) 1=0 ∧ ((columnSum a N) 2=2 ∨ (columnSum a N) 2=11)) ∨
      ((columnSum a N) 1=9 ∧ (columnSum a N) 2=11) := by
    rcases hPhase with hZero | hNine
    · refine Or.inl ⟨hZero.1,?_⟩
      rcases hZero.2.2.2 with hTwo | hEleven
      · exact Or.inl hTwo.1
      · exact Or.inr hEleven.1
    · exact Or.inr ⟨hNine.1,hNine.2.2.2.1⟩
  have hCD :
      ((columnSum a N) 3=0 ∧ ((columnSum m M 4=8 ∧ ((columnSum a N) 4=8 ∨ (columnSum a N) 4=17)) ∨
        (columnSum m M 4=9 ∧ ((columnSum a N) 4=9 ∨ (columnSum a N) 4=18)))) ∨
      ((columnSum a N) 2=11 ∧ (columnSum a N) 3=9 ∧
        ((columnSum m M 4=8 ∧ (columnSum a N) 4=17) ∨ (columnSum m M 4=9 ∧ (columnSum a N) 4=18))) := by
    rcases hTail with hZero | hNine
    · refine Or.inl ⟨hZero.1,?_⟩
      rcases hZero.2.2.2 with hLow | hHigh
      · rcases hLow.2.2 with hEight | hNineTail
        · exact Or.inl ⟨hEight.1,Or.inl hEight.2⟩
        · exact Or.inr ⟨hNineTail.1,Or.inl hNineTail.2.1⟩
      · rcases hHigh.2.2 with hEight | hNineTail
        · exact Or.inl ⟨hEight.1,Or.inr hEight.2⟩
        · exact Or.inr ⟨hNineTail.1,Or.inr hNineTail.2⟩
    · exact Or.inr ⟨hNine.1,hNine.2.1,hNine.2.2.2.2.2.2⟩
  have hCut := OElevenSavedRankCuts.numeric_after_four_no_cut_prefix
    n (t-1) hn (age_five_clock t ht) a N ha (Nat.le_trans (by decide) hN8)
  change ¬ [(columnSum a N) 0,(columnSum a N) 1,(columnSum a N) 2,(columnSum a N) 3,(columnSum a N) 4] ∈
    OElevenSavedRankCuts.cutRoots at hCut
  rw [h0] at hCut
  exact five_remaining (columnSum m M 4) ((columnSum a N) 1) ((columnSum a N) 2) ((columnSum a N) 3) ((columnSum a N) 4)
    hAB hCD hCut

#print axioms n_one_one_two_two_high_five_parents
end P196.Direct196Nongrowth.NHighFiveRemainingOParents
