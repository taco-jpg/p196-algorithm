import P196.Direct196Nongrowth.FPrefixForcedNongrowing
import P196.Direct196Nongrowth.GFourteenRankEightCertificate

/-!
SOURCE_ONLY_UNCOMPILED. SAME supplied predecessor composition.
The entire eleven-case F-to-G result remains the first conjunct.
The exact saved G14 age obstruction removes only the last G14 possibility;
the nine F1=7 cases and every original carry correlation remain available.
No rank calculation, inverse evaluation or occurrence claim is made here.
-/

namespace P196.Direct196Nongrowth.FPrefixTenSurvivingGParents
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false

private theorem preceding_age (t : Nat) (ht : 10 ≤ t) :
    1 ≤ t ∧ 9 ≤ t - 1 := by
  omega

theorem f_prefix_ten_surviving_g_parents
    (n t : Nat) (hn : 0 < n) (ht : 10 ≤ t)
    (g f : Nat → Nat) (K M : Nat)
    (hg : Canonical (orbit n (t - 1)) g K)
    (hf : Canonical (orbit n t) f M) (hM : 5 ≤ M)
    (hWord : columnSum f M 0 = 12 ∧ columnSum f M 2 = 4 ∧
      columnSum f M 3 = 9 ∧ ((columnSum f M 1 = 7 ∧
       (columnSum f M 4 = 18 ∨ columnSum f M 4 = 14 ∨ columnSum f M 4 = 9 ∨ columnSum f M 4 = 16)) ∨
     (columnSum f M 1 = 16 ∧ columnSum f M 4 = 9))) :
    (8 ≤ K ∧ carry (columnSum g K) K = 0 ∧ K = M ∧
      (∀ i, i < M → nextColumns (columnSum g K) K i = columnSum f M i) ∧
      (columnSum g K) 0 = 6 ∧ carry (columnSum g K) 1 = 0 ∧ carry (columnSum g K) 2 = 0 ∧
      backCarry (columnSum g K) K 1 = 0 ∧ backCarry (columnSum g K) K 3 = 0 ∧
      ((columnSum f M 1 = 7 ∧ (columnSum g K) 1 = 3 ∧ (columnSum g K) 2 = 12 ∧
        carry (columnSum g K) 3 = 1 ∧ backCarry (columnSum g K) K 2 = 1 ∧ backCarry (columnSum g K) K 4 = 0 ∧
        (((columnSum g K) 3 = 4 ∧ carry (columnSum g K) 4 = 0 ∧
          ((columnSum f M 4 = 18 ∧ (columnSum g K) 4 = 9 ∧ carry (columnSum g K) 5 = 0 ∧ backCarry (columnSum g K) K 5 = 0) ∨
           (columnSum f M 4 = 14 ∧ (columnSum g K) 4 = 7 ∧ carry (columnSum g K) 5 = 0 ∧ backCarry (columnSum g K) K 5 = 0) ∨
           (columnSum f M 4 = 9 ∧ (columnSum g K) 4 = 4 ∧ carry (columnSum g K) 5 = 0 ∧ backCarry (columnSum g K) K 5 = 1) ∨
           (columnSum f M 4 = 16 ∧ (columnSum g K) 4 = 8 ∧ carry (columnSum g K) 5 = 0 ∧ backCarry (columnSum g K) K 5 = 0))) ∨
         ((columnSum g K) 3 = 9 ∧ carry (columnSum g K) 4 = 1 ∧
          ((columnSum f M 4 = 18 ∧ (columnSum g K) 4 = 8 ∧ carry (columnSum g K) 5 = 0 ∧ backCarry (columnSum g K) K 5 = 1) ∨
           (columnSum f M 4 = 14 ∧ (columnSum g K) 4 = 6 ∧ carry (columnSum g K) 5 = 0 ∧ backCarry (columnSum g K) K 5 = 1) ∨
           (columnSum f M 4 = 9 ∧ (columnSum g K) 4 = 4 ∧ carry (columnSum g K) 5 = 0 ∧ backCarry (columnSum g K) K 5 = 0) ∨
           (columnSum f M 4 = 9 ∧ (columnSum g K) 4 = 9 ∧ carry (columnSum g K) 5 = 1 ∧ backCarry (columnSum g K) K 5 = 0) ∨
           (columnSum f M 4 = 16 ∧ (columnSum g K) 4 = 7 ∧ carry (columnSum g K) 5 = 0 ∧ backCarry (columnSum g K) K 5 = 1))))) ∨
       (columnSum f M 1 = 16 ∧ columnSum f M 4 = 9 ∧ (columnSum g K) 1 = 8 ∧ (columnSum g K) 2 = 2 ∧ (columnSum g K) 3 = 4 ∧
        carry (columnSum g K) 3 = 0 ∧ carry (columnSum g K) 4 = 0 ∧
        backCarry (columnSum g K) K 2 = 0 ∧ backCarry (columnSum g K) K 4 = 1 ∧
        (((columnSum g K) 4 = 9 ∧ carry (columnSum g K) 5 = 0 ∧ backCarry (columnSum g K) K 5 = 1) ∨
         ((columnSum g K) 4 = 14 ∧ carry (columnSum g K) 5 = 1 ∧ backCarry (columnSum g K) K 5 = 1))))) ∧
    wordPrefix (columnSum g K) 5 ≠ [6,8,2,4,14] ∧
    (columnSum f M 1 = 16 →
      columnSum f M 4 = 9 ∧
        (columnSum g K) 0 = 6 ∧ (columnSum g K) 1 = 8 ∧
        (columnSum g K) 2 = 2 ∧ (columnSum g K) 3 = 4 ∧ (columnSum g K) 4 = 9 ∧
        carry (columnSum g K) 1 = 0 ∧ carry (columnSum g K) 2 = 0 ∧
        carry (columnSum g K) 3 = 0 ∧ carry (columnSum g K) 4 = 0 ∧
        carry (columnSum g K) 5 = 0 ∧
        backCarry (columnSum g K) K 1 = 0 ∧ backCarry (columnSum g K) K 2 = 0 ∧
        backCarry (columnSum g K) K 3 = 0 ∧ backCarry (columnSum g K) K 4 = 1 ∧
        backCarry (columnSum g K) K 5 = 1) := by
  have hTime := preceding_age t ht
  have hWhole :=
    P196.Direct196Nongrowth.FPrefixForcedNongrowing.f_prefix_forces_nongrowing_predecessor
      n t hn hTime.1 g f K M hg hf hM hWord
  have hK5 : 5 ≤ K := Nat.le_trans (by decide : 5 ≤ 8) hWhole.1
  have hNo :=
    P196.Direct196Nongrowth.GFourteenRankEightCertificate.numeric_after_nine_no_g_fourteen
      n (t - 1) hn hTime.2 g K hg hK5
  refine ⟨hWhole,hNo,?_⟩
  intro hF16
  rcases hWhole with
    ⟨_,_,_,_,hG0,hLowOne,hLowTwo,hBackOne,hBackThree,hCases⟩
  rcases hCases with hSeven | hSixteen
  · exact False.elim
      ((by decide : ¬ (7 : Nat) = 16) (hSeven.1.symm.trans hF16))
  · rcases hSixteen with
      ⟨_,hF4,hG1,hG2,hG3,hLowThree,hLowFour,hBackTwo,hBackFour,hFifth⟩
    rcases hFifth with ⟨hG4,hLowFive,hBackFive⟩ | ⟨hG4,hLowFive,hBackFive⟩
    · exact ⟨hF4,hG0,hG1,hG2,hG3,hG4,
        hLowOne,hLowTwo,hLowThree,hLowFour,hLowFive,
        hBackOne,hBackTwo,hBackThree,hBackFour,hBackFive⟩
    · exact False.elim (hNo (by
        change [columnSum g K 0,columnSum g K 1,columnSum g K 2,
          columnSum g K 3,columnSum g K 4] = [6,8,2,4,14]
        rw [hG0,hG1,hG2,hG3,hG4]))

end P196.Direct196Nongrowth.FPrefixTenSurvivingGParents
