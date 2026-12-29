import P196.Direct196Nongrowth.MHighFourGenerationPFiveReduction
import P5AllTimePrefix196

/-!
SOURCE_ONLY_UNCOMPILED.
Literal196, SAME supplied four generations at t-3,t-2,t-1,t, with t>=6.
The whole M4 result is retained first. The accepted all-time prefix
exclusion is applied once at the supplied P row's exact age t-3.
It removes both P[5,4,15,9,13/14] alternatives and retains the complete
growing P result, three P[9,10,10,9,7/9/8] alternatives, and both original
M-tail correlations. There is no new t>=8, occurrence, guard or width premise.
No scalar, predecessor, rank or orbit proof is repeated.
The new composition and its remaining M4 dependency chain require native
validation; acceptance of the all-time supplier does not validate them.
-/
namespace P196.Direct196Nongrowth.MHighAllTime196ThreePNineParents
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false

theorem decimal196_m_high_three_p_nine_parents
    (t : Nat) (ht : 6 ≤ t)
    (p a m k : Nat → Nat) (P A N M : Nat)
    (hp : Canonical (orbit 196 (t - 3)) p P)
    (ha : Canonical (orbit 196 (t - 2)) a A)
    (hm : Canonical (orbit 196 (t - 1)) m N)
    (hk : Canonical (orbit 196 t) k M) (hM : 5 ≤ M)
    (hWord : columnSum k M 0 = 2 ∧ columnSum k M 1 = 2 ∧
      columnSum k M 2 = 4 ∧ columnSum k M 3 = 4 ∧
      (columnSum k M 4 = 17 ∨ columnSum k M 4 = 18)) :
    (
      (
            (9 ≤ M ∧ 9 ≤ N ∧ carry (columnSum m N) N = 0 ∧ N = M ∧
              nextWidth (columnSum m N) N = M ∧
              (∀ i, i < M → nextColumns (columnSum m N) N i = columnSum k M i) ∧
              columnSum m N 0 = 1 ∧ columnSum m N 1 = 1 ∧
              columnSum m N 2 = 2 ∧ columnSum m N 3 = 2 ∧
              carry (columnSum m N) 1 = 0 ∧ carry (columnSum m N) 2 = 0 ∧
              carry (columnSum m N) 3 = 0 ∧ carry (columnSum m N) 4 = 0 ∧
              carry (columnSum m N) 5 = 0 ∧
              backCarry (columnSum m N) N 1 = 0 ∧ backCarry (columnSum m N) N 2 = 0 ∧
              backCarry (columnSum m N) N 3 = 0 ∧ backCarry (columnSum m N) N 4 = 0 ∧
              ((columnSum k M 4 = 17 ∧ columnSum m N 4 = 8 ∧ backCarry (columnSum m N) N 5 = 1) ∨
               (columnSum k M 4 = 18 ∧ columnSum m N 4 = 9 ∧ backCarry (columnSum m N) N 5 = 0))) ∧
            ((9 ≤ N ∧ 8 ≤ A ∧ carry (columnSum a A) A = 1 ∧ N = A + 1 ∧
              nextWidth (columnSum a A) A = N ∧
              (∀ i, i < N → nextColumns (columnSum a A) A i = columnSum m N i) ∧
              (columnSum a A) 0 = 10 ∧ carry (columnSum a A) 1 = 1 ∧ backCarry (columnSum a A) A 5 ≤ 1 ∧
              (((columnSum a A) 1 = 0 ∧ carry (columnSum a A) 2 = 0 ∧ backCarry (columnSum a A) A 1 = 0 ∧
                  (((columnSum a A) 2 = 2 ∧ carry (columnSum a A) 3 = 0 ∧ backCarry (columnSum a A) A 2 = 0) ∨
                   ((columnSum a A) 2 = 11 ∧ carry (columnSum a A) 3 = 1 ∧ backCarry (columnSum a A) A 2 = 1))) ∨
               ((columnSum a A) 1 = 9 ∧ carry (columnSum a A) 2 = 1 ∧ backCarry (columnSum a A) A 1 = 1 ∧
                  (columnSum a A) 2 = 11 ∧ carry (columnSum a A) 3 = 1 ∧ backCarry (columnSum a A) A 2 = 1)) ∧
              (((columnSum a A) 3 = 0 ∧ carry (columnSum a A) 4 = 0 ∧ backCarry (columnSum a A) A 3 = 0 ∧
                  ((carry (columnSum a A) 5 = 0 ∧ backCarry (columnSum a A) A 4 = 0 ∧
                      ((columnSum m N 4 = 8 ∧ (columnSum a A) 4 = 8) ∨
                       (columnSum m N 4 = 9 ∧ (columnSum a A) 4 = 9 ∧ backCarry (columnSum a A) A 5 = 0))) ∨
                   (carry (columnSum a A) 5 = 1 ∧ backCarry (columnSum a A) A 4 = 1 ∧
                      ((columnSum m N 4 = 8 ∧ (columnSum a A) 4 = 17) ∨ (columnSum m N 4 = 9 ∧ (columnSum a A) 4 = 18))))) ∨
               ((columnSum a A) 2 = 11 ∧ (columnSum a A) 3 = 9 ∧ carry (columnSum a A) 4 = 1 ∧ backCarry (columnSum a A) A 3 = 1 ∧
                  carry (columnSum a A) 5 = 1 ∧ backCarry (columnSum a A) A 4 = 1 ∧
                  ((columnSum m N 4 = 8 ∧ (columnSum a A) 4 = 17) ∨ (columnSum m N 4 = 9 ∧ (columnSum a A) 4 = 18))))) ∧
            ((columnSum m N 4=8 ∧ (columnSum a A) 1=0 ∧ (columnSum a A) 2=2 ∧ (columnSum a A) 3=0 ∧ (columnSum a A) 4=17) ∨
              (columnSum m N 4=8 ∧ (columnSum a A) 1=9 ∧ (columnSum a A) 2=11 ∧ (columnSum a A) 3=0 ∧ (columnSum a A) 4=8) ∨
              (columnSum m N 4=9 ∧ (columnSum a A) 1=0 ∧ (columnSum a A) 2=2 ∧ (columnSum a A) 3=0 ∧ (columnSum a A) 4=9) ∨
              (columnSum m N 4=9 ∧ (columnSum a A) 1=0 ∧ (columnSum a A) 2=2 ∧ (columnSum a A) 3=0 ∧ (columnSum a A) 4=18) ∨
              (columnSum m N 4=9 ∧ (columnSum a A) 1=9 ∧ (columnSum a A) 2=11 ∧ (columnSum a A) 3=0 ∧ (columnSum a A) 4=9))) ∧
            (columnSum k M 4 = 17 →
              columnSum m N 4 = 8 ∧ backCarry (columnSum m N) N 5 = 1 ∧
              (((columnSum a A) 1 = 0 ∧ (columnSum a A) 2 = 2 ∧
                  (columnSum a A) 3 = 0 ∧ (columnSum a A) 4 = 17) ∨
               ((columnSum a A) 1 = 9 ∧ (columnSum a A) 2 = 11 ∧
                  (columnSum a A) 3 = 0 ∧ (columnSum a A) 4 = 8))) ∧
            (columnSum k M 4 = 18 →
              columnSum m N 4 = 9 ∧ backCarry (columnSum m N) N 5 = 0 ∧
              (((columnSum a A) 1 = 0 ∧ (columnSum a A) 2 = 2 ∧
                  (columnSum a A) 3 = 0 ∧ (columnSum a A) 4 = 9) ∨
               ((columnSum a A) 1 = 0 ∧ (columnSum a A) 2 = 2 ∧
                  (columnSum a A) 3 = 0 ∧ (columnSum a A) 4 = 18) ∨
               ((columnSum a A) 1 = 9 ∧ (columnSum a A) 2 = 11 ∧
                  (columnSum a A) 3 = 0 ∧ (columnSum a A) 4 = 9)))
          ) ∧
          (
            (
              5 ≤ P ∧ carry (columnSum p P) P = 0 ∧ P = A ∧
                nextWidth (columnSum p P) P = A ∧
                (∀ i, i < A → nextColumns (columnSum p P) P i = columnSum a A i) ∧
                columnSum p P 0 = 5 ∧ columnSum p P 1 = 4 ∧
                columnSum p P 2 = 15 ∧ columnSum p P 3 = 9 ∧
                carry (columnSum p P) 1 = 0 ∧ carry (columnSum p P) 2 = 0 ∧
                carry (columnSum p P) 3 = 1 ∧ carry (columnSum p P) 4 = 1 ∧
                carry (columnSum p P) 5 = 1 ∧
                backCarry (columnSum p P) P 1 = 0 ∧
                backCarry (columnSum p P) P 2 = 1 ∧
                backCarry (columnSum p P) P 3 = 1 ∧
                backCarry (columnSum p P) P 4 = 1 ∧
                ((columnSum a A 4 = 8 ∧ columnSum p P 4 = 13 ∧
                    backCarry (columnSum p P) P 5 = 1) ∨
                 (columnSum a A 4 = 9 ∧ columnSum p P 4 = 14 ∧
                    backCarry (columnSum p P) P 5 = 0))
            ) ∨
            (
              let q := columnSum p P
              let u := columnSum a A
              9 ≤ A ∧ 8 ≤ P ∧ carry q P=1 ∧ A=P+1 ∧ nextWidth q P=A ∧
              (∀ i, i<A → nextColumns q P i=u i) ∧
              q 0=9 ∧ q 1=10 ∧ q 2=10 ∧ q 3=9 ∧
              carry q 1=0 ∧ carry q 2=1 ∧ carry q 3=1 ∧ carry q 4=1 ∧
              backCarry q P 1=1 ∧ backCarry q P 2=1 ∧
              backCarry q P 3=0 ∧ backCarry q P 4=0 ∧ backCarry q P 5≤1 ∧
              ((u 4=9 ∧ q 4=9 ∧ carry q 5=1 ∧ backCarry q P 5=0) ∨
               (u 4=17 ∧ q 4=7 ∧ carry q 5=0) ∨
               (u 4=18 ∧ q 4=8 ∧ carry q 5=0))
            )
          ) ∧
          (columnSum k M 4 = 17 →
            (columnSum p P 0 = 5 ∧ columnSum p P 1 = 4 ∧
                columnSum p P 2 = 15 ∧ columnSum p P 3 = 9 ∧
                columnSum p P 4 = 13 ∧ carry (columnSum p P) P = 0) ∨
             (columnSum p P 0 = 9 ∧ columnSum p P 1 = 10 ∧
                columnSum p P 2 = 10 ∧ columnSum p P 3 = 9 ∧
                columnSum p P 4 = 7 ∧ carry (columnSum p P) P = 1)) ∧
          (columnSum k M 4 = 18 →
            (columnSum p P 0 = 5 ∧ columnSum p P 1 = 4 ∧
                columnSum p P 2 = 15 ∧ columnSum p P 3 = 9 ∧
                columnSum p P 4 = 14 ∧ carry (columnSum p P) P = 0) ∨
             (columnSum p P 0 = 9 ∧ columnSum p P 1 = 10 ∧
                columnSum p P 2 = 10 ∧ columnSum p P 3 = 9 ∧
                columnSum p P 4 = 9 ∧ carry (columnSum p P) P = 1) ∨
             (columnSum p P 0 = 9 ∧ columnSum p P 1 = 10 ∧
                columnSum p P 2 = 10 ∧ columnSum p P 3 = 9 ∧
                columnSum p P 4 = 8 ∧ carry (columnSum p P) P = 1))
    ) ∧
    (
      let q := columnSum p P
          let u := columnSum a A
          9 ≤ A ∧ 8 ≤ P ∧ carry q P=1 ∧ A=P+1 ∧ nextWidth q P=A ∧
          (∀ i, i<A → nextColumns q P i=u i) ∧
          q 0=9 ∧ q 1=10 ∧ q 2=10 ∧ q 3=9 ∧
          carry q 1=0 ∧ carry q 2=1 ∧ carry q 3=1 ∧ carry q 4=1 ∧
          backCarry q P 1=1 ∧ backCarry q P 2=1 ∧
          backCarry q P 3=0 ∧ backCarry q P 4=0 ∧ backCarry q P 5≤1 ∧
          ((u 4=9 ∧ q 4=9 ∧ carry q 5=1 ∧ backCarry q P 5=0) ∨
           (u 4=17 ∧ q 4=7 ∧ carry q 5=0) ∨
           (u 4=18 ∧ q 4=8 ∧ carry q 5=0))
    ) ∧
    (
      (columnSum p P 0 = 9 ∧ columnSum p P 1 = 10 ∧
              columnSum p P 2 = 10 ∧ columnSum p P 3 = 9 ∧
              columnSum p P 4 = 7 ∧ carry (columnSum p P) P = 1) ∨
            (columnSum p P 0 = 9 ∧ columnSum p P 1 = 10 ∧
              columnSum p P 2 = 10 ∧ columnSum p P 3 = 9 ∧
              columnSum p P 4 = 9 ∧ carry (columnSum p P) P = 1) ∨
            (columnSum p P 0 = 9 ∧ columnSum p P 1 = 10 ∧
              columnSum p P 2 = 10 ∧ columnSum p P 3 = 9 ∧
              columnSum p P 4 = 8 ∧ carry (columnSum p P) P = 1)
    ) ∧
    (columnSum k M 4 = 17 →
      (columnSum p P 0 = 9 ∧ columnSum p P 1 = 10 ∧
        columnSum p P 2 = 10 ∧ columnSum p P 3 = 9 ∧
        columnSum p P 4 = 7 ∧ carry (columnSum p P) P = 1)) ∧
    (columnSum k M 4 = 18 →
      (columnSum p P 0 = 9 ∧ columnSum p P 1 = 10 ∧
        columnSum p P 2 = 10 ∧ columnSum p P 3 = 9 ∧
        columnSum p P 4 = 9 ∧ carry (columnSum p P) P = 1) ∨
      (columnSum p P 0 = 9 ∧ columnSum p P 1 = 10 ∧
        columnSum p P 2 = 10 ∧ columnSum p P 3 = 9 ∧
        columnSum p P 4 = 8 ∧ carry (columnSum p P) P = 1)) := by
  have hWhole :=
    MHighFourGenerationPFiveReduction.m_high_four_generation_p_five_reduction
      196 t (by decide : 0 < (196 : Nat)) ht p a m k P A N M
      hp ha hm hk hM hWord
  have hNoPrefix :=
    P196.Direct196Nongrowth.P5AllTimePrefix196.decimal196_all_time_no_five_four_fifteen
      (t - 3) p P hp
  have hPThree : 3 ≤ P := by
    rcases hWhole.2.1 with hLow | hHigh
    · exact Nat.le_trans (by decide : 3 ≤ 5) hLow.1
    · exact Nat.le_trans (by decide : 3 ≤ 8) hHigh.2.1
  have hNoP5 : ¬ (columnSum p P 0 = 5 ∧ columnSum p P 1 = 4 ∧
      columnSum p P 2 = 15) := by
    intro hFive
    exact hNoPrefix ⟨hPThree,hFive.1,hFive.2.1,hFive.2.2⟩
  have hGrowing :
      let q := columnSum p P
          let u := columnSum a A
          9 ≤ A ∧ 8 ≤ P ∧ carry q P=1 ∧ A=P+1 ∧ nextWidth q P=A ∧
          (∀ i, i<A → nextColumns q P i=u i) ∧
          q 0=9 ∧ q 1=10 ∧ q 2=10 ∧ q 3=9 ∧
          carry q 1=0 ∧ carry q 2=1 ∧ carry q 3=1 ∧ carry q 4=1 ∧
          backCarry q P 1=1 ∧ backCarry q P 2=1 ∧
          backCarry q P 3=0 ∧ backCarry q P 4=0 ∧ backCarry q P 5≤1 ∧
          ((u 4=9 ∧ q 4=9 ∧ carry q 5=1 ∧ backCarry q P 5=0) ∨
           (u 4=17 ∧ q 4=7 ∧ carry q 5=0) ∨
           (u 4=18 ∧ q 4=8 ∧ carry q 5=0)) := by
    rcases hWhole.2.1 with hLow | hHigh
    · rcases hLow with
        ⟨_hP5,_hZero,_hSame,_hNext,_hMap,h0,h1,h2,_hTail⟩
      exact False.elim (hNoP5 ⟨h0,h1,h2⟩)
    · exact hHigh
  have hSeventeen : columnSum k M 4 = 17 →
      (columnSum p P 0 = 9 ∧ columnSum p P 1 = 10 ∧
        columnSum p P 2 = 10 ∧ columnSum p P 3 = 9 ∧
        columnSum p P 4 = 7 ∧ carry (columnSum p P) P = 1) := by
    intro h17
    rcases hWhole.2.2.1 h17 with hFive | hNine
    · exact False.elim (hNoP5 ⟨hFive.1,hFive.2.1,hFive.2.2.1⟩)
    · exact hNine
  have hEighteen : columnSum k M 4 = 18 →
      (columnSum p P 0 = 9 ∧ columnSum p P 1 = 10 ∧
        columnSum p P 2 = 10 ∧ columnSum p P 3 = 9 ∧
        columnSum p P 4 = 9 ∧ carry (columnSum p P) P = 1) ∨
      (columnSum p P 0 = 9 ∧ columnSum p P 1 = 10 ∧
        columnSum p P 2 = 10 ∧ columnSum p P 3 = 9 ∧
        columnSum p P 4 = 8 ∧ carry (columnSum p P) P = 1) := by
    intro h18
    rcases hWhole.2.2.2 h18 with hFive | hNine | hEight
    · exact False.elim (hNoP5 ⟨hFive.1,hFive.2.1,hFive.2.2.1⟩)
    · exact Or.inl hNine
    · exact Or.inr hEight
  have hThree :
      (columnSum p P 0 = 9 ∧ columnSum p P 1 = 10 ∧
              columnSum p P 2 = 10 ∧ columnSum p P 3 = 9 ∧
              columnSum p P 4 = 7 ∧ carry (columnSum p P) P = 1) ∨
            (columnSum p P 0 = 9 ∧ columnSum p P 1 = 10 ∧
              columnSum p P 2 = 10 ∧ columnSum p P 3 = 9 ∧
              columnSum p P 4 = 9 ∧ carry (columnSum p P) P = 1) ∨
            (columnSum p P 0 = 9 ∧ columnSum p P 1 = 10 ∧
              columnSum p P 2 = 10 ∧ columnSum p P 3 = 9 ∧
              columnSum p P 4 = 8 ∧ carry (columnSum p P) P = 1) := by
    rcases hWord.2.2.2.2 with h17 | h18
    · exact Or.inl (hSeventeen h17)
    · exact Or.inr (hEighteen h18)
  exact ⟨hWhole,hGrowing,hThree,hSeventeen,hEighteen⟩

#print axioms decimal196_m_high_three_p_nine_parents
end P196.Direct196Nongrowth.MHighAllTime196ThreePNineParents
