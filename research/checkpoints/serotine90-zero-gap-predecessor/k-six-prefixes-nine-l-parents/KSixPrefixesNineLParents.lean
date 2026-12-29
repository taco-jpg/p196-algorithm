import P196.Direct196Nongrowth.KSixPrefixesNongrowingLParents
import P196.Direct196Nongrowth.LFourFourEightNineEighteenObstruction

/-! SOURCE_ONLY_UNCOMPILED. Nine correlated L cases from six K words at time at least2.
The supplied m witness is at t-2. The original time1 boundary is deliberately
outside this strengthened theorem; the accepted ten-case supplier still covers it.
No new coefficient computation, inverse enumeration or orbit-entry premise. -/
namespace P196.Direct196Nongrowth.KSixPrefixesNineLParents
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

theorem k_six_prefixes_nine_l_parents (n t : Nat) (hn : 0 < n) (ht : 2 ≤ t)
    (m l k : Nat → Nat) (M Q K : Nat)
    (hm : Canonical (orbit n (t - 2)) m M)
    (hl : Canonical (orbit n (t - 1)) l Q)
    (hk : Canonical (orbit n t) k K) (hK : 5 ≤ K)
    (hWord : columnSum k K 0 = 8 ∧ columnSum k K 1 = 8 ∧
      columnSum k K 2 = 17 ∧
      ((columnSum k K 3 = 9 ∧
        (columnSum k K 4 = 10 ∨ columnSum k K 4 = 15 ∨
          columnSum k K 4 = 13 ∨ columnSum k K 4 = 17)) ∨
       (columnSum k K 3 = 14 ∧
        (columnSum k K 4 = 5 ∨ columnSum k K 4 = 7)))) :
    5 ≤ Q ∧ carry (columnSum l Q) Q = 0 ∧ Q = K ∧
      nextWidth (columnSum l Q) Q = K ∧
      (∀ a, a < K → nextColumns (columnSum l Q) Q a = columnSum k K a) ∧
      (columnSum l Q) 0 = 4 ∧ (columnSum l Q) 1 = 4 ∧ (columnSum l Q) 2 = 8 ∧
      carry (columnSum l Q) 1 = 0 ∧ carry (columnSum l Q) 2 = 0 ∧ carry (columnSum l Q) 3 = 0 ∧
      backCarry (columnSum l Q) Q 1 = 0 ∧ backCarry (columnSum l Q) Q 2 = 0 ∧ backCarry (columnSum l Q) Q 3 = 1 ∧
      ((columnSum k K 3 = 9 ∧
        (((columnSum l Q) 3 = 9 ∧ carry (columnSum l Q) 4 = 0 ∧ backCarry (columnSum l Q) Q 4 = 1 ∧ carry (columnSum l Q) 5 = 1 ∧
          ((columnSum k K 4 = 10 ∧ (columnSum l Q) 4 = 15 ∧ backCarry (columnSum l Q) Q 5 = 0) ∨
           (columnSum k K 4 = 15 ∧ (columnSum l Q) 4 = 17 ∧ backCarry (columnSum l Q) Q 5 = 1) ∨
           (columnSum k K 4 = 13 ∧ (columnSum l Q) 4 = 16 ∧ backCarry (columnSum l Q) Q 5 = 1))) ∨
         ((columnSum l Q) 3 = 14 ∧ carry (columnSum l Q) 4 = 1 ∧ backCarry (columnSum l Q) Q 4 = 1 ∧ carry (columnSum l Q) 5 = 1 ∧
          ((columnSum k K 4 = 10 ∧ (columnSum l Q) 4 = 14 ∧ backCarry (columnSum l Q) Q 5 = 1) ∨
           (columnSum k K 4 = 15 ∧ (columnSum l Q) 4 = 17 ∧ backCarry (columnSum l Q) Q 5 = 0) ∨
           (columnSum k K 4 = 13 ∧ (columnSum l Q) 4 = 16 ∧ backCarry (columnSum l Q) Q 5 = 0) ∨
           (columnSum k K 4 = 17 ∧ (columnSum l Q) 4 = 18 ∧ backCarry (columnSum l Q) Q 5 = 0))))) ∨
       (columnSum k K 3 = 14 ∧ (columnSum l Q) 3 = 17 ∧ carry (columnSum l Q) 4 = 1 ∧
         backCarry (columnSum l Q) Q 4 = 0 ∧ carry (columnSum l Q) 5 = 0 ∧ backCarry (columnSum l Q) Q 5 = 0 ∧
         ((columnSum k K 4 = 5 ∧ (columnSum l Q) 4 = 2) ∨
          (columnSum k K 4 = 7 ∧ (columnSum l Q) 4 = 3)))) := by
  have ht1 : 1 ≤ t := by omega
  have htL : 1 ≤ t - 1 := by omega
  have hClock : (t - 1) - 1 = t - 2 := by omega
  have hmPrev : Canonical (orbit n ((t - 1) - 1)) m M := by
    rw [hClock]
    exact hm
  have hAll :=
    P196.Direct196Nongrowth.KSixPrefixesNongrowingLParents.k_six_prefixes_nongrowing_l_parents
      n t hn ht1 l k Q K hl hk hK hWord
  obtain ⟨hQ,hZero,hEq,hWidth,hMap,h0,h1,h2,hLow1,hLow2,hLow3,
    hBack1,hBack2,hBack3,hCases⟩ := hAll
  have hExclude : ¬ (columnSum l Q 3 = 9 ∧ columnSum l Q 4 = 18) := by
    intro hPair
    exact P196.Direct196Nongrowth.LFourFourEightNineEighteenObstruction.numeric_no_l_448918
      n (t - 1) hn htL m l M Q hmPrev hl hQ
      ⟨h0,h1,h2,hPair.1,hPair.2⟩
  refine ⟨hQ,hZero,hEq,hWidth,hMap,h0,h1,h2,hLow1,hLow2,hLow3,
    hBack1,hBack2,hBack3,?_⟩
  rcases hCases with hNine | hSeventeen
  · obtain ⟨hK3,hSplit⟩ := hNine
    rcases hSplit with hLow | hHigh
    · obtain ⟨hL3,hLow4,hBack4,hLow5,hTail⟩ := hLow
      have hThree :
          ((columnSum k K 4 = 10 ∧ (columnSum l Q) 4 = 15 ∧ backCarry (columnSum l Q) Q 5 = 0) ∨
           (columnSum k K 4 = 15 ∧ (columnSum l Q) 4 = 17 ∧ backCarry (columnSum l Q) Q 5 = 1) ∨
           (columnSum k K 4 = 13 ∧ (columnSum l Q) 4 = 16 ∧ backCarry (columnSum l Q) Q 5 = 1)) := by
        rcases hTail with h10 | h15 | h13 | h17
        · exact Or.inl h10
        · exact Or.inr (Or.inl h15)
        · exact Or.inr (Or.inr h13)
        · exact False.elim (hExclude ⟨hL3,h17.2.1⟩)
      exact Or.inl ⟨hK3,Or.inl ⟨hL3,hLow4,hBack4,hLow5,hThree⟩⟩
    · exact Or.inl ⟨hK3,Or.inr hHigh⟩
  · exact Or.inr hSeventeen

end P196.Direct196Nongrowth.KSixPrefixesNineLParents
