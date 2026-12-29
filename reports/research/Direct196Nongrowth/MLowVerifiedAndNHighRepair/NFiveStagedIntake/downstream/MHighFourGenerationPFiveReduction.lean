import P196.Direct196Nongrowth.MHighFiveOGrandparents
import P196.Direct196Nongrowth.TenNineElevenZeroHighParents
import P196.Direct196Nongrowth.OThreeRemainingPParents

/-!
SOURCE_ONLY_UNCOMPILED.
Four SAME supplied generations P(p,P), O(a,A), N(m,N), M(k,M)
at t-3, t-2, t-1, t. The first conjunct retains the entire M-five
conclusion. The next disjunction retains either complete O-high
nongrowing P result or the complete O-three growing P result,
including both transparent let bindings and every low/reflected port.
The final two implications correlate the original M tail with the five
P prefixes and the outgoing P-to-O growth phase.

Each of the three imported endpoints is applied once. The proof adds
only a one-Nat clock/order helper and proposition projections. It
does not copy scalar proofs, select new witnesses, or assume an occurrence.

Dependency qualification at creation: M-high full audit timed out and
N-first native outcome is unknown. Root reports O-high native acceptance
after two private binder-label changes; its exact receipt is an external
binding. O-three and this new composition have no native acceptance here.
-/
namespace P196.Direct196Nongrowth.MHighFourGenerationPFiveReduction
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

private theorem older_age_six (t : Nat) (ht : 6 ≤ t) :
    1 ≤ t-2 ∧ 4 ≤ t-2 ∧ (t-2)-1=t-3 := by
  omega

theorem m_high_four_generation_p_five_reduction
    (n t : Nat) (hn : 0 < n) (ht : 6 ≤ t)
    (p a m k : Nat → Nat) (P A N M : Nat)
    (hp : Canonical (orbit n (t - 3)) p P)
    (ha : Canonical (orbit n (t - 2)) a A)
    (hm : Canonical (orbit n (t - 1)) m N)
    (hk : Canonical (orbit n t) k M) (hM : 5 ≤ M)
    (hWord : columnSum k M 0 = 2 ∧ columnSum k M 1 = 2 ∧
      columnSum k M 2 = 4 ∧ columnSum k M 3 = 4 ∧
      (columnSum k M 4 = 17 ∨ columnSum k M 4 = 18)) :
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
          columnSum p P 4 = 8 ∧ carry (columnSum p P) P = 1)) := by
  have hWhole := MHighFiveOGrandparents.m_high_five_o_grandparents
    n t hn ht a m k A N M ha hm hk hM hWord
  have hRetainedM := hWhole
  have hNData := hWhole.2.1.1
  rcases hNData with
    ⟨_hN9,hAEight,_hAGrow,_hNA,_hAWidth,_hAMap,hAHead,
      _hALow1,_hABack5,_hAFirst,_hALast⟩
  have hAFive : 5 ≤ A := Nat.le_trans (by decide : 5 ≤ 8) hAEight
  have hClock := older_age_six t ht
  have hpPrevious : Canonical (orbit n ((t - 2) - 1)) p P := by
    rw [hClock.2.2]
    exact hp
  have hOGroup :
      (columnSum a A 0 = 10 ∧ columnSum a A 1 = 9 ∧
        columnSum a A 2 = 11 ∧ columnSum a A 3 = 0 ∧
        (columnSum a A 4 = 8 ∨ columnSum a A 4 = 9)) ∨
      (columnSum a A 0 = 10 ∧ columnSum a A 1 = 0 ∧
        columnSum a A 2 = 2 ∧ columnSum a A 3 = 0 ∧
        (columnSum a A 4 = 9 ∨ columnSum a A 4 = 17 ∨
          columnSum a A 4 = 18)) := by
    rcases hWhole.2.1.2 with h0 | h1 | h2 | h3 | h4
    · exact Or.inr ⟨hAHead,h0.2.1,h0.2.2.1,h0.2.2.2.1,
        Or.inr (Or.inl h0.2.2.2.2)⟩
    · exact Or.inl ⟨hAHead,h1.2.1,h1.2.2.1,h1.2.2.2.1,
        Or.inl h1.2.2.2.2⟩
    · exact Or.inr ⟨hAHead,h2.2.1,h2.2.2.1,h2.2.2.2.1,
        Or.inl h2.2.2.2.2⟩
    · exact Or.inr ⟨hAHead,h3.2.1,h3.2.2.1,h3.2.2.2.1,
        Or.inr (Or.inr h3.2.2.2.2)⟩
    · exact Or.inl ⟨hAHead,h4.2.1,h4.2.2.1,h4.2.2.2.1,
        Or.inr h4.2.2.2.2⟩
  rcases hOGroup with hHighWord | hThreeWord
  · have hPWhole :=
      TenNineElevenZeroHighParents.numeric_ten_nine_eleven_zero_eight_nine_parents
        n (t - 2) hn hClock.1 p a P A hpPrevious ha hAFive hHighWord
    have hRetainedP := hPWhole
    rcases hPWhole with
      ⟨_hP5,hPZero,_hPA,_hPWidth,_hPMap,hP0,hP1,hP2,hP3,
        _hPLow1,_hPLow2,_hPLow3,_hPLow4,_hPLow5,
        _hPBack1,_hPBack2,_hPBack3,_hPBack4,hPTail⟩
    refine ⟨hRetainedM,Or.inl hRetainedP,?_,?_⟩
    · intro hSeventeen
      have hA4Eight : columnSum a A 4 = 8 := by
        rcases (hRetainedM.2.2.1 hSeventeen).2.2 with hLow | hHigh
        · have hImpossible : (9 : Nat) = 0 := hHighWord.2.1.symm.trans hLow.1
          cases hImpossible
        · exact hHigh.2.2.2
      left
      rcases hPTail with hEight | hNine
      · exact ⟨hP0,hP1,hP2,hP3,hEight.2.1,hPZero⟩
      · have hImpossible : (8 : Nat) = 9 := hA4Eight.symm.trans hNine.1
        cases hImpossible
    · intro hEighteen
      have hA4Nine : columnSum a A 4 = 9 := by
        rcases (hRetainedM.2.2.2 hEighteen).2.2 with hLowNine | hLowEighteen | hHigh
        · have hImpossible : (9 : Nat) = 0 := hHighWord.2.1.symm.trans hLowNine.1
          cases hImpossible
        · have hImpossible : (9 : Nat) = 0 := hHighWord.2.1.symm.trans hLowEighteen.1
          cases hImpossible
        · exact hHigh.2.2.2
      left
      rcases hPTail with hEight | hNine
      · have hImpossible : (9 : Nat) = 8 := hA4Nine.symm.trans hEight.1
        cases hImpossible
      · exact ⟨hP0,hP1,hP2,hP3,hNine.2.1,hPZero⟩
  · have hPWhole := OThreeRemainingPParents.o_three_remaining_p_parents
      n (t - 2) hn hClock.2.1 p a P A hpPrevious ha hAFive hThreeWord
    have hRetainedP := hPWhole
    rcases hPWhole with
      ⟨_hA9,_hP8,hPGrow,_hAP,_hPWidth,_hPMap,hP0,hP1,hP2,hP3,
        _hPLow1,_hPLow2,_hPLow3,_hPLow4,
        _hPBack1,_hPBack2,_hPBack3,_hPBack4,_hPBack5,hPTail⟩
    refine ⟨hRetainedM,Or.inr hRetainedP,?_,?_⟩
    · intro hSeventeen
      have hA4Seventeen : columnSum a A 4 = 17 := by
        rcases (hRetainedM.2.2.1 hSeventeen).2.2 with hLow | hHigh
        · exact hLow.2.2.2
        · have hImpossible : (0 : Nat) = 9 := hThreeWord.2.1.symm.trans hHigh.1
          cases hImpossible
      right
      rcases hPTail with hNine | hSeventeen | hEighteen
      · have hImpossible : (17 : Nat) = 9 := hA4Seventeen.symm.trans hNine.1
        cases hImpossible
      · exact ⟨hP0,hP1,hP2,hP3,hSeventeen.2.1,hPGrow⟩
      · have hImpossible : (17 : Nat) = 18 := hA4Seventeen.symm.trans hEighteen.1
        cases hImpossible
    · intro hEighteen
      have hA4Cases : columnSum a A 4 = 9 ∨ columnSum a A 4 = 18 := by
        rcases (hRetainedM.2.2.2 hEighteen).2.2 with hLowNine | hLowEighteen | hHigh
        · exact Or.inl hLowNine.2.2.2
        · exact Or.inr hLowEighteen.2.2.2
        · have hImpossible : (0 : Nat) = 9 := hThreeWord.2.1.symm.trans hHigh.1
          cases hImpossible
      rcases hPTail with hNine | hSeventeen | hEighteen
      · exact Or.inr (Or.inl ⟨hP0,hP1,hP2,hP3,hNine.2.1,hPGrow⟩)
      · rcases hA4Cases with hNine | hEighteen
        · have hImpossible : (9 : Nat) = 17 := hNine.symm.trans hSeventeen.1
          cases hImpossible
        · have hImpossible : (18 : Nat) = 17 := hEighteen.symm.trans hSeventeen.1
          cases hImpossible
      · exact Or.inr (Or.inr ⟨hP0,hP1,hP2,hP3,hEighteen.2.1,hPGrow⟩)

#print axioms m_high_four_generation_p_five_reduction
end P196.Direct196Nongrowth.MHighFourGenerationPFiveReduction
