import P196.Direct196Nongrowth.MTwoTwoFourFourHighParents
import P196.Direct196Nongrowth.NHighFiveRemainingOParents

/-!
SOURCE_ONLY_UNCOMPILED.
Compose the fixed M-high and N-five suppliers on the SAME supplied
O(a,A), N(m,N), M(k,M) witnesses at t-2, t-1, t.
Both complete supplier results are retained as the first two conjuncts.
The final implications give the two O alternatives for M4=17 and the
three O alternatives for M4=18, with the correlated N tail/back bit.
All remaining low/reflected bits and both bounded output maps stay
literal in the retained results. No occurrence or function equality
premise is added.

Dependency status at construction: selected M-high compile/kernel
passed but its full audit timed out; N-first native outcome is unknown;
N-five and O-cut native runs are unexecuted. No native acceptance is
claimed or tested by this source-only composition.
-/
namespace P196.Direct196Nongrowth.MHighFiveOGrandparents

open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

private theorem age_six_orders (t : Nat) (ht : 6 ≤ t) :
    1 ≤ t ∧ 5 ≤ t-1 := by
  omega

private theorem two_step_clock (t : Nat) : (t-1)-1=t-2 := by
  omega

theorem m_high_five_o_grandparents
    (n t : Nat) (hn : 0 < n) (ht : 6 ≤ t)
    (a m k : Nat → Nat) (A N M : Nat)
    (ha : Canonical (orbit n (t - 2)) a A)
    (hm : Canonical (orbit n (t - 1)) m N)
    (hk : Canonical (orbit n t) k M) (hM : 5 ≤ M)
    (hWord : columnSum k M 0 = 2 ∧ columnSum k M 1 = 2 ∧
      columnSum k M 2 = 4 ∧ columnSum k M 3 = 4 ∧
      (columnSum k M 4 = 17 ∨ columnSum k M 4 = 18)) :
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
          (columnSum a A) 3 = 0 ∧ (columnSum a A) 4 = 9))) := by
  obtain ⟨htOne,htFive⟩ := age_six_orders t ht
  have hMWhole := MTwoTwoFourFourHighParents.m_two_two_four_four_high_parents
    n t hn htOne m k N M hm hk hM hWord
  have hRetainedM := hMWhole
  rcases hMWhole with
    ⟨_hM9,hN9,_hNZero,_hNM,_hNWidth,_hNMap,hN0,hN1,hN2,hN3,
      _hNLow1,_hNLow2,_hNLow3,_hNLow4,_hNLow5,
      _hNBack1,_hNBack2,_hNBack3,_hNBack4,hTail⟩
  have hNFive : 5 ≤ N := Nat.le_trans (by decide : 5 ≤ 9) hN9
  have hNWord :
      columnSum m N 0 = 1 ∧ columnSum m N 1 = 1 ∧
      columnSum m N 2 = 2 ∧ columnSum m N 3 = 2 ∧
      (columnSum m N 4 = 8 ∨ columnSum m N 4 = 9) := by
    refine ⟨hN0,hN1,hN2,hN3,?_⟩
    rcases hTail with hEight | hNine
    · exact Or.inl hEight.2.1
    · exact Or.inr hNine.2.1
  have haPrevious : Canonical (orbit n ((t - 1) - 1)) a A := by
    rw [two_step_clock t]
    exact ha
  have hNWhole := NHighFiveRemainingOParents.n_one_one_two_two_high_five_parents
    n (t - 1) hn htFive a m A N haPrevious hm hNFive hNWord
  refine ⟨hRetainedM,hNWhole,?_,?_⟩
  · intro hSeventeen
    have hEight :
        columnSum m N 4 = 8 ∧ backCarry (columnSum m N) N 5 = 1 := by
      rcases hTail with hEight | hNine
      · exact hEight.2
      · have hImpossible : (17 : Nat) = 18 := hSeventeen.symm.trans hNine.1
        cases hImpossible
    refine ⟨hEight.1,hEight.2,?_⟩
    rcases hNWhole.2 with h0 | h1 | h2 | h3 | h4
    · exact Or.inl h0.2
    · exact Or.inr h1.2
    · have hImpossible : (8 : Nat) = 9 := hEight.1.symm.trans h2.1
      cases hImpossible
    · have hImpossible : (8 : Nat) = 9 := hEight.1.symm.trans h3.1
      cases hImpossible
    · have hImpossible : (8 : Nat) = 9 := hEight.1.symm.trans h4.1
      cases hImpossible
  · intro hEighteen
    have hNine :
        columnSum m N 4 = 9 ∧ backCarry (columnSum m N) N 5 = 0 := by
      rcases hTail with hEight | hNine
      · have hImpossible : (18 : Nat) = 17 := hEighteen.symm.trans hEight.1
        cases hImpossible
      · exact hNine.2
    refine ⟨hNine.1,hNine.2,?_⟩
    rcases hNWhole.2 with h0 | h1 | h2 | h3 | h4
    · have hImpossible : (9 : Nat) = 8 := hNine.1.symm.trans h0.1
      cases hImpossible
    · have hImpossible : (9 : Nat) = 8 := hNine.1.symm.trans h1.1
      cases hImpossible
    · exact Or.inl h2.2
    · exact Or.inr (Or.inl h3.2)
    · exact Or.inr (Or.inr h4.2)

#print axioms m_high_five_o_grandparents
end P196.Direct196Nongrowth.MHighFiveOGrandparents
