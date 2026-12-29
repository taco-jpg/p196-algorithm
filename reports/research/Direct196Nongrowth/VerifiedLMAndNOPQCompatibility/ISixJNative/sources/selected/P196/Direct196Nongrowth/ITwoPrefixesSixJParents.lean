import P196.Direct196Nongrowth.ITwoPrefixesJParents
import P196.Direct196Nongrowth.JSixteenFiniteRankCertificate

/-!
SOURCE_ONLY_UNCOMPILED.
At I age at least six, the SAME supplied J predecessor belongs to six
necessary coefficient cases. The complete twenty-two-case result is retained
as the first conjunct. Finite exclusions reuse the saved J16 rank certificate.
No occurrence premise, predecessor computation or rank propagation is added.
-/

namespace P196.Direct196Nongrowth.ITwoPrefixesSixJParents
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false

private theorem preceding_age (t : Nat) (ht : 6 ≤ t) :
    1 ≤ t ∧ 5 ≤ t - 1 := by
  omega

private theorem nongrowing_j_member (q : Nat → Nat)
    (h0 : q 0 = 3) (h1 : q 1 = 17) (h2 : q 2 = 16)
    (h3 : q 3 = 12) (h4 : q 4 = 10 ∨ q 4 = 13) :
    wordPrefix q 5 ∈
      P196.Direct196Nongrowth.JSixteenFiniteRankCertificate.finiteJRoots := by
  rcases h4 with h4 | h4
  all_goals
    change [q 0,q 1,q 2,q 3,q 4] ∈
      P196.Direct196Nongrowth.JSixteenFiniteRankCertificate.finiteJRoots
    rw [h0,h1,h2,h3,h4]
    decide

private theorem second_eight_j_member (q : Nat → Nat)
    (h0 : q 0 = 16) (h1 : q 1 = 8)
    (hRest :
      (((q 2 = 6 ∨ q 2 = 15) ∧ q 3 = 0 ∧
          (q 4 = 2 ∨ q 4 = 11 ∨ q 4 = 7 ∨ q 4 = 16)) ∨
       (q 2 = 15 ∧ q 3 = 9 ∧ (q 4 = 11 ∨ q 4 = 16)))) :
    wordPrefix q 5 ∈
      P196.Direct196Nongrowth.JSixteenFiniteRankCertificate.finiteJRoots := by
  rcases hRest with ⟨h2,h3,h4⟩ | ⟨h2,h3,h4⟩
  · rcases h2 with h2 | h2 <;>
      rcases h4 with h4 | h4 | h4 | h4
    all_goals
      change [q 0,q 1,q 2,q 3,q 4] ∈
        P196.Direct196Nongrowth.JSixteenFiniteRankCertificate.finiteJRoots
      rw [h0,h1,h2,h3,h4]
      decide
  · rcases h4 with h4 | h4
    all_goals
      change [q 0,q 1,q 2,q 3,q 4] ∈
        P196.Direct196Nongrowth.JSixteenFiniteRankCertificate.finiteJRoots
      rw [h0,h1,h2,h3,h4]
      decide

private theorem second_seventeen_six_j_member (q : Nat → Nat)
    (h0 : q 0 = 16) (h1 : q 1 = 17) (h2 : q 2 = 6)
    (h3 : q 3 = 0)
    (h4 : q 4 = 2 ∨ q 4 = 11 ∨ q 4 = 7 ∨ q 4 = 16) :
    wordPrefix q 5 ∈
      P196.Direct196Nongrowth.JSixteenFiniteRankCertificate.finiteJRoots := by
  rcases h4 with h4 | h4 | h4 | h4
  all_goals
    change [q 0,q 1,q 2,q 3,q 4] ∈
      P196.Direct196Nongrowth.JSixteenFiniteRankCertificate.finiteJRoots
    rw [h0,h1,h2,h3,h4]
    decide

theorem i_two_prefixes_six_j_parents
    (n t : Nat) (hn : 0 < n) (ht : 6 ≤ t)
    (j i : Nat → Nat) (J K : Nat)
    (hj : Canonical (orbit n (t - 1)) j J)
    (hi : Canonical (orbit n t) i K) (hK : 5 ≤ K)
    (hWord : columnSum i K 0 = 7 ∧ columnSum i K 1 = 15 ∧
      columnSum i K 2 = 14 ∧ columnSum i K 3 = 6 ∧
      (columnSum i K 4 = 2 ∨ columnSum i K 4 = 7)) :
    (9 ≤ K ∧ 8 ≤ J ∧
      nextWidth (columnSum j J) J = K ∧
      (∀ k, k < K → nextColumns (columnSum j J) J k = columnSum i K k) ∧
      backCarry (columnSum j J) J 5 ≤ 1 ∧
      ((carry (columnSum j J) J = 0 ∧ J = K ∧
        ((columnSum j J) 0 = 3 ∧ (columnSum j J) 1 = 17 ∧ (columnSum j J) 2 = 16 ∧ (columnSum j J) 3 = 12 ∧
      carry (columnSum j J) 1 = 0 ∧ carry (columnSum j J) 2 = 1 ∧ carry (columnSum j J) 3 = 1 ∧
      carry (columnSum j J) 4 = 1 ∧ carry (columnSum j J) 5 = 1 ∧
      backCarry (columnSum j J) J 1 = 1 ∧ backCarry (columnSum j J) J 2 = 1 ∧
      backCarry (columnSum j J) J 3 = 1 ∧ backCarry (columnSum j J) J 4 = 1 ∧
      ((columnSum i K 4 = 2 ∧ (columnSum j J) 4 = 10 ∧ backCarry (columnSum j J) J 5 = 1) ∨
       (columnSum i K 4 = 7 ∧ (columnSum j J) 4 = 13 ∧ backCarry (columnSum j J) J 5 = 0)))) ∨
       (carry (columnSum j J) J = 1 ∧ K = J + 1 ∧
        ((columnSum j J) 0 = 16 ∧ carry (columnSum j J) 1 = 1 ∧
      (((columnSum j J) 1 = 8 ∧ carry (columnSum j J) 2 = 0 ∧ backCarry (columnSum j J) J 1 = 0) ∨
       ((columnSum j J) 1 = 17 ∧ carry (columnSum j J) 2 = 1 ∧ backCarry (columnSum j J) J 1 = 1)) ∧
      (((((columnSum j J) 2 = 6 ∧ carry (columnSum j J) 3 = 0 ∧ backCarry (columnSum j J) J 2 = 0) ∨
         ((columnSum j J) 2 = 15 ∧ carry (columnSum j J) 3 = 1 ∧ backCarry (columnSum j J) J 2 = 1)) ∧
        (columnSum j J) 3 = 0 ∧ carry (columnSum j J) 4 = 0 ∧ backCarry (columnSum j J) J 3 = 0 ∧
        ((columnSum i K 4 = 2 ∧
          (((columnSum j J) 4 = 2 ∧ carry (columnSum j J) 5 = 0 ∧ backCarry (columnSum j J) J 4 = 0) ∨
           ((columnSum j J) 4 = 11 ∧ carry (columnSum j J) 5 = 1 ∧ backCarry (columnSum j J) J 4 = 1))) ∨
        (columnSum i K 4 = 7 ∧
          (((columnSum j J) 4 = 7 ∧ carry (columnSum j J) 5 = 0 ∧ backCarry (columnSum j J) J 4 = 0) ∨
           ((columnSum j J) 4 = 16 ∧ carry (columnSum j J) 5 = 1 ∧ backCarry (columnSum j J) J 4 = 1))))) ∨
       ((columnSum j J) 2 = 15 ∧ carry (columnSum j J) 3 = 1 ∧ backCarry (columnSum j J) J 2 = 1 ∧
        (columnSum j J) 3 = 9 ∧ carry (columnSum j J) 4 = 1 ∧ backCarry (columnSum j J) J 3 = 1 ∧
        backCarry (columnSum j J) J 4 = 1 ∧ carry (columnSum j J) 5 = 1 ∧
        ((columnSum i K 4 = 2 ∧ (columnSum j J) 4 = 11) ∨ (columnSum i K 4 = 7 ∧ (columnSum j J) 4 = 16)))))))) ∧
    carry (columnSum j J) J = 1 ∧ K = J + 1 ∧
      columnSum j J 0 = 16 ∧ columnSum j J 1 = 17 ∧ columnSum j J 2 = 15 ∧
      carry (columnSum j J) 1 = 1 ∧ carry (columnSum j J) 2 = 1 ∧
      carry (columnSum j J) 3 = 1 ∧
      backCarry (columnSum j J) J 1 = 1 ∧ backCarry (columnSum j J) J 2 = 1 ∧
      (((columnSum j J 3 = 0 ∧ carry (columnSum j J) 4 = 0 ∧
          backCarry (columnSum j J) J 3 = 0 ∧
          ((columnSum i K 4 = 2 ∧
            ((columnSum j J 4 = 2 ∧ carry (columnSum j J) 5 = 0 ∧
               backCarry (columnSum j J) J 4 = 0) ∨
             (columnSum j J 4 = 11 ∧ carry (columnSum j J) 5 = 1 ∧
               backCarry (columnSum j J) J 4 = 1))) ∨
           (columnSum i K 4 = 7 ∧
            ((columnSum j J 4 = 7 ∧ carry (columnSum j J) 5 = 0 ∧
               backCarry (columnSum j J) J 4 = 0) ∨
             (columnSum j J 4 = 16 ∧ carry (columnSum j J) 5 = 1 ∧
               backCarry (columnSum j J) J 4 = 1))))) ∨
        (columnSum j J 3 = 9 ∧ carry (columnSum j J) 4 = 1 ∧
          backCarry (columnSum j J) J 3 = 1 ∧
          backCarry (columnSum j J) J 4 = 1 ∧ carry (columnSum j J) 5 = 1 ∧
          ((columnSum i K 4 = 2 ∧ columnSum j J 4 = 11) ∨
           (columnSum i K 4 = 7 ∧ columnSum j J 4 = 16))))) ∧
      backCarry (columnSum j J) J 5 ≤ 1 := by
  have hTime := preceding_age t ht
  have hWhole :=
    P196.Direct196Nongrowth.ITwoPrefixesJParents.i_two_prefixes_j_parents
      n t hn hTime.1 j i J K hj hi hK hWord
  have hJ5 : 5 ≤ J := Nat.le_trans (by decide : 5 ≤ 8) hWhole.2.1
  have hNoFinite :=
    P196.Direct196Nongrowth.JSixteenFiniteRankCertificate.numeric_after_five_no_sixteen_j_roots
      n (t - 1) hn hTime.2 j J hj hJ5
  refine ⟨hWhole,?_⟩
  rcases hWhole with ⟨_,_,_,_,hFree,hCases⟩
  rcases hCases with hNG | hGrowing
  · rcases hNG with
      ⟨_,_,hQ0,hQ1,hQ2,hQ3,_,_,_,_,_,_,_,_,_,hTail⟩
    have hLast : columnSum j J 4 = 10 ∨ columnSum j J 4 = 13 :=
      hTail.elim (fun z => Or.inl z.2.1) (fun z => Or.inr z.2.1)
    exact False.elim (hNoFinite
      (nongrowing_j_member (columnSum j J) hQ0 hQ1 hQ2 hQ3 hLast))
  · rcases hGrowing with ⟨hGrow,hKJ,hQ0,hLow1,hSecond,hBranches⟩
    rcases hSecond with hEight | hSeventeen
    · have hReduced :
          ((((columnSum j J 2 = 6 ∨ columnSum j J 2 = 15) ∧
               columnSum j J 3 = 0 ∧
               (columnSum j J 4 = 2 ∨ columnSum j J 4 = 11 ∨
                 columnSum j J 4 = 7 ∨ columnSum j J 4 = 16)) ∨
            (columnSum j J 2 = 15 ∧ columnSum j J 3 = 9 ∧
               (columnSum j J 4 = 11 ∨ columnSum j J 4 = 16)))) := by
        rcases hBranches with hZero | hNine
        · rcases hZero with ⟨hThird,hQ3,_,_,hTail⟩
          have hQ2 : columnSum j J 2 = 6 ∨ columnSum j J 2 = 15 :=
            hThird.elim (fun z => Or.inl z.1) (fun z => Or.inr z.1)
          have hLast : columnSum j J 4 = 2 ∨ columnSum j J 4 = 11 ∨
              columnSum j J 4 = 7 ∨ columnSum j J 4 = 16 := by
            rcases hTail with ⟨_,hTail⟩ | ⟨_,hTail⟩
            · exact hTail.elim (fun z => Or.inl z.1)
                (fun z => Or.inr (Or.inl z.1))
            · exact hTail.elim (fun z => Or.inr (Or.inr (Or.inl z.1)))
                (fun z => Or.inr (Or.inr (Or.inr z.1)))
          exact Or.inl ⟨hQ2,hQ3,hLast⟩
        · rcases hNine with ⟨hQ2,_,_,hQ3,_,_,_,_,hTail⟩
          have hLast : columnSum j J 4 = 11 ∨ columnSum j J 4 = 16 :=
            hTail.elim (fun z => Or.inl z.2) (fun z => Or.inr z.2)
          exact Or.inr ⟨hQ2,hQ3,hLast⟩
      exact False.elim (hNoFinite
        (second_eight_j_member (columnSum j J) hQ0 hEight.1 hReduced))
    · rcases hSeventeen with ⟨hQ1,hLow2,hBack1⟩
      rcases hBranches with hZero | hNine
      · rcases hZero with ⟨hThird,hQ3,hLow4,hBack3,hTail⟩
        rcases hThird with hSix | hFifteen
        · have hLast : columnSum j J 4 = 2 ∨ columnSum j J 4 = 11 ∨
              columnSum j J 4 = 7 ∨ columnSum j J 4 = 16 := by
            rcases hTail with ⟨_,hTail⟩ | ⟨_,hTail⟩
            · exact hTail.elim (fun z => Or.inl z.1)
                (fun z => Or.inr (Or.inl z.1))
            · exact hTail.elim (fun z => Or.inr (Or.inr (Or.inl z.1)))
                (fun z => Or.inr (Or.inr (Or.inr z.1)))
          exact False.elim (hNoFinite
            (second_seventeen_six_j_member
              (columnSum j J) hQ0 hQ1 hSix.1 hQ3 hLast))
        · rcases hFifteen with ⟨hQ2,hLow3,hBack2⟩
          exact ⟨hGrow,hKJ,hQ0,hQ1,hQ2,hLow1,hLow2,hLow3,hBack1,hBack2,
            Or.inl ⟨hQ3,hLow4,hBack3,hTail⟩,hFree⟩
      · rcases hNine with ⟨hQ2,hLow3,hBack2,hQ3,hLow4,hBack3,hBack4,hLow5,hTail⟩
        exact ⟨hGrow,hKJ,hQ0,hQ1,hQ2,hLow1,hLow2,hLow3,hBack1,hBack2,
          Or.inr ⟨hQ3,hLow4,hBack3,hBack4,hLow5,hTail⟩,hFree⟩

#print axioms i_two_prefixes_six_j_parents
end P196.Direct196Nongrowth.ITwoPrefixesSixJParents
