import P196.Direct196Nongrowth.GSixEightTwoFourNineParents
import P196.Direct196Nongrowth.HFiveFiniteRankCertificate
import P196.Direct196Nongrowth.FifteenTwoZeroObstruction

/-!
SOURCE_ONLY_UNCOMPILED.
At G age at least nine, the SAME supplied H predecessor lies in exactly two
necessary coefficient cases. The whole eleven-case supplier result is retained.
This composes existing source statements only; it does not assert occurrence,
recompute predecessors, or propagate ranks.
-/

namespace P196.Direct196Nongrowth.GSixEightTwoFourNineTwoHParents
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false

private theorem preceding_age (t : Nat) (ht : 9 ≤ t) :
    1 ≤ t ∧ 8 ≤ t - 1 := by
  omega

private theorem zero_h_family_member (q : Nat → Nat)
    (h0 : q 0 = 15) (h1 : q 1 = 11) (h2 : q 2 = 0)
    (h3 : q 3 = 4 ∨ q 3 = 13) (h4 : q 4 = 5 ∨ q 4 = 14) :
    wordPrefix q 5 ∈ P196.Direct196Nongrowth.HFiveFiniteRankCertificate.finiteHRoots := by
  rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4
  all_goals
    change [q 0,q 1,q 2,q 3,q 4] ∈
      P196.Direct196Nongrowth.HFiveFiniteRankCertificate.finiteHRoots
    rw [h0,h1,h2,h3,h4]
    decide

theorem g_six_eight_two_four_nine_two_h_parents
    (n t : Nat) (hn : 0<n) (ht : 9≤t)
    (h g : Nat→Nat) (J K : Nat)
    (hh : Canonical (orbit n (t-1)) h J)
    (hg : Canonical (orbit n t) g K) (hK : 5≤K)
    (hWord : columnSum g K 0=6 ∧ columnSum g K 1=8 ∧
      columnSum g K 2=2 ∧ columnSum g K 3=4 ∧ columnSum g K 4=9) :
    (10≤K ∧ 9≤J ∧ nextWidth (columnSum h J) J=K ∧
      (∀ i, i<K → nextColumns (columnSum h J) J i=columnSum g K i) ∧
      backCarry (columnSum h J) J 5≤1 ∧
      ((carry (columnSum h J) J=0 ∧ J=K ∧ (columnSum h J) 0=3 ∧ (columnSum h J) 1=4 ∧ (columnSum h J) 2=1 ∧ (columnSum h J) 3=2 ∧ (columnSum h J) 4=4 ∧
      carry (columnSum h J) 1=0 ∧ carry (columnSum h J) 2=0 ∧ carry (columnSum h J) 3=0 ∧ carry (columnSum h J) 4=0 ∧ carry (columnSum h J) 5=0 ∧
      backCarry (columnSum h J) J 1=0 ∧ backCarry (columnSum h J) J 2=0 ∧ backCarry (columnSum h J) J 3=0 ∧
      backCarry (columnSum h J) J 4=0 ∧ backCarry (columnSum h J) J 5=1) ∨
       (carry (columnSum h J) J=1 ∧ K=J+1 ∧ (columnSum h J) 0=15 ∧ carry (columnSum h J) 1=1 ∧ (((columnSum h J) 1=2 ∧ carry (columnSum h J) 2=0 ∧ backCarry (columnSum h J) J 1=0 ∧
        (columnSum h J) 2=0 ∧ carry (columnSum h J) 3=0 ∧ backCarry (columnSum h J) J 2=0 ∧ (((columnSum h J) 3=4 ∧ carry (columnSum h J) 4=0 ∧ backCarry (columnSum h J) J 3=0) ∨
       ((columnSum h J) 3=13 ∧ carry (columnSum h J) 4=1 ∧ backCarry (columnSum h J) J 3=1))) ∨
      ((columnSum h J) 1=11 ∧ carry (columnSum h J) 2=1 ∧ backCarry (columnSum h J) J 1=1 ∧
        (columnSum h J) 2=0 ∧ carry (columnSum h J) 3=0 ∧ backCarry (columnSum h J) J 2=0 ∧ (((columnSum h J) 3=4 ∧ carry (columnSum h J) 4=0 ∧ backCarry (columnSum h J) J 3=0) ∨
       ((columnSum h J) 3=13 ∧ carry (columnSum h J) 4=1 ∧ backCarry (columnSum h J) J 3=1))) ∨
      ((columnSum h J) 1=11 ∧ carry (columnSum h J) 2=1 ∧ backCarry (columnSum h J) J 1=1 ∧
        (columnSum h J) 2=9 ∧ carry (columnSum h J) 3=1 ∧ backCarry (columnSum h J) J 2=1 ∧
        (columnSum h J) 3=13 ∧ carry (columnSum h J) 4=1 ∧ backCarry (columnSum h J) J 3=1)) ∧ (((columnSum h J) 4=5 ∧ carry (columnSum h J) 5=0 ∧ backCarry (columnSum h J) J 4=0) ∨
       ((columnSum h J) 4=14 ∧ carry (columnSum h J) 5=1 ∧ backCarry (columnSum h J) J 4=1))))) ∧
    carry (columnSum h J) J = 1 ∧ K = J + 1 ∧
      columnSum h J 0 = 15 ∧ columnSum h J 1 = 11 ∧
      columnSum h J 2 = 9 ∧ columnSum h J 3 = 13 ∧
      carry (columnSum h J) 1 = 1 ∧ carry (columnSum h J) 2 = 1 ∧
      carry (columnSum h J) 3 = 1 ∧ carry (columnSum h J) 4 = 1 ∧
      backCarry (columnSum h J) J 1 = 1 ∧
      backCarry (columnSum h J) J 2 = 1 ∧
      backCarry (columnSum h J) J 3 = 1 ∧
      ((columnSum h J 4 = 5 ∧ carry (columnSum h J) 5 = 0 ∧
         backCarry (columnSum h J) J 4 = 0) ∨
       (columnSum h J 4 = 14 ∧ carry (columnSum h J) 5 = 1 ∧
         backCarry (columnSum h J) J 4 = 1)) ∧
      backCarry (columnSum h J) J 5 ≤ 1 := by
  have hTime := preceding_age t ht
  have hWhole :=
    P196.Direct196Nongrowth.GSixEightTwoFourNineParents.g_six_eight_two_four_nine_parents
      n t hn hTime.1 h g J K hh hg hK hWord
  have hJ5 : 5 ≤ J := Nat.le_trans (by decide : 5 ≤ 9) hWhole.2.1
  have hNoFinite :=
    P196.Direct196Nongrowth.HFiveFiniteRankCertificate.numeric_after_eight_no_five_h_roots
      n (t - 1) hn hTime.2 h J hh hJ5
  have hNoTriple :=
    P196.Direct196Nongrowth.FifteenTwoZeroObstruction.numeric_after_one_no_fifteen_two_zero
      n (t - 1) hn (Nat.le_trans (by decide : 1 ≤ 8) hTime.2) h J hh
      (Nat.le_trans (by decide : 3 ≤ 5) hJ5)
  refine ⟨hWhole,?_⟩
  rcases hWhole with ⟨_,_,_,_,hFree,hCases⟩
  rcases hCases with hNG | hGrowing
  · rcases hNG with ⟨_,_,hH0,hH1,hH2,hH3,hH4,_⟩
    exact False.elim (hNoFinite (by
      change [columnSum h J 0,columnSum h J 1,columnSum h J 2,
        columnSum h J 3,columnSum h J 4] ∈
          P196.Direct196Nongrowth.HFiveFiniteRankCertificate.finiteHRoots
      rw [hH0,hH1,hH2,hH3,hH4]
      decide))
  · rcases hGrowing with ⟨hGrow,hKJ,hH0,hLow1,hArms,hLast⟩
    rcases hArms with hTwo | hElevenZero | hElevenNine
    · rcases hTwo with ⟨hH1,_,_,hH2,_,_,_⟩
      exact False.elim (hNoTriple ⟨hH0,hH1,hH2⟩)
    · rcases hElevenZero with ⟨hH1,_,_,hH2,_,_,hThird⟩
      have hH3 : columnSum h J 3 = 4 ∨ columnSum h J 3 = 13 :=
        hThird.elim (fun z => Or.inl z.1) (fun z => Or.inr z.1)
      have hH4 : columnSum h J 4 = 5 ∨ columnSum h J 4 = 14 :=
        hLast.elim (fun z => Or.inl z.1) (fun z => Or.inr z.1)
      exact False.elim (hNoFinite
        (zero_h_family_member (columnSum h J) hH0 hH1 hH2 hH3 hH4))
    · rcases hElevenNine with
        ⟨hH1,hLow2,hBack1,hH2,hLow3,hBack2,hH3,hLow4,hBack3⟩
      exact ⟨hGrow,hKJ,hH0,hH1,hH2,hH3,hLow1,hLow2,hLow3,hLow4,
        hBack1,hBack2,hBack3,hLast,hFree⟩

#print axioms g_six_eight_two_four_nine_two_h_parents
end P196.Direct196Nongrowth.GSixEightTwoFourNineTwoHParents
