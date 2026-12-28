import P196.Direct196Nongrowth.EPrefixForcedGrowing
import P196.Direct196Nongrowth.FSixteenHighTailRankCertificate

/-!
Source-only composition of the fixed E-prefix predecessor supplier and the
fixed saved F16 high-tail certificate. Both supplied canonical witnesses
remain unchanged. The entire parent result is the first conjunct.
No inverse enumeration, new rank calculation or parent proof is repeated.
All new source remains uncompiled; no dependency admission is asserted here.
-/
namespace P196.Direct196Nongrowth.EPrefixFiveSurvivingFParents
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false

private theorem preceding_age (t : Nat) (ht : 11 ≤ t) :
    2 ≤ t ∧ 10 ≤ t - 1 := by
  omega

theorem e_prefix_five_surviving_f_parents
    (n t : Nat) (hn : 0 < n) (ht : 11 ≤ t)
    (f e : Nat → Nat) (M L : Nat)
    (hf : Canonical (orbit n (t - 1)) f M)
    (he : Canonical (orbit n t) e L) (hL : 5 ≤ L)
    (hWord : columnSum e L 0 = 3 ∧ columnSum e L 1 = 10 ∧
      columnSum e L 2 = 11 ∧ columnSum e L 3 = 14 ∧
      (columnSum e L 4 = 8 ∨ columnSum e L 4 = 4 ∨
       columnSum e L 4 = 9 ∨ columnSum e L 4 = 6)) :
    (8 ≤ M ∧ carry (columnSum f M) M = 1 ∧ L = M + 1 ∧
      (∀ i, i < L → nextColumns (columnSum f M) M i = columnSum e L i) ∧
      (columnSum f M) 0 = 12 ∧ (columnSum f M) 2 = 4 ∧ (columnSum f M) 3 = 9 ∧
      carry (columnSum f M) 1 = 1 ∧ carry (columnSum f M) 3 = 0 ∧ carry (columnSum f M) 4 = 0 ∧
      backCarry (columnSum f M) M 2 = 0 ∧ backCarry (columnSum f M) M 3 = 1 ∧
      backCarry (columnSum f M) M 4 = 1 ∧ backCarry (columnSum f M) M 5 ≤ 1 ∧
      (((columnSum f M) 1 = 7 ∧ carry (columnSum f M) 2 = 0 ∧ backCarry (columnSum f M) M 1 = 0) ∨
       ((columnSum f M) 1 = 16 ∧ carry (columnSum f M) 2 = 1 ∧ backCarry (columnSum f M) M 1 = 1)) ∧
      ((columnSum e L 4 = 8 ∧ (columnSum f M) 4 = 18 ∧ carry (columnSum f M) 5 = 1) ∨
       (columnSum e L 4 = 4 ∧ (columnSum f M) 4 = 14 ∧ carry (columnSum f M) 5 = 1) ∨
       (columnSum e L 4 = 9 ∧ (columnSum f M) 4 = 9 ∧ carry (columnSum f M) 5 = 0 ∧
         backCarry (columnSum f M) M 5 = 1) ∨
       (columnSum e L 4 = 6 ∧ (columnSum f M) 4 = 16 ∧ carry (columnSum f M) 5 = 1))) ∧
    ((((columnSum f M) 1 = 7 ∧ carry (columnSum f M) 2 = 0 ∧ backCarry (columnSum f M) M 1 = 0) ∧
      ((columnSum e L 4 = 8 ∧ (columnSum f M) 4 = 18 ∧ carry (columnSum f M) 5 = 1) ∨
       (columnSum e L 4 = 4 ∧ (columnSum f M) 4 = 14 ∧ carry (columnSum f M) 5 = 1) ∨
       (columnSum e L 4 = 9 ∧ (columnSum f M) 4 = 9 ∧ carry (columnSum f M) 5 = 0 ∧
         backCarry (columnSum f M) M 5 = 1) ∨
       (columnSum e L 4 = 6 ∧ (columnSum f M) 4 = 16 ∧ carry (columnSum f M) 5 = 1))) ∨
     (((columnSum f M) 1 = 16 ∧ carry (columnSum f M) 2 = 1 ∧ backCarry (columnSum f M) M 1 = 1) ∧
      columnSum e L 4 = 9 ∧ (columnSum f M) 4 = 9 ∧ carry (columnSum f M) 5 = 0 ∧
        backCarry (columnSum f M) M 5 = 1)) := by
  have hTime := preceding_age t ht
  have hParent :=
    P196.Direct196Nongrowth.EPrefixForcedGrowing.e_prefix_forces_growing_predecessor
      n t hn hTime.1 f e M L hf he hL hWord
  refine ⟨hParent, ?_⟩
  rcases hParent with
    ⟨hM8, _, _, _, hF0, hF2, hF3, _, _, _, _, _, _, _, hFirst, hFourth⟩
  rcases hFirst with hSeven | hSixteen
  · exact Or.inl ⟨hSeven, hFourth⟩
  · refine Or.inr ⟨hSixteen, ?_⟩
    have hM5 : 5 ≤ M := Nat.le_trans (by decide : 5 ≤ 8) hM8
    have hNo :=
      P196.Direct196Nongrowth.FSixteenHighTailRankCertificate.numeric_after_ten_no_high_tail
        n (t - 1) hn hTime.2 f M hf hM5
    rcases hFourth with hEight | hFour | hNine | hSix
    · exact False.elim (hNo (by
        change [columnSum f M 0, columnSum f M 1, columnSum f M 2,
            columnSum f M 3, columnSum f M 4] ∈
          [[12,16,4,9,18], [12,16,4,9,14], [12,16,4,9,16]]
        rw [hF0, hSixteen.1, hF2, hF3, hEight.2.1]
        exact List.mem_cons.mpr (Or.inl rfl)))
    · exact False.elim (hNo (by
        change [columnSum f M 0, columnSum f M 1, columnSum f M 2,
            columnSum f M 3, columnSum f M 4] ∈
          [[12,16,4,9,18], [12,16,4,9,14], [12,16,4,9,16]]
        rw [hF0, hSixteen.1, hF2, hF3, hFour.2.1]
        exact List.mem_cons.mpr
          (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))
    · exact hNine
    · exact False.elim (hNo (by
        change [columnSum f M 0, columnSum f M 1, columnSum f M 2,
            columnSum f M 3, columnSum f M 4] ∈
          [[12,16,4,9,18], [12,16,4,9,14], [12,16,4,9,16]]
        rw [hF0, hSixteen.1, hF2, hF3, hSix.2.1]
        exact List.mem_cons.mpr
          (Or.inr (List.mem_cons.mpr
            (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))

end P196.Direct196Nongrowth.EPrefixFiveSurvivingFParents
