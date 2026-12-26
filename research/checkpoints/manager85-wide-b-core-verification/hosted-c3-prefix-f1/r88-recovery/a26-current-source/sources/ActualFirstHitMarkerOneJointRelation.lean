import P196.Direct196Nongrowth.ActualFirstHitMarkerEmptyCollar
import P196.Direct196Nongrowth.ActualFirstHitMarkerTransport
import P196.Actual196NongrowthAdjacency.ZeroGapEmptyCollarOneJointRelation

/-!
SOURCE_ONLY: preserve the accepted6107 SAME actual witness and its full case split,
then append a marker1 profile conditional on j=5 and qj=1.
The physical relation is a separate new source-only module.
Only finite row congruence and explicit carry-index equality are used.
No actual196 exclusion or P196 resolution is claimed.
-/
namespace Direct196Nongrowth.ActualFirstHitMarkerOneJointRelation

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open Direct196Nongrowth.GlobalFrontier

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem actual196_four_run_zero13_ten_marker_one_joint_relation (t L W : Nat)
    (d e g : Nat → Nat) (ht : 110 ≤ t)
    (hrun : NongrowthRun t L 4 d e)
    (hg : Canonical (orbit 196 (t - 4)) g W)
    (hov : carry (columnSum g W) W = 1)
    (he1 : columnSum e L 1 = 0) (he3 : columnSum e L 3 = 0)
    (he4 : columnSum e L 4 = 10)
    (hlow : ∀ i, i < L → columnSum d L i ≤ 9) :
    ∃ (h : Nat → Nat) (U j : Nat),
      Canonical (orbit 196 (t - 5)) h U ∧
      carry (columnSum h U) U = 1 ∧ U + 1 = W ∧ W + 1 = L ∧
      (∀ i, i < W → nextColumns (columnSum h U) U i = columnSum g W i) ∧
      (∀ i, i < L → nextColumns (columnSum g W) W i = columnSum e L i) ∧
      columnSum h U 0 = 9 ∧ columnSum h U 1 = 9 ∧
      columnSum h U 2 = 10 ∧ columnSum h U 3 = 9 ∧
      columnSum h U 4 = 9 ∧ columnSum g W 4 = 9 ∧
      carry (columnSum g W) 4 = 0 ∧ carry (columnSum g W) (W - 4) = 1 ∧
      carry (columnSum h U) (U - 4) = 0 ∧ 29 ≤ U ∧
      5 ≤ j ∧ j < U - 4 ∧ columnSum h U j ≤ 8 ∧
      (∀ i, 4 ≤ i → i < j → columnSum h U i = 9) ∧
      (∀ i, 4 ≤ i → i ≤ j →
        carry (columnSum h U) i = 1 ∧ carry (columnSum h U) (U - i) = 0) ∧
      (∀ i, 4 ≤ i → i < j → columnSum g W i = 9) ∧
      columnSum g W j = columnSum h U j + 10 ∧
      10 ≤ columnSum g W j ∧ columnSum g W j ≤ 18 ∧
      ((j = 5 ∧
          (columnSum h U j = 0 ∨ columnSum h U j = 1 ∨
            columnSum h U j = 2 ∨ columnSum h U j = 4 ∨
            columnSum h U j = 5 ∨ columnSum h U j = 7)) ∨
        (6 ≤ j ∧
          ((columnSum h U j = 4 ∧
            (columnSum h U (j+1) = 5 ∨ columnSum h U (j+1) = 7 ∨
              columnSum h U (j+1) = 8 ∨ columnSum h U (j+1) = 14 ∨
              columnSum h U (j+1) = 16 ∨ columnSum h U (j+1) = 17) ∧
            (columnSum e L (j+1) = 4 ∨ columnSum e L (j+1) = 7 ∨
              columnSum e L (j+1) = 8)) ∨
          (columnSum h U j = 7 ∧
            (columnSum h U (j+1) ≠ 1 ∧ columnSum h U (j+1) ≠ 5 ∧
              columnSum h U (j+1) ≠ 10 ∧ columnSum h U (j+1) ≠ 14) ∧
            (columnSum e L (j+1) = 7 ∨ columnSum e L (j+1) = 8 ∨
              columnSum e L (j+1) = 9 ∨ columnSum e L (j+1) = 10 ∨
              columnSum e L (j+1) = 12 ∨ columnSum e L (j+1) = 13 ∨
              columnSum e L (j+1) = 14 ∨ columnSum e L (j+1) = 15) ∧
            (columnSum h U (j+1) = 9 →
              carry (columnSum h U) (U-(j+2)) = 0))) ∧
          (columnSum h U j = 4 → columnSum e L (j+1) = 4 →
            nextColumns (columnSum e L) L (j+1) = 9 ∧
            nextColumns (nextColumns (columnSum e L) L) L (j+1) = 9 ∧
            nextColumns (nextColumns (nextColumns (columnSum e L) L) L) L
              (j+1) = 9 ∧
            carry (columnSum e L) (L-(j+2)) = 1 ∧
            carry (nextColumns (columnSum e L) L) (L-(j+2)) = 1 ∧
            carry (nextColumns (nextColumns (columnSum e L) L) L)
              (L-(j+2)) = 1))) ∧
      (j = 5 → columnSum h U j = 1 →
        columnSum g W 6 = 7 ∧
        columnSum e L 6 = 9 ∧
        (columnSum e L 7 = 9 ∨ columnSum e L 7 = 14 ∨ columnSum e L 7 = 17) ∧
        nextColumns (columnSum e L) L 5 = 4 ∧
        nextColumns (nextColumns (columnSum e L) L) L 5 = 9 ∧
        nextColumns (nextColumns (nextColumns (columnSum e L) L) L) L 5 = 9 ∧
        nextColumns (columnSum e L) L 6 = 9 ∧
        nextColumns (nextColumns (columnSum e L) L) L 6 = 9 ∧
        nextColumns (nextColumns (nextColumns (columnSum e L) L) L) L 6 = 9 ∧
        carry (columnSum e L) (L-6) = 1 ∧
        carry (nextColumns (columnSum e L) L) (L-6) = 1 ∧
        carry (nextColumns (nextColumns (columnSum e L) L) L) (L-6) = 1 ∧
        carry (columnSum e L) (L-7) = 1 ∧
        carry (nextColumns (columnSum e L) L) (L-7) = 1 ∧
        carry (nextColumns (nextColumns (columnSum e L) L) L) (L-7) = 1 ∧
        carry (columnSum g W) 7 = 0 ∧ carry (columnSum g W) (W-6) = 0 ∧
        ((columnSum h U 6 = 6 ∧ carry (columnSum h U) 7 = 0 ∧
            carry (columnSum h U) (U-6) = 0) ∨
          (columnSum h U 6 = 15 ∧ carry (columnSum h U) 7 = 1 ∧
            carry (columnSum h U) (U-6) = 1))) := by
  obtain ⟨h, U, j, hh, hcarry, hUW, hWL, hcolumns, gcolumns,
      h0, h1, h2, h3, hh4, hg4, hcg4, hback, hin, hU,
      hj5, hjhi, hsmall, hpre, hports, gstrip, gmarker, gjlower, gjupper,
      hcases⟩ :=
    ActualFirstHitMarkerEmptyCollar.actual196_four_run_zero13_ten_marker_empty_collar
      t L W d e g ht hrun hg hov he1 he3 he4 hlow
  refine ⟨h, U, j, hh, hcarry, hUW, hWL, hcolumns, gcolumns,
    h0, h1, h2, h3, hh4, hg4, hcg4, hback, hin, hU,
    hj5, hjhi, hsmall, hpre, hports, gstrip, gmarker, gjlower, gjupper,
    hcases, ?_⟩
  intro hjfive hone
  let q : Nat → Nat := columnSum h U
  let g90 := nextColumns q U
  let W90 := nextWidth q U
  let e90 := nextColumns g90 W90
  let N90 := nextWidth g90 W90
  have ha : Admissible U q :=
    NormalizationBridge.canonical_admissible _ _ _ hh
  have hx5 : q 5 ≤ 8 := by
    have hhx : q j ≤ 8 := hsmall
    rw [hjfive] at hhx
    exact hhx
  have hx1 : q 5 = 1 := by
    have hhx : q j = 1 := hone
    rw [hjfive] at hhx
    exact hhx
  have htail :=
    ActualFirstHitMarkerTransport.accepted90_tail_premises_of_four_run
      t L U W d e g q hrun hlow hcarry hov hUW hWL hcolumns gcolumns
  dsimp only at htail
  obtain ⟨hW90, hN90, heq0, heq1, heq2, heq3,
    hc0, hc1, hc2, hlow90⟩ := htail
  have hprofile :=
    P196.Actual196NongrowthAdjacency.ZeroGapEmptyCollarOneJointRelation.physical_empty_collar_one_joint_relation
      q U ha (by omega) h0 h1 h2 h3 hh4 hx5 hx1 hc0 hc1 hc2 hlow90
  obtain ⟨_, _, _, _, hE6, hE7, hport06, hport16, hport26,
    hH5, hK5, hM5, hH6, hK6, hM6, hport07, hport17, hport27,
    hG6, hgport7, hgport6, hq6⟩ := hprofile
  have h5L : 5 < L := by omega
  have h6L : 6 < L := by omega
  have h7L : 7 < L := by omega
  have h6W : 6 < W := by omega
  have h7W : 7 ≤ W := by omega
  have hE7actual :
      columnSum e L 7 = 9 ∨ columnSum e L 7 = 14 ∨ columnSum e L 7 = 17 := by
    have hE7_at_e90 : e90 7 = 9 ∨ e90 7 = 14 ∨ e90 7 = 17 := hE7
    rcases hE7_at_e90 with hp | hp | hp
    · exact Or.inl ((heq0 7 h7L).symm.trans hp)
    · exact Or.inr (Or.inl ((heq0 7 h7L).symm.trans hp))
    · exact Or.inr (Or.inr ((heq0 7 h7L).symm.trans hp))
  have transfer_high
      (r s : Nat → Nat) (heq : ∀ i, i < L → r i = s i)
      (a : Nat) (hport_at_N : carry r (N90-a) = 1) :
      carry s (L-a) = 1 := by
    have hp := carry_congr_upto r s L heq (L-a) (Nat.sub_le L a)
    have hN : N90 = L := hN90
    have hindex : N90-a = L-a := congrArg (fun n : Nat => n-a) hN
    apply hp.symm.trans
    exact (congrArg (carry r) hindex).symm.trans hport_at_N
  have hgport7actual : carry (columnSum g W) 7 = 0 := by
    have hp := carry_congr_upto g90 (columnSum g W) W hcolumns 7 h7W
    have hgport7_at_g90 : carry g90 7 = 0 := hgport7
    exact hp.symm.trans hgport7_at_g90
  have hgport6actual : carry (columnSum g W) (W-6) = 0 := by
    have hp := carry_congr_upto g90 (columnSum g W) W hcolumns (W-6)
      (Nat.sub_le W 6)
    have hW : W90 = W := hW90
    have hindex : W90-6 = W-6 := congrArg (fun n : Nat => n-6) hW
    have hgport6_at_W : carry g90 (W90-6) = 0 := hgport6
    apply hp.symm.trans
    exact (congrArg (carry g90) hindex).symm.trans hgport6_at_W
  refine ⟨(hcolumns 6 h6W).symm.trans hG6,
    (heq0 6 h6L).symm.trans hE6, hE7actual,
    (heq1 5 h5L).symm.trans hH5, (heq2 5 h5L).symm.trans hK5,
    (heq3 5 h5L).symm.trans hM5,
    (heq1 6 h6L).symm.trans hH6, (heq2 6 h6L).symm.trans hK6,
    (heq3 6 h6L).symm.trans hM6, ?_, ?_, ?_, ?_, ?_, ?_,
    hgport7actual, hgport6actual, hq6⟩
  · exact transfer_high e90 (columnSum e L) heq0 6 hport06
  · exact transfer_high (nextColumns e90 N90) (nextColumns (columnSum e L) L)
      heq1 6 hport16
  · exact transfer_high (nextColumns (nextColumns e90 N90) N90)
      (nextColumns (nextColumns (columnSum e L) L) L) heq2 6 hport26
  · exact transfer_high e90 (columnSum e L) heq0 7 hport07
  · exact transfer_high (nextColumns e90 N90) (nextColumns (columnSum e L) L)
      heq1 7 hport17
  · exact transfer_high (nextColumns (nextColumns e90 N90) N90)
      (nextColumns (nextColumns (columnSum e L) L) L) heq2 7 hport27

#print axioms actual196_four_run_zero13_ten_marker_one_joint_relation
end Direct196Nongrowth.ActualFirstHitMarkerOneJointRelation
