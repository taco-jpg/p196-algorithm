import P196.Direct196Nongrowth.FourZero13IndexFourTenMarker
import P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth

/-!
Transport the accepted physical second-growth strip to the SAME actual
zero13 value-ten history h -> g -> e. The generic theorem is applied
directly to columnSum g W. Both complete actual column joins are retained;
no equality of coefficient functions outside their finite widths is used.

Source-only checkpoint. FourZero13IndexFourTenMarker is the pending007
dependency. This new module is outside that frozen gate. No final-palindrome
premise or actual LowMarkerExit membership is introduced.
-/
namespace Direct196Nongrowth.FourZero13IndexFourTenSecondMarker

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open Direct196Nongrowth.GlobalFrontier

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- The same marker from the actual value-ten branch survives both growths.
The result keeps every field of the supplied h-to-g marker history, then
adds the real carry interval of g and the exact e prefix and neutral strip.
In particular e_j=h_j<=8 at the same j>=5. The four-run hypothesis is used
without adding a final-palindrome or no-earlier-palindrome premise. -/
theorem actual196_four_run_zero13_index_four_ten_second_marker
    (t L W : Nat) (d e g : Nat → Nat) (ht : 110 ≤ t)
    (hrun : NongrowthRun t L 4 d e)
    (hg : Canonical (orbit 196 (t - 4)) g W)
    (hov : carry (columnSum g W) W = 1)
    (he1 : columnSum e L 1 = 0) (he3 : columnSum e L 3 = 0)
    (he4 : columnSum e L 4 = 10) :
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
      carry (columnSum g W) W = 1 ∧ nextWidth (columnSum g W) W = L ∧
      columnSum g W 0 = 10 ∧ columnSum g W 1 = 9 ∧
      columnSum g W 2 = 0 ∧ columnSum g W 3 = 0 ∧
      (∀ i, 4 ≤ i → i ≤ j →
        carry (columnSum g W) i = 0 ∧ carry (columnSum g W) (W - i) = 1) ∧
      columnSum e L 0 = 1 ∧ columnSum e L 1 = 0 ∧
      columnSum e L 2 = 10 ∧ columnSum e L 3 = 0 ∧
      columnSum e L 4 = 10 ∧
      (∀ i, 5 ≤ i → i < j → columnSum e L i = 9) ∧
      columnSum e L j = columnSum h U j ∧ columnSum e L j ≤ 8 := by
  obtain ⟨h, U, j, hh, hcarry, hUW, hWL, hcolumns, gcolumns,
      h0, h1, h2, h3, hh4, hg4, hcg4, hback, hin, hU,
      hj5, hjhi, hsmall, hpre, hports, gstrip, gmarker, gjlower, gjupper⟩ :=
    FourZero13IndexFourTenMarker.actual196_four_run_zero13_index_four_ten_marker
      t L W d e g ht hrun hg hov he1 he3 he4
  have ha := NormalizationBridge.canonical_admissible _ _ _ hh
  have ga := NormalizationBridge.canonical_admissible _ _ _ hg
  obtain ⟨_, _, hout0, hout1, hout2, hout3⟩ :=
    P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion.source_prefix_output
      (columnSum h U) U ha (by omega) h0 h1 h2 h3
  have hg0 : columnSum g W 0 = 10 :=
    (hcolumns 0 (by omega)).symm.trans hout0
  have hg1 : columnSum g W 1 = 9 :=
    (hcolumns 1 (by omega)).symm.trans hout1
  have hg2 : columnSum g W 2 = 0 :=
    (hcolumns 2 (by omega)).symm.trans hout2
  have hg3 : columnSum g W 3 = 0 :=
    (hcolumns 3 (by omega)).symm.trans (hout3.trans hin)
  obtain ⟨hcg, hnext, gports, houtE0, houtE1, houtE2, houtE3, houtE4,
      outputStrip, outputMarker⟩ :=
    P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth.high_marker_output_strip
      (columnSum g W) W j ga hg0 hg1 hg2 hg3 hj5 (by omega)
      gstrip gjlower gjupper
  have hnextL : nextWidth (columnSum g W) W = L := hnext.trans hWL
  have he0' : columnSum e L 0 = 1 :=
    (gcolumns 0 (by omega)).symm.trans houtE0
  have he1' : columnSum e L 1 = 0 :=
    (gcolumns 1 (by omega)).symm.trans houtE1
  have he2' : columnSum e L 2 = 10 :=
    (gcolumns 2 (by omega)).symm.trans houtE2
  have he3' : columnSum e L 3 = 0 :=
    (gcolumns 3 (by omega)).symm.trans houtE3
  have he4' : columnSum e L 4 = 10 :=
    (gcolumns 4 (by omega)).symm.trans houtE4
  have estrip : ∀ i, 5 ≤ i → i < j → columnSum e L i = 9 := by
    intro i hi hij
    exact (gcolumns i (by omega)).symm.trans (outputStrip i hi hij)
  have emarker : columnSum e L j = columnSum h U j := by
    have hj := (gcolumns j (by omega)).symm.trans outputMarker
    omega
  have esmall : columnSum e L j ≤ 8 := by
    rw [emarker]
    exact hsmall
  exact ⟨h, U, j, hh, hcarry, hUW, hWL, hcolumns, gcolumns,
    h0, h1, h2, h3, hh4, hg4, hcg4, hback, hin, hU,
    hj5, hjhi, hsmall, hpre, hports, gstrip, gmarker, gjlower, gjupper,
    hcg, hnextL, hg0, hg1, hg2, hg3, gports,
    he0', he1', he2', he3', he4', estrip, emarker, esmall⟩

#print axioms actual196_four_run_zero13_index_four_ten_second_marker

end Direct196Nongrowth.FourZero13IndexFourTenSecondMarker
