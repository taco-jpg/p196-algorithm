import P196.Direct196Nongrowth.FourteenAncestorIncomingClock00111
import P196.Direct196Nongrowth.Prefix2518Exclusion

/-!
SAME c/b/f ancestry for the f-second7/third13 branch.
The entire existing actual incoming00111 conclusion is retained.
The generic2518 obstruction is imported; no inverse or orbit evaluation is used.
-/
namespace P196.Direct196Nongrowth.FourteenSevenThirteenExclusion
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
open P196.Direct196Nongrowth.FourteenAncestorIncomingClock00111
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def NGCell (out l b x u v : Nat) : Prop :=
  x ≤ 18 ∧ u ≤ 1 ∧ v ≤ 1 ∧
  u = (x+l)/10 ∧ b = (x+v)/10 ∧
  out + 10*(u+b) = 2*x+l+v

private theorem actual_ng_cell (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hz : carry q L = 0) :
    NGCell (nextColumns q L i) (carry q i) (carry q (L-i))
      (q i) (carry q (i+1)) (carry q (L-1-i)) := by
  exact ⟨ha.2.2.1 i hi,
    carry_bounded q L ha.2.2.1 (i+1) (Nat.succ_le_of_lt hi),
    carry_bounded q L ha.2.2.1 (L-1-i)
      (Nat.le_trans (Nat.sub_le (L-1) i) (Nat.sub_le L 1)),
    rfl, (folded_carry_transition q L i hi ha.2.2.2.1).2,
    next_column_no_overflow q L i hi ha.2.2.2.1 hz⟩

private theorem next_agrees
    (n : Nat) (e d : Nat → Nat) (W L : Nat)
    (he : Canonical n e W) (hd : Canonical (step n) d L) :
    nextWidth (columnSum e W) W = L ∧
      ∀ i, i < L → nextColumns (columnSum e W) W i = columnSum d L i := by
  let q := columnSum e W
  obtain ⟨f,hf,hrep⟩ := representation_next n e q W he (fun _ _ => rfl)
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step n) f d (nextWidth q W) L hf hd
  refine ⟨hw,?_⟩
  intro i hi
  exact (hrep i (by omega)).symm.trans (hcols i (by omega))

private theorem ng_3_0_1 (x u v : Nat)
    (h : NGCell 3 0 1 x u v) : x = 11 ∧ u = 1 ∧ v = 1 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem ng_7_0_0 (x u v : Nat)
    (h : NGCell 7 0 0 x u v) : x = 3 ∧ u = 0 ∧ v = 1 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem ng_13_0_1 (x u v : Nat)
    (h : NGCell 13 0 1 x u v) : x = 16 ∧ u = 1 ∧ v = 1 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem nongrowing_first_fourth_cases (out x u v : Nat)
    (hout : out = 8 ∨ out = 9 ∨ out = 17)
    (h : NGCell out 1 1 x u v) : x = 13 ∨ x = 14 ∨ x = 18 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  rcases hout with hout | hout | hout <;> omega

private theorem nongrowing_sixteen_one_one (x u v : Nat)
    (h : NGCell 16 1 1 x u v) : x = 17 ∧ u = 1 ∧ v = 1 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem nongrowing_second_fourth_cases (out x u v : Nat)
    (hout : out = 13 ∨ out = 14 ∨ out = 18)
    (h : NGCell out 1 1 x u v) : x = 16 ∨ x = 18 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  rcases hout with hout | hout | hout <;> omega

theorem canonical_seven_thirteen_older_prefix
    (n : Nat) (c b f : Nat → Nat) (Y X U : Nat)
    (hc : Canonical n c Y) (hb : Canonical (step n) b X)
    (hf : Canonical (step (step n)) f U)
    (hU : 6 ≤ U) (h0 : columnSum f U 0 = 18)
    (h1 : columnSum f U 1 = 7) (h2 : columnSum f U 2 = 13)
    (h3 : columnSum f U 3 = 8 ∨ columnSum f U 3 = 9 ∨ columnSum f U 3 = 17) :
    6 ≤ X ∧ 6 ≤ Y ∧ U = X ∧ X = Y ∧
      columnSum b X 0 = 9 ∧ columnSum b X 1 = 3 ∧ columnSum b X 2 = 16 ∧
      columnSum c Y 0 = 4 ∧ columnSum c Y 1 = 11 ∧ columnSum c Y 2 = 17 ∧
      (columnSum c Y 3 = 16 ∨ columnSum c Y 3 = 18) ∧
      carry (columnSum b X) X = 0 ∧ carry (columnSum c Y) Y = 0 := by
  obtain ⟨hX,hUX,hB0,hGB,hBback,hBpatterns⟩ :=
    FourteenAncestorIncomingClock00111.numeric_outer_eighteen_prefix
      (step n) b f X U hb hf hU h0 (Or.inl h1) (Or.inr h2)
  obtain ⟨hY,hXY,hC0,hGC,hCback⟩ :=
    FourteenAncestorIncomingClock00111.numeric_nine_patterns_predecessor
      n c b Y X hc hb hX hB0 hBpatterns
  let p := columnSum b X
  have hadB : Admissible X p := NormalizationBridge.canonical_admissible (step n) b X hb
  have hP0 : p 0 = 9 := hB0
  have hPz : carry p X = 0 := hGB
  have hPb1 : carry p (X-1) = 0 := hBback
  have hPc1 : carry p 1 = 0 := by
    change p 0 / 10 = 0
    rw [hP0]
  obtain ⟨_hBFwidth,hBFcols⟩ := next_agrees (step n) b f X U hb hf
  have hBF1 : nextColumns p X 1 = 7 := (hBFcols 1 (by omega)).trans h1
  have hBF2 : nextColumns p X 2 = 13 := (hBFcols 2 (by omega)).trans h2
  have hBF3 : nextColumns p X 3 = columnSum f U 3 := hBFcols 3 (by omega)
  have cellB1 : NGCell 7 0 0 (p 1) (carry p 2) (carry p (X-2)) := by
    simpa only [show X-1-1 = X-2 by omega,hBF1,hPc1,hPb1] using
      actual_ng_cell p X 1 hadB (by omega) hPz
  obtain ⟨hP1,hPc2,hPb2⟩ := ng_7_0_0 _ _ _ cellB1
  have cellB2 : NGCell 13 0 1 (p 2) (carry p 3) (carry p (X-3)) := by
    simpa only [show X-1-2 = X-3 by omega,hBF2,hPc2,hPb2] using
      actual_ng_cell p X 2 hadB (by omega) hPz
  obtain ⟨hP2,hPc3,hPb3⟩ := ng_13_0_1 _ _ _ cellB2
  have cellB3 : NGCell (columnSum f U 3) 1 1
      (p 3) (carry p 4) (carry p (X-4)) := by
    simpa only [show X-1-3 = X-4 by omega,hBF3,hPc3,hPb3] using
      actual_ng_cell p X 3 hadB (by omega) hPz
  have hP3 : p 3 = 13 ∨ p 3 = 14 ∨ p 3 = 18 :=
    nongrowing_first_fourth_cases _ _ _ _ h3 cellB3
  let q := columnSum c Y
  have hadC : Admissible Y q := NormalizationBridge.canonical_admissible n c Y hc
  have hQ0 : q 0 = 4 := hC0
  have hQz : carry q Y = 0 := hGC
  have hQb1 : carry q (Y-1) = 1 := hCback
  have hQc1 : carry q 1 = 0 := by
    change q 0 / 10 = 0
    rw [hQ0]
  obtain ⟨_hCBwidth,hCBcols⟩ := next_agrees n c b Y X hc hb
  have hCB1 : nextColumns q Y 1 = 3 := (hCBcols 1 (by omega)).trans hP1
  have hCB2 : nextColumns q Y 2 = 16 := (hCBcols 2 (by omega)).trans hP2
  have hCB3 : nextColumns q Y 3 = p 3 := hCBcols 3 (by omega)
  have cellC1 : NGCell 3 0 1 (q 1) (carry q 2) (carry q (Y-2)) := by
    simpa only [show Y-1-1 = Y-2 by omega,hCB1,hQc1,hQb1] using
      actual_ng_cell q Y 1 hadC (by omega) hQz
  obtain ⟨hQ1,hQc2,hQb2⟩ := ng_3_0_1 _ _ _ cellC1
  have cellC2 : NGCell 16 1 1 (q 2) (carry q 3) (carry q (Y-3)) := by
    simpa only [show Y-1-2 = Y-3 by omega,hCB2,hQc2,hQb2] using
      actual_ng_cell q Y 2 hadC (by omega) hQz
  obtain ⟨hQ2,hQc3,hQb3⟩ := nongrowing_sixteen_one_one _ _ _ cellC2
  have cellC3 : NGCell (p 3) 1 1 (q 3) (carry q 4) (carry q (Y-4)) := by
    simpa only [show Y-1-3 = Y-4 by omega,hCB3,hQc3,hQb3] using
      actual_ng_cell q Y 3 hadC (by omega) hQz
  have hQ3 : q 3 = 16 ∨ q 3 = 18 :=
    nongrowing_second_fourth_cases _ _ _ _ hP3 cellC3
  exact ⟨hX,hY,hUX,hXY,hB0,hP1,hP2,hC0,hQ1,hQ2,hQ3,hGB,hGC⟩

private theorem source_fourth_cases (q : Nat → Nat) (W r : Nat)
    (h : FourteenAncestorGrowthRefinement.GrowthSource q W r) :
    q 3 = 8 ∨ q 3 = 9 ∨ q 3 = 17 := by
  obtain ⟨_hW,_h0,_hc1,_hSecond,_hThird,hFourth⟩ := h
  rcases hFourth with
    ⟨_hr,_hq2,_hc3,_hb2,hq3,_hc4,_hb3,_hb4⟩ | ⟨_hr,hcases⟩
  · exact Or.inr (Or.inl hq3)
  · rcases hcases with hsmall | hlarge
    · exact Or.inl hsmall.1
    · exact Or.inr (Or.inr hlarge.1)

theorem actual196_no_seven_thirteen
    (t : Nat) (c b f a e d : Nat → Nat) (Y X U V W L : Nat)
    (hc : Canonical (orbit 196 (t-5)) c Y)
    (hb : Canonical (orbit 196 (t-4)) b X)
    (hf : Canonical (orbit 196 (t-3)) f U)
    (ha : Canonical (orbit 196 (t-2)) a V)
    (he : Canonical (orbit 196 (t-1)) e W)
    (hd : Canonical (orbit 196 t) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 1) (h1 : columnSum d L 1 = 7)
    (h2 : columnSum d L 2 = 15) (h3 : columnSum d L 3 = 14) :
    (Prefix1715SamePredecessor.Incoming (columnSum e W) W L 14 ∧
      columnSum e W 3 = 5 ∧
      Prefix10695Ancestry.GrowthIncoming (columnSum a V) V W ∧ L = V+2 ∧
      columnSum a V 2 = 11 ∧
      carry (columnSum a V) 3 = 1 ∧ carry (columnSum a V) (V-2) = 1 ∧
      6 ≤ U ∧ carry (columnSum f U) U = 1 ∧ V = U+1 ∧
      columnSum f U 0 = 18 ∧ L = U+3 ∧
      RefinedSourceCases f a U V ∧
      6 ≤ X ∧ 6 ≤ Y ∧ U = X ∧ X = Y ∧
      columnSum b X 0 = 9 ∧ columnSum c Y 0 = 4 ∧
      carry (columnSum b X) X = 0 ∧ carry (columnSum b X) (X-1) = 0 ∧
      carry (columnSum c Y) Y = 0 ∧ carry (columnSum c Y) (Y-1) = 1 ∧
      NinePatterns (columnSum b X) ∧ L = Y+3 ∧
      [carry (columnSum c Y) Y,carry (columnSum b X) X,
        carry (columnSum f U) U,carry (columnSum a V) V,
        carry (columnSum e W) W] = [0,0,1,1,1]) ∧
      ¬ (columnSum f U 1 = 7 ∧ columnSum f U 2 = 13) := by
  have hHistory := FourteenAncestorIncomingClock00111.actual196_incoming_clock00111
    t c b f a e d Y X U V W L hc hb hf ha he hd hL h0 h1 h2 h3
  have hHistoryCopy := hHistory
  obtain ⟨_hFirst,_he3,_hA,_hLV,_ha2,_hAc3,_hAb2,hU,_hGF,_hVU,hF0,_hLU,
    hRefined,_hX,hY,_hUX,_hXY,_hB0,_hC0,_hGB,_hBback,_hGC,_hCback,
    _hBpatterns,_hLY,_hClock⟩ := hHistoryCopy
  have hNo : ¬ (columnSum f U 1 = 7 ∧ columnSum f U 2 = 13) := by
    intro ⟨hF1,hF2⟩
    have hF3 : columnSum f U 3 = 8 ∨ columnSum f U 3 = 9 ∨ columnSum f U 3 = 17 := by
      rcases hRefined with ⟨_ha3,hsource,_hbound⟩ | ⟨_ha3,hsource,_hbound⟩
      · exact source_fourth_cases (columnSum f U) U 0 hsource
      · exact source_fourth_cases (columnSum f U) U 1 hsource
    obtain ⟨z,N,hz,_hLower,hUpper⟩ :=
      DecimalWidthGrowth.numeric196_width_bounds (t-5)
    have hNY : N = Y :=
      (DecimalPrefixObstruction.canonical_columns_agree
        (orbit 196 (t-5)) z c N Y hz hc).1
    have hAge2 : 2 ≤ t-5 := by omega
    have ht5 : 5 ≤ t := by omega
    have hstepCB : step (orbit 196 (t-5)) = orbit 196 (t-4) := by
      change orbit 196 (t-5+1) = orbit 196 (t-4)
      rw [show t-5+1 = t-4 by omega]
    have hstepBF : step (orbit 196 (t-4)) = orbit 196 (t-3) := by
      change orbit 196 (t-4+1) = orbit 196 (t-3)
      rw [show t-4+1 = t-3 by omega]
    have hbStep : Canonical (step (orbit 196 (t-5))) b X := by
      rw [hstepCB]
      exact hb
    have hfDouble : Canonical (step (step (orbit 196 (t-5)))) f U := by
      rw [hstepCB,hstepBF]
      exact hf
    obtain ⟨_hX',_hY',_hUX',_hXY',_hB0',_hB1',_hB2',hC0,hC1,hC2,hC3,
      _hGB',_hGC'⟩ :=
      canonical_seven_thirteen_older_prefix (orbit 196 (t-5)) c b f Y X U
        hc hbStep hfDouble hU hF0 hF1 hF2 hF3
    exact Prefix2518Exclusion.numeric_after_two_no_four_eleven_seventeen
      196 (t-5) (by decide) hAge2 c Y hc (by omega) hC0 hC1 hC2 hC3
  exact ⟨hHistory,hNo⟩

#print axioms canonical_seven_thirteen_older_prefix
#print axioms actual196_no_seven_thirteen
end P196.Direct196Nongrowth.FourteenSevenThirteenExclusion
