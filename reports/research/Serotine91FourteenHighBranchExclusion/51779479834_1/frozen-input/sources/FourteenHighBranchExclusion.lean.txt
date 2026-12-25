import P196.Direct196Nongrowth.FourteenAncestorIncomingClock00111
import P196.Direct196Nongrowth.Prefix986FourthUpperBounds

/-!
A SAME-row c/b/f exclusion and the corresponding current-[1,7,15,14] refinement.
The complete incoming00111 parent statement is retained as the first conjunct.
The separate fourth-coordinate upper bound is imported, not reconstructed.
No inverse, orbit or finite enumeration is used.
-/
namespace P196.Direct196Nongrowth.FourteenHighBranchExclusion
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

private theorem ng_16_0_0 (x u v : Nat)
    (h : NGCell 16 0 0 x u v) : x = 8 ∧ u = 0 ∧ v = 0 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem ng_13_0_0 (x u v : Nat)
    (h : NGCell 13 0 0 x u v) : x = 6 ∧ u = 0 ∧ v = 1 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem ng_17_0_1 (x u v : Nat)
    (h : NGCell 17 0 1 x u v) : x = 18 ∧ u = 1 ∧ v = 1 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem high_branch_predecessor
    (n : Nat) (b f : Nat → Nat) (X U : Nat)
    (hb : Canonical n b X) (hf : Canonical (step n) f U)
    (hU : 6 ≤ U) (h0 : columnSum f U 0 = 18)
    (h1 : columnSum f U 1 = 16) (h2 : columnSum f U 2 = 13)
    (h3 : columnSum f U 3 = 17) :
    6 ≤ X ∧ U = X ∧
      columnSum b X 0 = 9 ∧ columnSum b X 1 = 8 ∧
      columnSum b X 2 = 6 ∧ columnSum b X 3 = 18 ∧
      carry (columnSum b X) X = 0 ∧
      carry (columnSum b X) (X-1) = 0 ∧
      carry (columnSum b X) (X-3) = 1 ∧
      NinePatterns (columnSum b X) := by
  obtain ⟨hX,hUX,hb0,hz,hback,hpatterns⟩ :=
    FourteenAncestorIncomingClock00111.numeric_outer_eighteen_prefix
      n b f X U hb hf hU h0 (Or.inr h1) (Or.inr h2)
  let q := columnSum b X
  have had : Admissible X q := NormalizationBridge.canonical_admissible n b X hb
  have hq0 : q 0 = 9 := hb0
  have hz' : carry q X = 0 := hz
  have hback' : carry q (X-1) = 0 := hback
  have hlow1 : carry q 1 = 0 := by
    change q 0 / 10 = 0
    rw [hq0]
  obtain ⟨_hwidth,hcols⟩ := next_agrees n b f X U hb hf
  have hcol1 : nextColumns q X 1 = 16 := (hcols 1 (by omega)).trans h1
  have hcol2 : nextColumns q X 2 = 13 := (hcols 2 (by omega)).trans h2
  have hcol3 : nextColumns q X 3 = 17 := (hcols 3 (by omega)).trans h3
  have hcell1 : NGCell 16 0 0 (q 1) (carry q 2) (carry q (X-2)) := by
    simpa only [show X-1-1 = X-2 by omega,hcol1,hlow1,hback'] using
      actual_ng_cell q X 1 had (by omega) hz'
  obtain ⟨hq1,hlow2,hback2⟩ := ng_16_0_0 _ _ _ hcell1
  have hcell2 : NGCell 13 0 0 (q 2) (carry q 3) (carry q (X-3)) := by
    simpa only [show X-1-2 = X-3 by omega,hcol2,hlow2,hback2] using
      actual_ng_cell q X 2 had (by omega) hz'
  obtain ⟨hq2,hlow3,hback3⟩ := ng_13_0_0 _ _ _ hcell2
  have hcell3 : NGCell 17 0 1 (q 3) (carry q 4) (carry q (X-4)) := by
    simpa only [show X-1-3 = X-4 by omega,hcol3,hlow3,hback3] using
      actual_ng_cell q X 3 had (by omega) hz'
  obtain ⟨hq3,_hlow4,_hback4⟩ := ng_17_0_1 _ _ _ hcell3
  exact ⟨hX,hUX,hb0,hq1,hq2,hq3,hz,hback,hback3,hpatterns⟩

theorem canonical_two_steps_no_high_branch
    (n : Nat) (c b f : Nat → Nat) (Y X U : Nat)
    (hc : Canonical n c Y) (hb : Canonical (step n) b X)
    (hf : Canonical (step (step n)) f U)
    (hU : 6 ≤ U) (h0 : columnSum f U 0 = 18)
    (h1 : columnSum f U 1 = 16) (h2 : columnSum f U 2 = 13)
    (h3 : columnSum f U 3 = 17) : False := by
  obtain ⟨hX,_hUX,hB0,hB1,hB2,hB3,_hGB,_hBback,_hBback3,hBpatterns⟩ :=
    high_branch_predecessor (step n) b f X U hb hf hU h0 h1 h2 h3
  obtain ⟨_hY,_hXY,_hC0,hGC,_hCback⟩ :=
    FourteenAncestorIncomingClock00111.numeric_nine_patterns_predecessor
      n c b Y X hc hb hX hB0 hBpatterns
  have hbound := Prefix986FourthUpperBounds.canonical_fourth_upper
    n c b Y X hc hb (by omega) hGC hB0 hB1 hB2
  omega

theorem numeric_after_two_no_high_branch
    (n t : Nat) (hn : 0 < n) (ht : 2 ≤ t)
    (f : Nat → Nat) (U : Nat) (hf : Canonical (orbit n t) f U)
    (hU : 6 ≤ U) (h0 : columnSum f U 0 = 18)
    (h1 : columnSum f U 1 = 16) (h2 : columnSum f U 2 = 13)
    (h3 : columnSum f U 3 = 17) : False := by
  obtain ⟨c,Y,hc⟩ := canonical_exists (orbit n (t-2)) (orbit_positive n hn _)
  obtain ⟨b,X,hb⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn _)
  have hstepCB : step (orbit n (t-2)) = orbit n (t-1) := by
    change orbit n (t-2+1) = orbit n (t-1)
    rw [show t-2+1 = t-1 by omega]
  have hstepBF : step (orbit n (t-1)) = orbit n t := by
    change orbit n (t-1+1) = orbit n t
    rw [show t-1+1 = t by omega]
  have hbStep : Canonical (step (orbit n (t-2))) b X := by
    rw [hstepCB]
    exact hb
  have hfDouble : Canonical (step (step (orbit n (t-2)))) f U := by
    rw [hstepCB,hstepBF]
    exact hf
  exact canonical_two_steps_no_high_branch (orbit n (t-2)) c b f Y X U
    hc hbStep hfDouble hU h0 h1 h2 h3

theorem actual196_no_high_branch
    (t : Nat) (f : Nat → Nat) (U : Nat)
    (hf : Canonical (orbit 196 t) f U) (hU : 6 ≤ U)
    (h0 : columnSum f U 0 = 18) (h1 : columnSum f U 1 = 16)
    (h2 : columnSum f U 2 = 13) (h3 : columnSum f U 3 = 17) : False := by
  obtain ⟨z,N,hz,_hLower,hUpper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have hNU : N = U :=
    (DecimalPrefixObstruction.canonical_columns_agree
      (orbit 196 t) z f N U hz hf).1
  have ht2 : 2 ≤ t := by omega
  exact numeric_after_two_no_high_branch 196 t (by decide) ht2
    f U hf hU h0 h1 h2 h3

theorem actual196_refined_clock00111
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
      ¬ (columnSum f U 1 = 16 ∧ columnSum f U 2 = 13 ∧ columnSum f U 3 = 17) := by
  have hHistory := FourteenAncestorIncomingClock00111.actual196_incoming_clock00111
    t c b f a e d Y X U V W L hc hb hf ha he hd hL h0 h1 h2 h3
  have hHistoryCopy := hHistory
  obtain ⟨_hFirst,_he3,_hA,_hLV,_ha2,_hAc3,_hAb2,hU,_hGF,_hVU,hF0,_hLU,
    _hTail⟩ := hHistoryCopy
  have hNo :
      ¬ (columnSum f U 1 = 16 ∧ columnSum f U 2 = 13 ∧ columnSum f U 3 = 17) := by
    intro ⟨hF1,hF2,hF3⟩
    obtain ⟨z,N,hz,_hLower,hUpper⟩ :=
      DecimalWidthGrowth.numeric196_width_bounds (t-3)
    have hNU : N = U :=
      (DecimalPrefixObstruction.canonical_columns_agree
        (orbit 196 (t-3)) z f N U hz hf).1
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
    exact canonical_two_steps_no_high_branch (orbit 196 (t-5)) c b f Y X U
      hc hbStep hfDouble hU hF0 hF1 hF2 hF3
  exact ⟨hHistory,hNo⟩

#print axioms canonical_two_steps_no_high_branch
#print axioms numeric_after_two_no_high_branch
#print axioms actual196_no_high_branch
#print axioms actual196_refined_clock00111
end P196.Direct196Nongrowth.FourteenHighBranchExclusion
