import P196.Direct196Nongrowth.ActualElevenFifthIncomingClock0111
import P196.Direct196Nongrowth.FourteenAncestorThirdGrowth
import P196.Direct196Nongrowth.FourteenAncestorGrowthRefinement

/-!
SAME supplied c/b/f/a/e/d rows for current prefix [1,7,15,14].
The existing public outer18 predecessor theorem is consumed unchanged.
New scalar cases retain both low and reflected carry equations.
No inverse, orbit, finite census or native execution is used.
-/
namespace P196.Direct196Nongrowth.FourteenAncestorIncomingClock00111
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
open P196.Direct196Nongrowth.Prefix10690Ancestry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def NGCell (out l b x u v : Nat) : Prop :=
  x ≤ 18 ∧ u ≤ 1 ∧ v ≤ 1 ∧
  u = (x+l)/10 ∧ b = (x+v)/10 ∧
  out + 10*(u+b) = 2*x+l+v

private def GCell (out prev l back x u b v : Nat) : Prop :=
  x ≤ 18 ∧ u ≤ 1 ∧ b ≤ 1 ∧ v ≤ 1 ∧
  u = (x+l)/10 ∧ b = (x+v)/10 ∧
  out + 10*(u+back) = x+prev+l+b

private def OuterCell (out x u b : Nat) : Prop :=
  x ≤ 18 ∧ u ≤ 1 ∧ b ≤ 1 ∧
  u = x/10 ∧ 1 = (x+b)/10 ∧ out + 10*u = x+1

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

private theorem actual_g_cell (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hg : carry q L = 1) :
    GCell (nextColumns q L i) (q (i-1)) (carry q i)
      (carry q (L-i+1)) (q i) (carry q (i+1))
      (carry q (L-i)) (carry q (L-1-i)) := by
  exact ⟨ha.2.2.1 i hi,
    carry_bounded q L ha.2.2.1 (i+1) (Nat.succ_le_of_lt hi),
    carry_bounded q L ha.2.2.1 (L-i) (Nat.sub_le L i),
    carry_bounded q L ha.2.2.1 (L-1-i)
      (Nat.le_trans (Nat.sub_le (L-1) i) (Nat.sub_le L 1)),
    rfl, (folded_carry_transition q L i hi ha.2.2.2.1).2,
    next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hg⟩

private theorem actual_outer_cell (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hg : carry q L = 1) :
    OuterCell (nextColumns q L 0) (q 0) (carry q 1) (carry q (L-1)) := by
  have hh := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero] at hh
  exact ⟨ha.2.2.1 0 ha.1,
    carry_bounded q L ha.2.2.1 1 (Nat.succ_le_of_lt ha.1),
    carry_bounded q L ha.2.2.1 (L-1) (Nat.sub_le L 1),
    rfl, hg.symm.trans hh, next_column_overflow_outer q L ha.1 hg⟩

private theorem next_width_le_succ (q : Nat → Nat) (L : Nat) :
    nextWidth q L ≤ L+1 := by
  unfold nextWidth
  split <;> omega

private theorem ng_9_0_0 (x u v : Nat)
    (h : NGCell 9 0 0 x u v) : x = 4 ∧ u = 0 ∧ v = 1 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem grow_outer_nine (x u b : Nat) (h : OuterCell 9 x u b) :
    x = 18 ∧ u = 1 := by
  obtain ⟨hx,hu,hb,hl,hh,he⟩ := h
  omega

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

private theorem ng_4_0_0 (x u v : Nat)
    (h : NGCell 4 0 0 x u v) : x = 2 ∧ u = 0 ∧ v = 0 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem ng_7_0_0 (x u v : Nat)
    (h : NGCell 7 0 0 x u v) : x = 3 ∧ u = 0 ∧ v = 1 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem ng_16_0_0 (x u v : Nat)
    (h : NGCell 16 0 0 x u v) : x = 8 ∧ u = 0 ∧ v = 0 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem ng_4_0_1 (x u v : Nat)
    (h : NGCell 4 0 1 x u v) : x = 12 ∧ u = 1 ∧ v = 0 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem ng_13_0_1 (x u v : Nat)
    (h : NGCell 13 0 1 x u v) : x = 16 ∧ u = 1 ∧ v = 1 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem ng_13_0_0 (x u v : Nat)
    (h : NGCell 13 0 0 x u v) : x = 6 ∧ u = 0 ∧ v = 1 := by
  obtain ⟨hx,hu,hv,hl,hb,he⟩ := h
  omega

private theorem no_growing_second_three (x u b v : Nat)
    (h : GCell 3 18 1 1 x u b v) : False := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  omega

private theorem growing_second_eight (x u b v : Nat)
    (h : GCell 8 18 1 1 x u b v) :
    x = 9 ∧ u = 1 ∧ b = 0 ∧ v = 0 := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  omega

private theorem no_growing_third_two_six (z x u b v : Nat)
    (hz : z = 2 ∨ z = 6) (h : GCell z 9 1 0 x u b v) : False := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  rcases hz with hz | hz <;> omega

def NinePatterns (q : Nat → Nat) : Prop :=
  (q 1 = 3 ∧ (q 2 = 12 ∨ q 2 = 16)) ∨
    (q 1 = 8 ∧ (q 2 = 2 ∨ q 2 = 6))

theorem numeric_outer_eighteen_prefix
    (n : Nat) (b f : Nat → Nat) (X U : Nat)
    (hb : Canonical n b X) (hf : Canonical (step n) f U)
    (hU : 6 ≤ U) (houter : columnSum f U 0 = 18)
    (hsecond : columnSum f U 1 = 7 ∨ columnSum f U 1 = 16)
    (hthird : columnSum f U 2 = 4 ∨ columnSum f U 2 = 13) :
    6 ≤ X ∧ U = X ∧ columnSum b X 0 = 9 ∧
      carry (columnSum b X) X = 0 ∧ carry (columnSum b X) (X-1) = 0 ∧
      NinePatterns (columnSum b X) := by
  obtain ⟨hX,hUX,hb0,hz,hback⟩ :=
    ActualElevenFifthIncomingClock0111.numeric_outer_eighteen_predecessor
      n b f X U hb hf hU houter
  let q := columnSum b X
  have had : Admissible X q := NormalizationBridge.canonical_admissible n b X hb
  have hq0 : q 0 = 9 := hb0
  have hz' : carry q X = 0 := hz
  have hback' : carry q (X-1) = 0 := hback
  have hlow1 : carry q 1 = 0 := by
    change q 0 / 10 = 0
    rw [hq0]
  obtain ⟨_hwidth,hcols⟩ := next_agrees n b f X U hb hf
  have hcol1 : nextColumns q X 1 = columnSum f U 1 := hcols 1 (by omega)
  have hcol2 : nextColumns q X 2 = columnSum f U 2 := hcols 2 (by omega)
  have hcell1 : NGCell (columnSum f U 1) 0 0 (q 1)
      (carry q 2) (carry q (X-2)) := by
    simpa only [show X-1-1 = X-2 by omega, hcol1,hlow1,hback'] using
      actual_ng_cell q X 1 had (by omega) hz'
  have hcases : NinePatterns q := by
    change (q 1 = 3 ∧ (q 2 = 12 ∨ q 2 = 16)) ∨
      (q 1 = 8 ∧ (q 2 = 2 ∨ q 2 = 6))
    rcases hsecond with hseven | hsixteen
    · rw [hseven] at hcell1
      obtain ⟨hq1,hlow2,hback2⟩ := ng_7_0_0 _ _ _ hcell1
      have hcell2 : NGCell (columnSum f U 2) 0 1 (q 2)
          (carry q 3) (carry q (X-3)) := by
        simpa only [show X-1-2 = X-3 by omega,hcol2,hlow2,hback2] using
          actual_ng_cell q X 2 had (by omega) hz'
      rcases hthird with hfour | hthirteen
      · rw [hfour] at hcell2
        exact Or.inl ⟨hq1,Or.inl (ng_4_0_1 _ _ _ hcell2).1⟩
      · rw [hthirteen] at hcell2
        exact Or.inl ⟨hq1,Or.inr (ng_13_0_1 _ _ _ hcell2).1⟩
    · rw [hsixteen] at hcell1
      obtain ⟨hq1,hlow2,hback2⟩ := ng_16_0_0 _ _ _ hcell1
      have hcell2 : NGCell (columnSum f U 2) 0 0 (q 2)
          (carry q 3) (carry q (X-3)) := by
        simpa only [show X-1-2 = X-3 by omega,hcol2,hlow2,hback2] using
          actual_ng_cell q X 2 had (by omega) hz'
      rcases hthird with hfour | hthirteen
      · rw [hfour] at hcell2
        exact Or.inr ⟨hq1,Or.inl (ng_4_0_0 _ _ _ hcell2).1⟩
      · rw [hthirteen] at hcell2
        exact Or.inr ⟨hq1,Or.inr (ng_13_0_0 _ _ _ hcell2).1⟩
  exact ⟨hX,hUX,hb0,hz,hback,hcases⟩

private theorem source_of_nine_patterns
    (q : Nat → Nat) (W : Nat) (ha : Admissible W q)
    (hN : 6 ≤ nextWidth q W) (h0 : nextColumns q W 0 = 9)
    (hcases : NinePatterns (nextColumns q W)) :
    6 ≤ W ∧ carry q W = 0 ∧ q 0 = 4 ∧ carry q (W-1) = 1 := by
  have hwidth := next_width_le_succ q W
  have hW5 : 5 ≤ W := by omega
  have hc := carry_bounded q W ha.2.2.1 W (Nat.le_refl W)
  have hz : carry q W = 0 := by
    by_cases hz : carry q W = 0
    · exact hz
    · have hg : carry q W = 1 := by omega
      have houter := actual_outer_cell q W ha hg
      rw [h0] at houter
      obtain ⟨hq0,hlow1⟩ := grow_outer_nine _ _ _ houter
      have hcell1 : GCell (nextColumns q W 1) 18 1 1 (q 1)
          (carry q 2) (carry q (W-1)) (carry q (W-2)) := by
        simpa only [show W-1+1 = W by omega,
          show W-1-1 = W-2 by omega,hq0,hlow1,hg] using
          actual_g_cell q W 1 ha (by omega) (by omega) hg
      rcases hcases with ⟨hthree,_hthird⟩ | ⟨height,hthird⟩
      · rw [hthree] at hcell1
        exact False.elim (no_growing_second_three _ _ _ _ hcell1)
      · rw [height] at hcell1
        obtain ⟨hq1,hlow2,hback1,_hback2⟩ := growing_second_eight _ _ _ _ hcell1
        have hcell2 : GCell (nextColumns q W 2) 9 1 0 (q 2)
            (carry q 3) (carry q (W-2)) (carry q (W-3)) := by
          simpa only [show W-2+1 = W-1 by omega,
            show W-1-2 = W-3 by omega,hq1,hlow2,hback1] using
            actual_g_cell q W 2 ha (by omega) (by omega) hg
        exact False.elim
          (no_growing_third_two_six (nextColumns q W 2) _ _ _ _ hthird hcell2)
  have hc0 : carry q 0 = 0 := rfl
  have hcell0 : NGCell 9 0 0 (q 0) (carry q 1) (carry q (W-1)) := by
    simpa only [Nat.sub_zero,Nat.zero_add,hc0,hz,h0] using
      actual_ng_cell q W 0 ha ha.1 hz
  obtain ⟨hq0,_hlow1,hback⟩ := ng_9_0_0 _ _ _ hcell0
  have hnext : nextWidth q W = W := by simp only [nextWidth,hz,if_pos]
  rw [hnext] at hN
  exact ⟨hN,hz,hq0,hback⟩

theorem numeric_nine_patterns_predecessor
    (n : Nat) (c b : Nat → Nat) (Y X : Nat)
    (hc : Canonical n c Y) (hb : Canonical (step n) b X)
    (hX : 6 ≤ X) (houter : columnSum b X 0 = 9)
    (hcases : NinePatterns (columnSum b X)) :
    6 ≤ Y ∧ X = Y ∧ columnSum c Y 0 = 4 ∧
      carry (columnSum c Y) Y = 0 ∧ carry (columnSum c Y) (Y-1) = 1 := by
  let q := columnSum c Y
  have had : Admissible Y q := NormalizationBridge.canonical_admissible n c Y hc
  obtain ⟨hwidth,hcols⟩ := next_agrees n c b Y X hc hb
  have hwidthq : nextWidth q Y = X := hwidth
  have hN : 6 ≤ nextWidth q Y := by
    rw [hwidthq]
    exact hX
  have hcol0 : nextColumns q Y 0 = columnSum b X 0 := hcols 0 (by omega)
  have hcol1 : nextColumns q Y 1 = columnSum b X 1 := hcols 1 (by omega)
  have hcol2 : nextColumns q Y 2 = columnSum b X 2 := hcols 2 (by omega)
  have hout : nextColumns q Y 0 = 9 := hcol0.trans houter
  have hpattern : NinePatterns (nextColumns q Y) := by
    simpa only [NinePatterns,hcol1,hcol2] using hcases
  obtain ⟨hY,hz,hc0,hback⟩ := source_of_nine_patterns q Y had hN hout hpattern
  have hXY : X = Y := by simpa only [nextWidth,hz,if_pos] using hwidthq.symm
  exact ⟨hY,hXY,hc0,hz,hback⟩

def RefinedSourceCases (f a : Nat → Nat) (U V : Nat) : Prop :=
  (columnSum a V 3 = 3 ∧
    FourteenAncestorGrowthRefinement.GrowthSource (columnSum f U) U 0 ∧
    9 ≤ columnSum a V 4 + 2*0) ∨
  (columnSum a V 3 = 12 ∧
    FourteenAncestorGrowthRefinement.GrowthSource (columnSum f U) U 1 ∧
    9 ≤ columnSum a V 4 + 2*1)

private theorem source_heads (q : Nat → Nat) (W r : Nat)
    (h : FourteenAncestorGrowthRefinement.GrowthSource q W r) :
    (q 1 = 7 ∨ q 1 = 16) ∧ (q 2 = 4 ∨ q 2 = 13) := by
  obtain ⟨_hW,_h0,_hc1,hsecond,hthird,_hfourth⟩ := h
  constructor
  · rcases hsecond with hseven | hsixteen
    · exact Or.inl hseven.1
    · exact Or.inr hsixteen.1
  · rcases hthird with hfour | hthirteen
    · exact Or.inl hfour.1
    · exact Or.inr hthirteen.1

theorem actual196_incoming_clock00111
    (t : Nat) (c b f a e d : Nat → Nat) (Y X U V W L : Nat)
    (hc : Canonical (orbit 196 (t-5)) c Y)
    (hb : Canonical (orbit 196 (t-4)) b X)
    (hf : Canonical (orbit 196 (t-3)) f U)
    (ha : Canonical (orbit 196 (t-2)) a V)
    (he : Canonical (orbit 196 (t-1)) e W)
    (hd : Canonical (orbit 196 t) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 1) (h1 : columnSum d L 1 = 7)
    (h2 : columnSum d L 2 = 15) (h3 : columnSum d L 3 = 14) :
    Prefix1715SamePredecessor.Incoming (columnSum e W) W L 14 ∧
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
        carry (columnSum e W) W] = [0,0,1,1,1] := by
  obtain ⟨hFirst,he3,hA,hLV,ha2,hAc3,hAb2,hU,hGF,hVU,hF0,hLU⟩ :=
    FourteenAncestorThirdGrowth.actual196_fourteen_third_growth
      t f a e d U V W L hf ha he hd hL h0 h1 h2 h3
  obtain ⟨z,N,hz,_hLower,hUpper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (t-3)
  have hNU : N = U :=
    (DecimalPrefixObstruction.canonical_columns_agree
      (orbit 196 (t-3)) z f N U hz hf).1
  have ht5 : 5 ≤ t := by omega
  have hstepFA : step (orbit 196 (t-3)) = orbit 196 (t-2) := by
    change orbit 196 (t-3+1) = orbit 196 (t-2)
    rw [show t-3+1 = t-2 by omega]
  have haStep : Canonical (step (orbit 196 (t-3))) a V := by
    rw [hstepFA]
    exact ha
  have hRefined : RefinedSourceCases f a U V := by
    have hAcopy := hA
    obtain ⟨hV7,_hWV,_hcarry,ha0,ha1,_hAc1,_hAc2,_hAb1,
      _hThirdCases,hFourthCases⟩ := hAcopy
    rcases hFourthCases with ⟨ha3,_hc4,_hb3⟩ | ⟨ha3,_hc4,_hb3⟩
    · have hp : PrefixFour (columnSum a V) V 9 16 11 (3+9*0) :=
        ⟨by omega,ha0,ha1,ha2,ha3⟩
      obtain ⟨_hVU,hsource,hbound⟩ :=
        FourteenAncestorGrowthRefinement.canonical_growth_refinement
          (orbit 196 (t-3)) 0 f a U V (by decide) hf haStep hGF hp
      exact Or.inl ⟨ha3,hsource,hbound⟩
    · have hp : PrefixFour (columnSum a V) V 9 16 11 (3+9*1) :=
        ⟨by omega,ha0,ha1,ha2,ha3⟩
      obtain ⟨_hVU,hsource,hbound⟩ :=
        FourteenAncestorGrowthRefinement.canonical_growth_refinement
          (orbit 196 (t-3)) 1 f a U V (by decide) hf haStep hGF hp
      exact Or.inr ⟨ha3,hsource,hbound⟩
  have hFheads : (columnSum f U 1 = 7 ∨ columnSum f U 1 = 16) ∧
      (columnSum f U 2 = 4 ∨ columnSum f U 2 = 13) := by
    rcases hRefined with ⟨_ha3,hsource,_hbound⟩ | ⟨_ha3,hsource,_hbound⟩
    · exact source_heads (columnSum f U) U 0 hsource
    · exact source_heads (columnSum f U) U 1 hsource
  have hstepBF : step (orbit 196 (t-4)) = orbit 196 (t-3) := by
    change orbit 196 (t-4+1) = orbit 196 (t-3)
    rw [show t-4+1 = t-3 by omega]
  have hfStep : Canonical (step (orbit 196 (t-4))) f U := by
    rw [hstepBF]
    exact hf
  obtain ⟨hX,hUX,hB0,hGB,hBback,hBpatterns⟩ :=
    numeric_outer_eighteen_prefix (orbit 196 (t-4)) b f X U
      hb hfStep hU hF0 hFheads.1 hFheads.2
  have hstepCB : step (orbit 196 (t-5)) = orbit 196 (t-4) := by
    change orbit 196 (t-5+1) = orbit 196 (t-4)
    rw [show t-5+1 = t-4 by omega]
  have hbStep : Canonical (step (orbit 196 (t-5))) b X := by
    rw [hstepCB]
    exact hb
  obtain ⟨hY,hXY,hC0,hGC,hCback⟩ :=
    numeric_nine_patterns_predecessor (orbit 196 (t-5)) c b Y X
      hc hbStep hX hB0 hBpatterns
  have hGA : carry (columnSum a V) V = 1 := hA.2.2.1
  have hGE : carry (columnSum e W) W = 1 := hFirst.2.2.1
  have hclock :
      [carry (columnSum c Y) Y,carry (columnSum b X) X,
        carry (columnSum f U) U,carry (columnSum a V) V,
        carry (columnSum e W) W] = [0,0,1,1,1] := by
    rw [hGC,hGB,hGF,hGA,hGE]
  exact ⟨hFirst,he3,hA,hLV,ha2,hAc3,hAb2,hU,hGF,hVU,hF0,hLU,
    hRefined,hX,hY,hUX,hXY,hB0,hC0,hGB,hBback,hGC,hCback,
    hBpatterns,by omega,hclock⟩

#print axioms numeric_outer_eighteen_prefix
#print axioms numeric_nine_patterns_predecessor
#print axioms actual196_incoming_clock00111
end P196.Direct196Nongrowth.FourteenAncestorIncomingClock00111
