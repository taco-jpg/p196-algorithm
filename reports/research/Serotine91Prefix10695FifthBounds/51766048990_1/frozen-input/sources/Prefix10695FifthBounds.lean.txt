import P196.Direct196Nongrowth.Prefix10695Ancestry

/-!
A bounded fifth-column consequence of the SAME two incoming growth edges.
The Prefix10695Ancestry parent is separately frozen and unchanged.
No inverse census, orbit query, sixth-column classification, or future premise.
This source remains UNCOMPILED until its own original verification.
-/
namespace P196.Direct196Nongrowth.Prefix10695FifthBounds
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
open P196.Direct196Nongrowth.Prefix10695Ancestry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def GCell (out prev l back x u b v : Nat) : Prop :=
  x ≤ 18 ∧ u ≤ 1 ∧ b ≤ 1 ∧ v ≤ 1 ∧
  u = (x+l)/10 ∧ b = (x+v)/10 ∧
  out + 10*(u+back) = x+prev+l+b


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


private theorem fifth_from_three
    (out x u b v : Nat) (h : GCell out 3 0 0 x u b v) :
    2 ≤ out ∧ out ≤ 13 := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  have huCases : u = 0 ∨ u = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases huCases with hu0 | hu1 <;>
    rcases hbCases with hb0 | hb1 <;> omega

private theorem fifth_from_twelve
    (out x u b v : Nat) (h : GCell out 12 1 1 x u b v) :
    2 ≤ out ∧ out ≤ 13 := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  have huCases : u = 0 ∨ u = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases huCases with hu0 | hu1 <;>
    rcases hbCases with hb0 | hb1 <;> omega

private theorem fifth_from_five
    (out x u b v : Nat) (hxlo : 2 ≤ x) (hxhi : x ≤ 13)
    (h : GCell out 5 0 0 x u b v) :
    6 ≤ out ∧ out ≤ 15 := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  have huCases : u = 0 ∨ u = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases huCases with hu0 | hu1 <;>
    rcases hbCases with hb0 | hb1 <;> omega

theorem numeric_growth_fifth_range
    (n : Nat) (a e : Nat → Nat) (V W : Nat)
    (ha : Canonical n a V) (he : Canonical (step n) e W)
    (hg : GrowthIncoming (columnSum a V) V W) :
    2 ≤ columnSum e W 4 ∧ columnSum e W 4 ≤ 13 := by
  obtain ⟨hV7,hWV,hcV,_hq0,_hq1,_hc1,_hc2,_hb1,_cases2,cases3⟩ := hg
  have had : Admissible V (columnSum a V) :=
    NormalizationBridge.canonical_admissible n a V ha
  obtain ⟨_hw,hcols⟩ := next_agrees n a e V W ha he
  have hback : V-4+1 = V-3 := by omega
  have hmirror : V-1-4 = V-5 := by omega
  have hnext : nextColumns (columnSum a V) V 4 = columnSum e W 4 :=
    hcols 4 (by omega)
  have cell : GCell (columnSum e W 4) (columnSum a V 3)
      (carry (columnSum a V) 4) (carry (columnSum a V) (V-3))
      (columnSum a V 4) (carry (columnSum a V) 5)
      (carry (columnSum a V) (V-4)) (carry (columnSum a V) (V-5)) := by
    simpa only [hback,hmirror,hnext]
      using actual_g_cell (columnSum a V) V 4 had (by decide) (by omega) hcV
  rcases cases3 with ⟨hq3,hc4,hb3⟩ | ⟨hq3,hc4,hb3⟩
  · exact fifth_from_three (columnSum e W 4) (columnSum a V 4)
      (carry (columnSum a V) 5) (carry (columnSum a V) (V-4))
      (carry (columnSum a V) (V-5))
      (by simpa only [hq3,hc4,hb3] using cell)
  · exact fifth_from_twelve (columnSum e W 4) (columnSum a V 4)
      (carry (columnSum a V) 5) (carry (columnSum a V) (V-4))
      (carry (columnSum a V) (V-5))
      (by simpa only [hq3,hc4,hb3] using cell)

theorem actual196_fourteen_fifth_history
    (t : Nat) (a e d : Nat → Nat) (V W L : Nat)
    (ha : Canonical (orbit 196 (t-2)) a V)
    (he : Canonical (orbit 196 (t-1)) e W)
    (hd : Canonical (orbit 196 t) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 1) (h1 : columnSum d L 1 = 7)
    (h2 : columnSum d L 2 = 15) (h3 : columnSum d L 3 = 14) :
    Prefix1715SamePredecessor.Incoming (columnSum e W) W L 14 ∧
      columnSum e W 3 = 5 ∧
      GrowthIncoming (columnSum a V) V W ∧ L = V+2 ∧
      (2 ≤ columnSum e W 4 ∧ columnSum e W 4 ≤ 13) ∧
      (6 ≤ columnSum d L 4 ∧ columnSum d L 4 ≤ 15) := by
  obtain ⟨hinc,he3,hgrowth,hLV⟩ :=
    Prefix10695Ancestry.actual196_fourteen_history
      t a e d V W L ha he hd hL h0 h1 h2 h3
  have hkeep := hinc
  have hV7 : 7 ≤ V := hgrowth.1
  have hWV : W = V+1 := hgrowth.2.1
  obtain ⟨z,N,hz,_hl,hh⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have hLN : L = N :=
    (DecimalPrefixObstruction.canonical_columns_agree (orbit 196 t) d z L N hd hz).1
  have ht : 2 ≤ t := by omega
  have htimeA : t-2+1 = t-1 := by omega
  have hstepA : step (orbit 196 (t-2)) = orbit 196 (t-1) := by
    change orbit 196 (t-2+1) = orbit 196 (t-1)
    rw [htimeA]
  have heStep : Canonical (step (orbit 196 (t-2))) e W := by
    rw [hstepA]
    exact he
  have hmiddle := numeric_growth_fifth_range
    (orbit 196 (t-2)) a e V W ha heStep hgrowth
  have htimeE : t-1+1 = t := by omega
  have hstepE : step (orbit 196 (t-1)) = orbit 196 t := by
    change orbit 196 (t-1+1) = orbit 196 t
    rw [htimeE]
  have hdStep : Canonical (step (orbit 196 (t-1))) d L := by
    rw [hstepE]
    exact hd
  obtain ⟨_hW4,_hLW,hcW,_he0,_he1,_he2,_he3,
    _hc1,_hc2,_hc3,hc4,_hb1,_hb2,hb3⟩ := hinc
  have had : Admissible W (columnSum e W) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-1)) e W he
  obtain ⟨_hw,hcols⟩ := next_agrees (orbit 196 (t-1)) e d W L he hdStep
  have hback : W-4+1 = W-3 := by omega
  have hmirror : W-1-4 = W-5 := by omega
  have hnext : nextColumns (columnSum e W) W 4 = columnSum d L 4 :=
    hcols 4 (by omega)
  have cell : GCell (columnSum d L 4) 5 0 0 (columnSum e W 4)
      (carry (columnSum e W) 5) (carry (columnSum e W) (W-4))
      (carry (columnSum e W) (W-5)) := by
    simpa only [hback,hmirror,hnext,he3,hc4,hb3]
      using actual_g_cell (columnSum e W) W 4 had (by decide) (by omega) hcW
  have hcurrent := fifth_from_five (columnSum d L 4) (columnSum e W 4)
    (carry (columnSum e W) 5) (carry (columnSum e W) (W-4))
    (carry (columnSum e W) (W-5)) hmiddle.1 hmiddle.2 cell
  exact ⟨hkeep,he3,hgrowth,hLV,hmiddle,hcurrent⟩

#print axioms numeric_growth_fifth_range
#print axioms actual196_fourteen_fifth_history

end P196.Direct196Nongrowth.Prefix10695FifthBounds
