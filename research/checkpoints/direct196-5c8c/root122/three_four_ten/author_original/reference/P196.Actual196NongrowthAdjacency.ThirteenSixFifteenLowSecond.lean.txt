import P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal

/-! SOURCE_ONLY_UNCOMPILED. Successive SAME-actual inverse constraints bound
third entries for [3,8], [6,17], and [13,15]. They exclude the high-second
choice in the growing incoming prefix [13,6+9r,8+9s] of [4,10,14].
No all-time nonpalindromicity or complete low-arm exclusion is claimed. -/

namespace P196.Actual196NongrowthAdjacency.ThirteenSixFifteenLowSecond
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def NgCell (x lo hi y a b : Nat) : Prop :=
  x ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1 ∧
  a = (x + lo) / 10 ∧ hi = (x + b) / 10 ∧
  y + 10 * (a + hi) = 2 * x + lo + b

private theorem ng_cell
    (p : Nat → Nat) (L i lo hi y : Nat)
    (ha : Admissible L p) (hfit : i < L) (hng : carry p L = 0)
    (hl : carry p i = lo) (hh : carry p (L-i) = hi)
    (hy : nextColumns p L i = y) :
    NgCell (p i) lo hi y (carry p (i+1)) (carry p (L-(i+1))) := by
  have hind : L-1-i = L-(i+1) := by omega
  have ht := folded_carry_transition p L i hfit ha.2.2.2.1
  have he := next_column_no_overflow p L i hfit ha.2.2.2.1 hng
  refine ⟨ha.2.2.1 i hfit,
    carry_bounded p L ha.2.2.1 (i+1) (by omega),
    carry_bounded p L ha.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1)), ?_, ?_, ?_⟩
  · simpa only [hl] using ht.1
  · simpa only [hind, hh] using ht.2
  · simpa only [hind, hl, hh, hy] using he

private def GrowingHead (x a b y : Nat) : Prop :=
  x ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1 ∧
  y + 10*a = x+1 ∧ 1 = (x+b)/10

private theorem growing_head
    (p : Nat → Nat) (L y : Nat) (ha : Admissible L p)
    (hg : carry p L = 1) (hy : nextColumns p L 0 = y) :
    GrowingHead (p 0) (carry p 1) (carry p (L-1)) y := by
  have ht := (folded_carry_transition p L 0 ha.1 ha.2.2.2.1).2
  have he := next_column_overflow_outer p L ha.1 hg
  refine ⟨ha.2.2.1 0 ha.1,
    carry_bounded p L ha.2.2.1 1 ha.1,
    carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1), ?_, ?_⟩
  · simpa only [hy] using he
  · simpa only [Nat.sub_zero, hg] using ht

private theorem growing_emission
    (p : Nat → Nat) (L i : Nat) (ha : Admissible L p)
    (hi : 0 < i) (hfit : i < L) (hg : carry p L = 1) :
    nextColumns p L i =
      (p i + carry p i)%10 + (p (i-1) + carry p (L-i))%10 := by
  have hprev : i-1 < L := by omega
  have hdelay := folded_delay_update p L (i-1) hprev ha.2.2.2.1
  have hi1 : i-1+1 = i := by omega
  have hi2 : L-1-(i-1) = L-i := by omega
  rw [hi1, hi2] at hdelay
  have he := folded_emission_overflow p L i hfit hg
  rw [hdelay] at he
  exact he

private theorem same_canonical_columns
    (n : Nat) (d e : Nat → Nat) (L : Nat)
    (hd : Canonical n d L) (he : Canonical n e L) :
    ∀ i : Nat, i < L → columnSum d L i = columnSum e L i := by
  have heq := value_injective d e L hd.2.1 he.2.1
    (hd.2.2.2.trans he.2.2.2.symm)
  intro i hi
  have hm : L - 1 - i < L := by omega
  simp only [columnSum, reflected, heq i hi, heq (L - 1 - i) hm]

private theorem actual_predecessor
    (k W : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hc : Canonical (orbit 196 k) d W) (hW : 5 ≤ W) :
    ∃ a : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) a L ∧
      Admissible L (columnSum a L) ∧ 4 ≤ L ∧
      nextWidth (columnSum a L) L = W ∧
      ∀ i : Nat, i < W →
        nextColumns (columnSum a L) L i = columnSum d W i := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨a, L, hprev⟩ := canonical_exists (orbit 196 k)
      (DecimalDigits.orbit_positive 196 (by decide) k)
    have ha : Admissible L (columnSum a L) :=
      NormalizationBridge.canonical_admissible (orbit 196 k) a L hprev
    obtain ⟨f, hf, hcols⟩ :=
      representation_next (orbit 196 k) a (columnSum a L) L hprev (fun _ _ => rfl)
    have hcur : Canonical (step (orbit 196 k)) d W := hc
    have hwidth : W = nextWidth (columnSum a L) L :=
      (DecimalQuantitativeMass.decimalLength_of_canonical
        (step (orbit 196 k)) d W hcur).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical
        (step (orbit 196 k)) f (nextWidth (columnSum a L) L) hf)
    have hmax : nextWidth (columnSum a L) L ≤ L+1 := by
      unfold nextWidth
      split <;> omega
    have hL : 4 ≤ L := by omega
    subst W
    refine ⟨a, L, hprev, ha, hL, rfl, ?_⟩
    intro i hi
    have heq := same_canonical_columns (step (orbit 196 k)) d f
      (nextWidth (columnSum a L) L) hcur hf i hi
    exact (hcols i hi).symm.trans heq.symm

private theorem ng_zero_zero
    (x y a b : Nat) (hn : NgCell x 0 0 y a b) :
    x = y/2 ∧ a = 0 ∧ b = y%2 := by
  rcases hn with ⟨_hx,_ha,_hb,_hl,_hu,_he⟩
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem canonical_clock_width_upper
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) :
    2*W ≤ k+7 := by
  obtain ⟨e,L,he,_hl,hu⟩ := DecimalWidthGrowth.numeric196_width_bounds k
  have hwidth : W = L :=
    (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) d W hcanon).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) e L he)
  omega

private theorem actual_positive_clock
    (k W : Nat) (d : Nat → Nat)
    (hc : Canonical (orbit 196 k) d W) (_hW : 5 ≤ W) : 0 < k := by
  have _hclock := canonical_clock_width_upper k W d hc
  omega

private theorem high_transition
    (p : Nat → Nat) (L i : Nat) (ha : Admissible L p) (hfit : i < L) :
    carry p (L-i) = (p i + carry p (L-(i+1)))/10 := by
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using (folded_carry_transition p L i hfit ha.2.2.2.1).2




private theorem ng_zero_one_eight
    (x a b : Nat) (h : NgCell x 0 1 8 a b) :
    x = 14 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hu,_he⟩
  exact ⟨by omega,by omega,by omega⟩

private theorem ng_zero_one_fifteen
    (x a b : Nat) (h : NgCell x 0 1 15 a b) :
    x = 17 ∧ a = 1 ∧ b = 1 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hu,_he⟩
  exact ⟨by omega,by omega,by omega⟩

private theorem growing_three_eight_second
    (x a b : Nat) (_hx : x ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1)
    (_hq : a = (x+b)/10)
    (_he : 8 = (x+1)%10+(12+a)%10) :
    x = 5+9*a ∧ (x+1)/10 = a := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases ha01 with rfl | rfl <;>
    rcases hb01 with rfl | rfl <;> constructor <;> omega

private theorem growing_three_eight_third_bound
    (x a b y : Nat) (ha : a ≤ 1) (hb : b ≤ 1)
    (_he : y = (x+a)%10+(5+9*a+b)%10) :
    y ≤ 15 := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases ha01 with rfl | rfl <;>
    rcases hb01 with rfl | rfl <;> omega

private theorem growing_six_second_seventeen_impossible
    (x a : Nat) (ha : a ≤ 1)
    (_he : 17 = (x+1)%10+(15+a)%10) : False := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  rcases ha01 with rfl | rfl <;> omega

private theorem ng_zero_one_third_bound
    (x y a b : Nat) (_hx : x ≤ 15) (h : NgCell x 0 1 y a b) :
    y ≤ 11 := by
  rcases h with ⟨_hx18,_ha,_hb,_hl,_hu,_he⟩
  omega

private theorem ng_one_one_third_bound
    (x y a b : Nat) (_hx : x ≤ 11) (h : NgCell x 1 1 y a b) :
    y ≤ 4 := by
  rcases h with ⟨_hx18,_ha,_hb,_hl,_hu,_he⟩
  omega

theorem actual196_three_eight_third_le_fifteen
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 3) (h1 : columnSum d W 1 = 8) :
    columnSum d W 2 ≤ 15 := by
  have hkpos := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hp,hpa,hL,hpnext,hpjoin⟩ :=
    actual_predecessor k W d hkpos hcanon hW
  have ep0 := (hpjoin 0 (by omega)).trans h0
  have ep1 := (hpjoin 1 (by omega)).trans h1
  have ep2 := hpjoin 2 (by omega)
  by_cases hpng : carry (columnSum p L) L = 0
  · exfalso
    have hn0 := ng_cell (columnSum p L) L 0 0 0 3 hpa (by omega)
      hpng rfl (by simpa only [Nat.sub_zero] using hpng) ep0
    obtain ⟨hp0raw,hl1,hh1raw⟩ := ng_zero_zero
      (columnSum p L 0) 3
      (carry (columnSum p L) 1) (carry (columnSum p L) (L-1)) hn0
    have hp0 : columnSum p L 0 = 1 := by omega
    have hh1 : carry (columnSum p L) (L-1) = 1 := by omega
    have hn1 := ng_cell (columnSum p L) L 1 0 1 8 hpa (by omega)
      hpng hl1 hh1 ep1
    obtain ⟨hp1,_hl2,_hh2⟩ := ng_zero_one_eight
      (columnSum p L 1)
      (carry (columnSum p L) 2) (carry (columnSum p L) (L-2)) hn1
    have htail := Actual196OuterOneGlobal.actual196_outer_one_tail
      (k-1) p L hp hp0
    have hsecond := htail.1
    omega
  · have hb := carry_bounded (columnSum p L) L hpa.2.2.1 L (Nat.le_refl L)
    have hpg : carry (columnSum p L) L = 1 := by omega
    obtain ⟨_hx,_hl,_hh,_he,_ht⟩ := growing_head (columnSum p L) L 3 hpa hpg ep0
    have hp0 : columnSum p L 0 = 12 := by omega
    have hl1 : carry (columnSum p L) 1 = 1 := by omega
    let a := carry (columnSum p L) (L-1)
    let b := carry (columnSum p L) (L-2)
    have hab : a ≤ 1 := carry_bounded (columnSum p L) L hpa.2.2.1
      (L-1) (Nat.sub_le L 1)
    have hbb : b ≤ 1 := carry_bounded (columnSum p L) L hpa.2.2.1
      (L-2) (Nat.sub_le L 2)
    have ht1 : a = (columnSum p L 1+b)/10 := by
      simpa only [a,b,Nat.reduceAdd] using
        (high_transition (columnSum p L) L 1 hpa (by omega))
    have he1 : 8 = (columnSum p L 1+1)%10+(12+a)%10 := by
      simpa only [ep1,hp0,hl1,a,Nat.reduceSub] using
        (growing_emission (columnSum p L) L 1 hpa (by decide) (by omega) hpg)
    obtain ⟨hp1,hl2raw⟩ := growing_three_eight_second
      (columnSum p L 1) a b (hpa.2.2.1 1 (by omega)) hab hbb ht1 he1
    have hl2 : carry (columnSum p L) 2 = a := by
      change (columnSum p L 1+carry (columnSum p L) 1)/10 = a
      rw [hl1]
      exact hl2raw
    have he2 : columnSum d W 2 = (columnSum p L 2+a)%10+(5+9*a+b)%10 := by
      simpa only [ep2,hp1,hl2,b,Nat.reduceSub] using
        (growing_emission (columnSum p L) L 2 hpa (by decide) (by omega) hpg)
    exact growing_three_eight_third_bound
      (columnSum p L 2) a b (columnSum d W 2) hab hbb he2

theorem actual196_six_seventeen_third_le_eleven
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 6) (h1 : columnSum d W 1 = 17) :
    columnSum d W 2 ≤ 11 := by
  have hkpos := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hp,hpa,hL,hpnext,hpjoin⟩ :=
    actual_predecessor k W d hkpos hcanon hW
  have ep0 := (hpjoin 0 (by omega)).trans h0
  have ep1 := (hpjoin 1 (by omega)).trans h1
  have ep2 := hpjoin 2 (by omega)
  by_cases hpng : carry (columnSum p L) L = 0
  · have hLW : L = W := by simpa only [nextWidth,if_pos hpng] using hpnext
    have hL5 : 5 ≤ L := by omega
    have hn0 := ng_cell (columnSum p L) L 0 0 0 6 hpa (by omega)
      hpng rfl (by simpa only [Nat.sub_zero] using hpng) ep0
    obtain ⟨hp0raw,hl1,hh1raw⟩ := ng_zero_zero
      (columnSum p L 0) 6
      (carry (columnSum p L) 1) (carry (columnSum p L) (L-1)) hn0
    have hp0 : columnSum p L 0 = 3 := by omega
    have hh1 : carry (columnSum p L) (L-1) = 0 := by omega
    have hn1 := ng_cell (columnSum p L) L 1 0 0 17 hpa (by omega)
      hpng hl1 hh1 ep1
    obtain ⟨hp1raw,hl2,hh2raw⟩ := ng_zero_zero
      (columnSum p L 1) 17
      (carry (columnSum p L) 2) (carry (columnSum p L) (L-2)) hn1
    have hp1 : columnSum p L 1 = 8 := by omega
    have hh2 : carry (columnSum p L) (L-2) = 1 := by omega
    have hbound := actual196_three_eight_third_le_fifteen (k-1) L p hp hL5 hp0 hp1
    have hn2 := ng_cell (columnSum p L) L 2 0 1 (columnSum d W 2)
      hpa (by omega) hpng hl2 hh2 ep2
    exact ng_zero_one_third_bound (columnSum p L 2) (columnSum d W 2)
      (carry (columnSum p L) 3) (carry (columnSum p L) (L-3)) hbound hn2
  · exfalso
    have hb := carry_bounded (columnSum p L) L hpa.2.2.1 L (Nat.le_refl L)
    have hpg : carry (columnSum p L) L = 1 := by omega
    obtain ⟨_hx,_hl,_hh,_he,_ht⟩ := growing_head (columnSum p L) L 6 hpa hpg ep0
    have hp0 : columnSum p L 0 = 15 := by omega
    have hl1 : carry (columnSum p L) 1 = 1 := by omega
    let a := carry (columnSum p L) (L-1)
    have hab : a ≤ 1 := carry_bounded (columnSum p L) L hpa.2.2.1
      (L-1) (Nat.sub_le L 1)
    have he1 : 17 = (columnSum p L 1+1)%10+(15+a)%10 := by
      simpa only [ep1,hp0,hl1,a,Nat.reduceSub] using
        (growing_emission (columnSum p L) L 1 hpa (by decide) (by omega) hpg)
    exact growing_six_second_seventeen_impossible (columnSum p L 1) a hab he1

theorem actual196_thirteen_fifteen_third_le_four
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 13) (h1 : columnSum d W 1 = 15) :
    columnSum d W 2 ≤ 4 := by
  have hkpos := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hp,hpa,hL,hpnext,hpjoin⟩ :=
    actual_predecessor k W d hkpos hcanon hW
  have ep0 := (hpjoin 0 (by omega)).trans h0
  have ep1 := (hpjoin 1 (by omega)).trans h1
  have ep2 := hpjoin 2 (by omega)
  by_cases hpng : carry (columnSum p L) L = 0
  · have hLW : L = W := by simpa only [nextWidth,if_pos hpng] using hpnext
    have hL5 : 5 ≤ L := by omega
    have hn0 := ng_cell (columnSum p L) L 0 0 0 13 hpa (by omega)
      hpng rfl (by simpa only [Nat.sub_zero] using hpng) ep0
    obtain ⟨hp0raw,hl1,hh1raw⟩ := ng_zero_zero
      (columnSum p L 0) 13
      (carry (columnSum p L) 1) (carry (columnSum p L) (L-1)) hn0
    have hp0 : columnSum p L 0 = 6 := by omega
    have hh1 : carry (columnSum p L) (L-1) = 1 := by omega
    have hn1 := ng_cell (columnSum p L) L 1 0 1 15 hpa (by omega)
      hpng hl1 hh1 ep1
    obtain ⟨hp1,hl2,hh2⟩ := ng_zero_one_fifteen
      (columnSum p L 1)
      (carry (columnSum p L) 2) (carry (columnSum p L) (L-2)) hn1
    have hbound := actual196_six_seventeen_third_le_eleven (k-1) L p hp hL5 hp0 hp1
    have hn2 := ng_cell (columnSum p L) L 2 1 1 (columnSum d W 2)
      hpa (by omega) hpng hl2 hh2 ep2
    exact ng_one_one_third_bound (columnSum p L 2) (columnSum d W 2)
      (carry (columnSum p L) 3) (carry (columnSum p L) (L-3)) hbound hn2
  · exfalso
    have hb := carry_bounded (columnSum p L) L hpa.2.2.1 L (Nat.le_refl L)
    have hpg : carry (columnSum p L) L = 1 := by omega
    obtain ⟨_hx,_hl,_hh,_he,_ht⟩ := growing_head (columnSum p L) L 13 hpa hpg ep0
    have hl1 : carry (columnSum p L) 1 = columnSum p L 0 / 10 := rfl
    omega

theorem actual196_thirteen_six_fifteen_low_second
    (k W : Nat) (d : Nat → Nat) (r s : Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (hr : r ≤ 1) (_hs : s ≤ 1)
    (h0 : columnSum d W 0 = 13)
    (h1 : columnSum d W 1 = 6+9*r)
    (h2 : columnSum d W 2 = 8+9*s) :
    r = 0 := by
  by_cases hr0 : r = 0
  · exact hr0
  have hr1 : r = 1 := by omega
  have hsecond : columnSum d W 1 = 15 := by omega
  have hbound := actual196_thirteen_fifteen_third_le_four k W d hcanon hW h0 hsecond
  omega

#print axioms P196.Actual196NongrowthAdjacency.ThirteenSixFifteenLowSecond.actual196_three_eight_third_le_fifteen
#print axioms P196.Actual196NongrowthAdjacency.ThirteenSixFifteenLowSecond.actual196_six_seventeen_third_le_eleven
#print axioms P196.Actual196NongrowthAdjacency.ThirteenSixFifteenLowSecond.actual196_thirteen_fifteen_third_le_four
#print axioms P196.Actual196NongrowthAdjacency.ThirteenSixFifteenLowSecond.actual196_thirteen_six_fifteen_low_second

end P196.Actual196NongrowthAdjacency.ThirteenSixFifteenLowSecond
