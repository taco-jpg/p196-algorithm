import P196.Foundations.LychrelDigitSums
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction
import P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal
import P196.Actual196NongrowthAdjacency.ThreeTenFourteenFiveNineNongrowingSelection

/-!
Source-only targeted reduction for an actual [2,14,14] row with fourth
coefficient at most one. The growing head-ten wrap is retained: its
predecessor head is nine, not nineteen. No actual occurrence is asserted.

The initial eleven utility declarations are literal accepted
SixteenNineSmall source reuse. The clock-width adapter is literal
source-reviewed clock-completion reuse and applies accepted Foundation
directly. Global outer-one bounds and the overflow outer-two public bound
are used without re-proving those accepted results.

No native, scalar-census, or original-evidence execution occurred.
-/

namespace P196.Actual196NongrowthAdjacency.TwoFourteenFourteenSmallFourthIncoming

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

private theorem high_transition
    (p : Nat → Nat) (L i : Nat) (ha : Admissible L p) (hfit : i < L) :
    carry p (L-i) = (p i + carry p (L-(i+1)))/10 := by
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using (folded_carry_transition p L i hfit ha.2.2.2.1).2

private theorem growing_head_small
    (x a b y : Nat) (hy0 : 1 ≤ y) (hy9 : y ≤ 9)
    (h : GrowingHead x a b y) :
    x = y+9 ∧ a = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _he, _ht⟩
  omega

private theorem growing_outer_at_most_ten
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p)
    (hg : carry p L = 1) : nextColumns p L 0 ≤ 10 := by
  have he := next_column_overflow_outer p L ha.1 hg
  have ht : carry p 1 = p 0 / 10 := by
    simp only [carry, Nat.add_zero]
  omega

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

private theorem growing_head_ten
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p)
    (hg : carry p L = 1) (h0 : nextColumns p L 0 = 10) :
    p 0 = 9 ∧ carry p 1 = 0 ∧ carry p (L-1) = 1 := by
  have he := next_column_overflow_outer p L ha.1 hg
  have _hl : carry p 1 = p 0 / 10 := by
    simp only [carry, Nat.add_zero]
  have hh := high_transition p L 0 ha ha.1
  have _hb := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have _hx := ha.2.2.1 0 ha.1
  simp only [Nat.sub_zero, Nat.reduceAdd, hg] at hh
  rw [h0] at he
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem actual_eleven_eighteen_impossible
    (k W : Nat) (d : Nat → Nat)
    (hc : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 11) (h1 : columnSum d W 1 = 18) :
    False := by
  obtain ⟨p,L,_hp,ha,_hL,_hwidth,hjoin⟩ := actual_predecessor
    k W d (actual_positive_clock k W d hc hW) hc hW
  have ho0 := (hjoin 0 (by omega)).trans h0
  have ho1 := (hjoin 1 (by omega)).trans h1
  by_cases hng : carry (columnSum p L) L = 0
  · have hh0 : carry (columnSum p L) (L-0) = 0 := by
      simpa only [Nat.sub_zero] using hng
    obtain ⟨_hp0,hl1,hh1⟩ := ng_zero_zero _ 11 _ _
      (ng_cell (columnSum p L) L 0 0 0 11 ha (by omega) hng rfl hh0 ho0)
    have hh1' : carry (columnSum p L) (L-1) = 1 := by
      simpa only [Nat.reduceAdd, Nat.reduceMod] using hh1
    have hcell := ng_cell (columnSum p L) L 1 0 1 18 ha
      (by omega) hng hl1 hh1' ho1
    rcases hcell with ⟨_hx,_ha1,_hb1,_hl,_hh,_he⟩
    omega
  · have _hb := carry_bounded (columnSum p L) L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry (columnSum p L) L = 1 := by omega
    have _hu := growing_outer_at_most_ten (columnSum p L) L ha hg
    omega

private theorem actual_two_eleven_twelve_impossible
    (k W : Nat) (d : Nat → Nat)
    (hc : Canonical (orbit 196 k) d W) (_hW : 6 ≤ W)
    (h0 : columnSum d W 0 = 2) (h1 : columnSum d W 1 = 11)
    (h2 : columnSum d W 2 = 12) : False := by
  obtain ⟨p,L,hp,ha,_hL,hwidth,hjoin⟩ := actual_predecessor
    k W d (actual_positive_clock k W d hc (by omega)) hc (by omega)
  have _hmax : W ≤ L+1 := by
    rw [← hwidth]
    unfold nextWidth
    split <;> omega
  have ho0 := (hjoin 0 (by omega)).trans h0
  have ho1 := (hjoin 1 (by omega)).trans h1
  have ho2 := (hjoin 2 (by omega)).trans h2
  by_cases hng : carry (columnSum p L) L = 0
  · have hh0 : carry (columnSum p L) (L-0) = 0 := by
      simpa only [Nat.sub_zero] using hng
    obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 2 _ _
      (ng_cell (columnSum p L) L 0 0 0 2 ha (by omega) hng rfl hh0 ho0)
    obtain ⟨hp1,hl2,hh2⟩ := ng_zero_zero _ 11 _ _
      (ng_cell (columnSum p L) L 1 0 0 11 ha (by omega) hng hl1
        (by simpa only [Nat.reduceAdd, Nat.reduceMod] using hh1) ho1)
    have hh2' : carry (columnSum p L) (L-2) = 1 := by
      simpa only [Nat.reduceAdd, Nat.reduceMod] using hh2
    have hcell := ng_cell (columnSum p L) L 2 0 1 12 ha
      (by omega) hng hl2 hh2' ho2
    rcases hcell with ⟨_hx,_ha1,hb1,_hl,_hh,_he⟩
    have _hp2 : columnSum p L 2 = 16 := by omega
    have hp0' : columnSum p L 0 = 1 := by
      simpa only [Nat.reduceDiv] using hp0
    have hp1' : columnSum p L 1 = 5 := by
      simpa only [Nat.reduceDiv] using hp1
    have hglobal := Actual196OuterOneGlobal.actual196_outer_one_tail
      (k-1) p L hp hp0'
    have _hbound := (hglobal.2.2.2 (by omega)).2
    omega
  · have _hb := carry_bounded (columnSum p L) L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry (columnSum p L) L = 1 := by omega
    obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 2 (by decide) (by decide)
      (growing_head (columnSum p L) L 2 ha hg ho0)
    have hb1 := carry_bounded (columnSum p L) L ha.2.2.1 (L-1) (Nat.sub_le L 1)
    have _hb2 := carry_bounded (columnSum p L) L ha.2.2.1 (L-2) (Nat.sub_le L 2)
    have _hx1 := ha.2.2.1 1 (by omega)
    have hh1 := high_transition (columnSum p L) L 1 ha (by omega)
    have he1 := growing_emission (columnSum p L) L 1 ha
      (by decide) (by omega) hg
    simp only [Nat.reduceSub, hp0, hl1, Nat.reduceAdd, ho1] at he1
    simp only [Nat.reduceAdd] at hh1
    have hp1 : columnSum p L 1 = 18 := by
      have hhigh1 : carry (columnSum p L) (L-1) = 1 := by
        by_cases hz : carry (columnSum p L) (L-1) = 0
        · rw [hz] at he1
          simp only [Nat.add_zero, Nat.reduceMod] at he1
          have hmod := Nat.mod_lt (columnSum p L 1 + 1) (by decide : 0 < 10)
          omega
        · omega
      rw [hhigh1] at he1 hh1
      simp only [Nat.reduceAdd, Nat.reduceMod] at he1
      omega
    exact actual_eleven_eighteen_impossible (k-1) L p hp
      (by omega) (by simpa only [Nat.reduceAdd] using hp0) hp1

private theorem actual_five_three_five_impossible
    (k W : Nat) (d : Nat → Nat)
    (hc : Canonical (orbit 196 k) d W) (_hW : 6 ≤ W)
    (h0 : columnSum d W 0 = 5) (h1 : columnSum d W 1 = 3)
    (h2 : columnSum d W 2 = 5) : False := by
  obtain ⟨p,L,hp,ha,_hL,hwidth,hjoin⟩ := actual_predecessor
    k W d (actual_positive_clock k W d hc (by omega)) hc (by omega)
  have ho0 := (hjoin 0 (by omega)).trans h0
  have ho1 := (hjoin 1 (by omega)).trans h1
  have ho2 := (hjoin 2 (by omega)).trans h2
  by_cases hng : carry (columnSum p L) L = 0
  · have _hLW : L = W := by
      simpa only [nextWidth, if_pos hng] using hwidth
    have hh0 : carry (columnSum p L) (L-0) = 0 := by
      simpa only [Nat.sub_zero] using hng
    obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 5 _ _
      (ng_cell (columnSum p L) L 0 0 0 5 ha (by omega) hng rfl hh0 ho0)
    have hh1' : carry (columnSum p L) (L-1) = 1 := by
      simpa only [Nat.reduceAdd, Nat.reduceMod] using hh1
    have hcell1 := ng_cell (columnSum p L) L 1 0 1 3 ha
      (by omega) hng hl1 hh1' ho1
    rcases hcell1 with ⟨_hx1,_ha1,hb1,_hlc1,_hhc1,he1⟩
    have hp1 : columnSum p L 1 = 11 := by omega
    have hl2 : carry (columnSum p L) 2 = 1 := by
      simpa only [Nat.reduceAdd, hp1, Nat.add_zero, Nat.reduceDiv] using _hlc1
    have hh2 : carry (columnSum p L) (L-2) = 1 := by
      have hbalance := he1
      simp only [Nat.reduceAdd, hp1, hl2] at hbalance
      omega
    have hcell2 := ng_cell (columnSum p L) L 2 1 1 5 ha
      (by omega) hng hl2 hh2 ho2
    rcases hcell2 with ⟨_hx2,_ha2,_hb2,_hlc2,_hhc2,_he2⟩
    have hp2 : columnSum p L 2 = 12 := by omega
    exact actual_two_eleven_twelve_impossible (k-1) L p hp
      (by omega) (by simpa only [Nat.reduceDiv] using hp0) hp1 hp2
  · have _hb := carry_bounded (columnSum p L) L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry (columnSum p L) L = 1 := by omega
    obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 5 (by decide) (by decide)
      (growing_head (columnSum p L) L 5 ha hg ho0)
    have hb1 := carry_bounded (columnSum p L) L ha.2.2.1 (L-1) (Nat.sub_le L 1)
    have he1 := growing_emission (columnSum p L) L 1 ha
      (by decide) (by omega) hg
    simp only [Nat.reduceSub, hp0, hl1, Nat.reduceAdd, ho1] at he1
    omega


private theorem actual_two_thirteen_seventeen_impossible
    (k W : Nat) (d : Nat → Nat)
    (hc : Canonical (orbit 196 k) d W) (_hW : 6 ≤ W)
    (h0 : columnSum d W 0 = 2) (h1 : columnSum d W 1 = 13)
    (h2 : columnSum d W 2 = 17) : False := by
  obtain ⟨p,L,hp,ha,_hL,_hwidth,hjoin⟩ := actual_predecessor
    k W d (actual_positive_clock k W d hc (by omega)) hc (by omega)
  have ho0 := (hjoin 0 (by omega)).trans h0
  have ho1 := (hjoin 1 (by omega)).trans h1
  have ho2 := (hjoin 2 (by omega)).trans h2
  by_cases hng : carry (columnSum p L) L = 0
  · have hh0 : carry (columnSum p L) (L-0) = 0 := by
      simpa only [Nat.sub_zero] using hng
    obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 2 _ _
      (ng_cell (columnSum p L) L 0 0 0 2 ha (by omega) hng rfl hh0 ho0)
    obtain ⟨hp1,hl2,hh2⟩ := ng_zero_zero _ 13 _ _
      (ng_cell (columnSum p L) L 1 0 0 13 ha (by omega) hng hl1
        (by simpa only [Nat.reduceAdd, Nat.reduceMod] using hh1) ho1)
    have hh2' : carry (columnSum p L) (L-2) = 1 := by
      simpa only [Nat.reduceAdd, Nat.reduceMod] using hh2
    have hcell := ng_cell (columnSum p L) L 2 0 1 17 ha
      (by omega) hng hl2 hh2' ho2
    rcases hcell with ⟨_hx,_ha1,_hb1,_hl,_hh,_he⟩
    have _hp2 : columnSum p L 2 = 18 := by omega
    have hp0' : columnSum p L 0 = 1 := by
      simpa only [Nat.reduceDiv] using hp0
    have hp1' : columnSum p L 1 = 6 := by
      simpa only [Nat.reduceDiv] using hp1
    have hglobal := Actual196OuterOneGlobal.actual196_outer_one_tail
      (k-1) p L hp hp0'
    have hbound := (hglobal.2.2.2 (by omega)).2
    omega
  · have _hb := carry_bounded (columnSum p L) L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry (columnSum p L) L = 1 := by omega
    have hbound := DecimalPrefixObstruction.overflow_outer_two_second_le_eleven
      (columnSum p L) L ha (by omega) hg ho0
    omega

private theorem actual_five_seven_fifteen_impossible
    (k W : Nat) (d : Nat → Nat)
    (hc : Canonical (orbit 196 k) d W) (_hW : 6 ≤ W)
    (h0 : columnSum d W 0 = 5) (h1 : columnSum d W 1 = 7)
    (h2 : columnSum d W 2 = 15) : False := by
  obtain ⟨p,L,hp,ha,_hL,hwidth,hjoin⟩ := actual_predecessor
    k W d (actual_positive_clock k W d hc (by omega)) hc (by omega)
  have ho0 := (hjoin 0 (by omega)).trans h0
  have ho1 := (hjoin 1 (by omega)).trans h1
  have ho2 := (hjoin 2 (by omega)).trans h2
  by_cases hng : carry (columnSum p L) L = 0
  · have _hLW : L = W := by
      simpa only [nextWidth, if_pos hng] using hwidth
    have hh0 : carry (columnSum p L) (L-0) = 0 := by
      simpa only [Nat.sub_zero] using hng
    obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 5 _ _
      (ng_cell (columnSum p L) L 0 0 0 5 ha (by omega) hng rfl hh0 ho0)
    have hh1' : carry (columnSum p L) (L-1) = 1 := by
      simpa only [Nat.reduceAdd, Nat.reduceMod] using hh1
    have hcell1 := ng_cell (columnSum p L) L 1 0 1 7 ha
      (by omega) hng hl1 hh1' ho1
    rcases hcell1 with ⟨hx1,_ha1,hb1,_hlc1,_hhc1,he1⟩
    have hp1 : columnSum p L 1 = 13 := by omega
    have hl2 : carry (columnSum p L) 2 = 1 := by
      simpa only [Nat.reduceAdd, hp1, Nat.add_zero, Nat.reduceDiv] using _hlc1
    have hh2 : carry (columnSum p L) (L-2) = 1 := by
      have hbalance := he1
      simp only [Nat.reduceAdd, hp1, hl2] at hbalance
      omega
    have hcell2 := ng_cell (columnSum p L) L 2 1 1 15 ha
      (by omega) hng hl2 hh2 ho2
    rcases hcell2 with ⟨_hx2,_ha2,_hb2,_hlc2,_hhc2,he2⟩
    have hp2 : columnSum p L 2 = 17 := by omega
    exact actual_two_thirteen_seventeen_impossible (k-1) L p hp
      (by omega) (by simpa only [Nat.reduceDiv] using hp0) hp1 hp2
  · have _hb := carry_bounded (columnSum p L) L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry (columnSum p L) L = 1 := by omega
    obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 5 (by decide) (by decide)
      (growing_head (columnSum p L) L 5 ha hg ho0)
    let b := carry (columnSum p L) (L-1)
    let c := carry (columnSum p L) (L-2)
    have hb1 : b ≤ 1 := carry_bounded (columnSum p L) L ha.2.2.1
      (L-1) (Nat.sub_le L 1)
    have _hc1 : c ≤ 1 := carry_bounded (columnSum p L) L ha.2.2.1
      (L-2) (Nat.sub_le L 2)
    have hx1 := ha.2.2.1 1 (by omega)
    have hh1 := high_transition (columnSum p L) L 1 ha (by omega)
    change b = (columnSum p L 1+c)/10 at hh1
    have he1 := growing_emission (columnSum p L) L 1 ha
      (by decide) (by omega) hg
    change nextColumns (columnSum p L) L 1 =
      (columnSum p L 1+carry (columnSum p L) 1)%10+
      (columnSum p L 0+b)%10 at he1
    rw [ho1,hp0,hl1] at he1
    have hp1 : columnSum p L 1 = 2+9*b := by
      have hbCases : b = 0 ∨ b = 1 := by omega
      rcases hbCases with hb0 | hb1eq
      · rw [hb0] at he1 hh1 ⊢
        simp only [Nat.mul_zero, Nat.add_zero, Nat.reduceAdd, Nat.reduceMod] at he1 ⊢
        omega
      · rw [hb1eq] at he1 hh1 ⊢
        simp only [Nat.mul_one, Nat.reduceAdd, Nat.reduceMod] at he1 ⊢
        omega
    have he2 := growing_emission (columnSum p L) L 2 ha
      (by decide) (by omega) hg
    change nextColumns (columnSum p L) L 2 =
      (columnSum p L 2+carry (columnSum p L) 2)%10+
      (columnSum p L 1+c)%10 at he2
    rw [ho2,hp1] at he2
    have _hdelay : (2+9*b+c)%10 ≤ 3 := by
      have hbCases : b = 0 ∨ b = 1 := by omega
      rcases hbCases with hb0 | hb1eq
      · rw [hb0]
        simp only [Nat.mul_zero, Nat.add_zero]
        omega
      · rw [hb1eq]
        simp only [Nat.mul_one, Nat.reduceAdd]
        omega
    have _hrem : (columnSum p L 2+carry (columnSum p L) 2)%10 < 10 :=
      Nat.mod_lt _ (by decide)
    omega


private theorem actual_ten_fifteen_ten_impossible
    (k W : Nat) (d : Nat → Nat)
    (hc : Canonical (orbit 196 k) d W) (_hW : 6 ≤ W)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 15)
    (h2 : columnSum d W 2 = 10) : False := by
  obtain ⟨p,L,hp,ha,_hL,hwidth,hjoin⟩ := actual_predecessor
    k W d (actual_positive_clock k W d hc (by omega)) hc (by omega)
  have ho0 := (hjoin 0 (by omega)).trans h0
  have ho1 := (hjoin 1 (by omega)).trans h1
  have ho2 := (hjoin 2 (by omega)).trans h2
  by_cases hng : carry (columnSum p L) L = 0
  · have _hLW : L = W := by
      simpa only [nextWidth, if_pos hng] using hwidth
    have hh0 : carry (columnSum p L) (L-0) = 0 := by
      simpa only [Nat.sub_zero] using hng
    obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 10 _ _
      (ng_cell (columnSum p L) L 0 0 0 10 ha (by omega) hng rfl hh0 ho0)
    obtain ⟨hp1,hl2,hh2⟩ := ng_zero_zero _ 15 _ _
      (ng_cell (columnSum p L) L 1 0 0 15 ha (by omega) hng hl1
        (by simpa only [Nat.reduceAdd, Nat.reduceMod] using hh1) ho1)
    have hh2' : carry (columnSum p L) (L-2) = 1 := by
      simpa only [Nat.reduceAdd, Nat.reduceMod] using hh2
    have hcell := ng_cell (columnSum p L) L 2 0 1 10 ha
      (by omega) hng hl2 hh2' ho2
    rcases hcell with ⟨_hx,_ha1,_hb1,_hl,_hh,_he⟩
    have hp2 : columnSum p L 2 = 15 := by omega
    exact actual_five_seven_fifteen_impossible (k-1) L p hp
      (by omega) (by simpa only [Nat.reduceDiv] using hp0)
      (by simpa only [Nat.reduceDiv] using hp1) hp2
  · have _hb := carry_bounded (columnSum p L) L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry (columnSum p L) L = 1 := by omega
    obtain ⟨hp0,hl1,hh1⟩ := growing_head_ten (columnSum p L) L ha hg ho0
    have he1 := growing_emission (columnSum p L) L 1 ha
      (by decide) (by omega) hg
    simp only [Nat.reduceSub, hp0, hl1, hh1, ho1, Nat.reduceAdd,
      Nat.reduceMod, Nat.add_zero] at he1
    have _hm : columnSum p L 1 % 10 < 10 := Nat.mod_lt _ (by decide)
    omega

private theorem nongrowing_into_ten_six_ten_impossible
    (k L : Nat) (p : Nat → Nat)
    (hc : Canonical (orbit 196 k) p L)
    (ha : Admissible L (columnSum p L)) (hL : 6 ≤ L)
    (hng : carry (columnSum p L) L = 0)
    (h0 : nextColumns (columnSum p L) L 0 = 10)
    (h1 : nextColumns (columnSum p L) L 1 = 6)
    (h2 : nextColumns (columnSum p L) L 2 = 10) : False := by
  have hh0 : carry (columnSum p L) (L-0) = 0 := by
    simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 10 _ _
    (ng_cell (columnSum p L) L 0 0 0 10 ha (by omega) hng rfl hh0 h0)
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_zero _ 6 _ _
    (ng_cell (columnSum p L) L 1 0 0 6 ha (by omega) hng hl1
      (by simpa only [Nat.reduceAdd, Nat.reduceMod] using hh1) h1)
  obtain ⟨hp2,_hl3,_hh3⟩ := ng_zero_zero _ 10 _ _
    (ng_cell (columnSum p L) L 2 0 0 10 ha (by omega) hng hl2
      (by simpa only [Nat.reduceAdd, Nat.reduceMod] using hh2) h2)
  exact actual_five_three_five_impossible k L p hc hL
    (by simpa only [Nat.reduceDiv] using hp0)
    (by simpa only [Nat.reduceDiv] using hp1)
    (by simpa only [Nat.reduceDiv] using hp2)

private theorem incoming_two_fourteen_fourteen_small
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 2)
    (h1 : nextColumns p L 1 = 14)
    (h2 : nextColumns p L 2 = 14)
    (_h3 : nextColumns p L 3 ≤ 1) :
    carry p L = 0 ∧ p 0 = 1 ∧ p 1 = 7 ∧ p 2 = 7 ∧ p 3 = 0 ∧
      carry p 1 = 0 ∧ carry p 2 = 0 ∧ carry p 3 = 0 ∧ carry p 4 = 0 ∧
      carry p (L-1) = 0 ∧ carry p (L-2) = 0 ∧ carry p (L-3) = 0 ∧
      carry p (L-4) = nextColumns p L 3 := by
  have hng : carry p L = 0 := by
    by_cases hn : carry p L = 0
    · exact hn
    have _hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    have _hbound := DecimalPrefixObstruction.overflow_outer_two_second_le_eleven
      p L ha (by omega) hg h0
    omega
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 2 _ _
    (ng_cell p L 0 0 0 2 ha (by omega) hng rfl hh0 h0)
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_zero _ 14 _ _
    (ng_cell p L 1 0 0 14 ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2,hl3,hh3⟩ := ng_zero_zero _ 14 _ _
    (ng_cell p L 2 0 0 14 ha (by omega) hng hl2 hh2 h2)
  obtain ⟨_hp3,hl4,_hh4⟩ := ng_zero_zero _ (nextColumns p L 3) _ _
    (ng_cell p L 3 0 0 (nextColumns p L 3) ha (by omega) hng hl3 hh3 rfl)
  refine ⟨hng,hp0,hp1,hp2,?_,hl1,hl2,hl3,hl4,hh1,hh2,hh3,?_⟩
  · omega
  · simpa only [Nat.reduceAdd,
      Nat.mod_eq_of_lt (by omega : nextColumns p L 3 < 2)] using _hh4


private theorem one_seven_second_scalar
    (x u v : Nat) (_hx : x ≤ 18) (_hu : u ≤ 1) (_hv : v ≤ 1)
    (hback : u = (x+v)/10)
    (hout : (x+1)%10+(10+u)%10 = 7) :
    x = 6+9*u := by
  have huCases : u = 0 ∨ u = 1 := by omega
  rcases huCases with rfl | rfl <;>
    simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero,
      Nat.reduceAdd, Nat.reduceMod] at hback hout ⊢ <;> omega

private theorem one_seven_third_scalar
    (x u v h : Nat) (_hx : x ≤ 18)
    (_hu : u ≤ 1) (_hv : v ≤ 1) (_hh : h ≤ 1)
    (hback : v = (x+h)/10)
    (hout : (x+u)%10+(6+9*u+v)%10 = 7) :
    x = 1+9*v := by
  have huCases : u = 0 ∨ u = 1 := by omega
  have hvCases : v = 0 ∨ v = 1 := by omega
  rcases huCases with rfl | rfl <;> rcases hvCases with rfl | rfl <;>
    simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero,
      Nat.reduceAdd, Nat.reduceMod] at hback hout ⊢ <;> omega

private theorem growing_into_one_seven_seven_zero
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 1)
    (h1 : nextColumns p L 1 = 7)
    (h2 : nextColumns p L 2 = 7)
    (h3 : nextColumns p L 3 = 0) :
    ∃ u : Nat, u ≤ 1 ∧
      p 0 = 10 ∧ p 1 = 6+9*u ∧ p 2 = 10 ∧ p 3 = 9 ∧
      carry p 1 = 1 ∧ carry p 2 = u ∧ carry p 3 = 1 ∧ carry p 4 = 1 ∧
      carry p (L-1) = u ∧ carry p (L-2) = 1 ∧
      carry p (L-3) = 0 ∧ carry p (L-4) = 0 := by
  obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 1 (by decide) (by decide)
    (growing_head p L 1 ha hg h0)
  let u := carry p (L-1)
  let v := carry p (L-2)
  let h := carry p (L-3)
  let t := carry p (L-4)
  have hu : u ≤ 1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hv : v ≤ 1 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hh : h ≤ 1 := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have _ht : t ≤ 1 := carry_bounded p L ha.2.2.1 (L-4) (Nat.sub_le L 4)
  have hx1 := ha.2.2.1 1 (by omega)
  have hx2 := ha.2.2.1 2 (by omega)
  have _hx3 := ha.2.2.1 3 (by omega)
  have hback1 := high_transition p L 1 ha (by omega)
  change u = (p 1+v)/10 at hback1
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 = (p 1+carry p 1)%10+(p 0+u)%10 at he1
  rw [h1,hp0,hl1] at he1
  have hp1 := one_seven_second_scalar (p 1) u v hx1 hu hv hback1 he1.symm
  have hl2 : carry p 2 = u := by
    change (p 1+carry p 1)/10 = u
    rw [hp1,hl1]
    have huCases : u = 0 ∨ u = 1 := by omega
    rcases huCases with hu0 | hu1 <;> omega
  have hback2 := high_transition p L 2 ha (by omega)
  change v = (p 2+h)/10 at hback2
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 = (p 2+carry p 2)%10+(p 1+v)%10 at he2
  rw [h2,hp1,hl2] at he2
  have hp2 := one_seven_third_scalar (p 2) u v h hx2 hu hv hh hback2 he2.symm
  have hl3 : carry p 3 = v := by
    change (p 2+carry p 2)/10 = v
    rw [hp2,hl2]
    have hvCases : v = 0 ∨ v = 1 := by omega
    rcases hvCases with hv0 | hv1 <;> omega
  have hback3 := high_transition p L 3 ha (by omega)
  change h = (p 3+t)/10 at hback3
  have he3 := growing_emission p L 3 ha (by decide) (by omega) hg
  change nextColumns p L 3 = (p 3+carry p 3)%10+(p 2+h)%10 at he3
  rw [h3,hp2,hl3] at he3
  have hv1 : v = 1 := by
    by_cases hv0 : v = 0
    · rw [hv0] at he3
      simp only [Nat.mul_zero, Nat.add_zero] at he3
      omega
    · omega
  have hh0 : h = 0 := by
    rw [hv1] at he3
    simp only [Nat.mul_one, Nat.reduceAdd] at he3
    omega
  have he3' := he3
  rw [hv1,hh0] at he3'
  simp only [Nat.mul_one,Nat.reduceAdd,Nat.add_zero,Nat.reduceMod] at he3'
  have hp3 : p 3 = 9 := by
    rw [hh0] at hback3
    omega
  have ht0 : t = 0 := by omega
  have hl4 : carry p 4 = 1 := by
    change (p 3+carry p 3)/10 = 1
    rw [hp3,hl3,hv1]
  refine ⟨u,hu,hp0,hp1,?_,hp3,hl1,hl2,?_,hl4,rfl,?_,?_,?_⟩
  · simpa only [hv1,Nat.mul_one,Nat.reduceAdd] using hp2
  · exact hl3.trans hv1
  · exact hv1
  · exact hh0
  · exact ht0

private theorem ten_six_third_scalar
    (x v h : Nat) (_hx : x ≤ 18) (_hv : v ≤ 1) (_hh : h ≤ 1)
    (hback : v = (x+h)/10)
    (hout : (x+1)%10+(16+v)%10 = 10) :
    x = 3+9*v := by
  have hvCases : v = 0 ∨ v = 1 := by omega
  rcases hvCases with rfl | rfl <;>
    simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod] at hback hout ⊢ <;> omega

private theorem ten_six_fourth_scalar
    (x v h t : Nat) (_hx : x ≤ 18)
    (_hv : v ≤ 1) (_hh : h ≤ 1) (_ht : t ≤ 1)
    (hback : h = (x+t)/10)
    (hout : (x+v)%10+(3+9*v+h)%10 = 9) :
    x = 6+9*h := by
  have hvCases : v = 0 ∨ v = 1 := by omega
  have hhCases : h = 0 ∨ h = 1 := by omega
  rcases hvCases with rfl | rfl <;> rcases hhCases with rfl | rfl <;>
    simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod] at hback hout ⊢ <;> omega

private theorem growing_into_ten_six_ten_nine
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 10)
    (h1 : nextColumns p L 1 = 6)
    (h2 : nextColumns p L 2 = 10)
    (h3 : nextColumns p L 3 = 9) :
    ∃ v h t : Nat, v ≤ 1 ∧ h ≤ 1 ∧ t ≤ 1 ∧
      p 0 = 9 ∧ p 1 = 16 ∧ p 2 = 3+9*v ∧ p 3 = 6+9*h ∧
      carry p 1 = 0 ∧ carry p 2 = 1 ∧ carry p 3 = v ∧ carry p 4 = h ∧
      carry p (L-1) = 1 ∧ carry p (L-2) = v ∧
      carry p (L-3) = h ∧ carry p (L-4) = t := by
  obtain ⟨hp0,hl1,hh1⟩ := growing_head_ten p L ha hg h0
  let v := carry p (L-2)
  let h := carry p (L-3)
  let t := carry p (L-4)
  have hv : v ≤ 1 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hh : h ≤ 1 := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have ht : t ≤ 1 := carry_bounded p L ha.2.2.1 (L-4) (Nat.sub_le L 4)
  have _hx1 := ha.2.2.1 1 (by omega)
  have hx2 := ha.2.2.1 2 (by omega)
  have hx3 := ha.2.2.1 3 (by omega)
  have hback1 := high_transition p L 1 ha (by omega)
  change carry p (L-1) = (p 1+v)/10 at hback1
  rw [hh1] at hback1
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 = (p 1+carry p 1)%10+(p 0+carry p (L-1))%10 at he1
  rw [h1,hp0,hl1,hh1] at he1
  simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at he1
  have hp1 : p 1 = 16 := by omega
  have hl2 : carry p 2 = 1 := by
    change (p 1+carry p 1)/10 = 1
    rw [hp1,hl1]
  have hback2 := high_transition p L 2 ha (by omega)
  change v = (p 2+h)/10 at hback2
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 = (p 2+carry p 2)%10+(p 1+v)%10 at he2
  rw [h2,hp1,hl2] at he2
  have hp2 := ten_six_third_scalar (p 2) v h hx2 hv hh hback2 he2.symm
  have hl3 : carry p 3 = v := by
    change (p 2+carry p 2)/10 = v
    rw [hp2,hl2]
    have hvCases : v = 0 ∨ v = 1 := by omega
    rcases hvCases with hv0 | hv1 <;> omega
  have hback3 := high_transition p L 3 ha (by omega)
  change h = (p 3+t)/10 at hback3
  have he3 := growing_emission p L 3 ha (by decide) (by omega) hg
  change nextColumns p L 3 = (p 3+carry p 3)%10+(p 2+h)%10 at he3
  rw [h3,hp2,hl3] at he3
  have hp3 := ten_six_fourth_scalar (p 3) v h t hx3 hv hh ht hback3 he3.symm
  have hl4 : carry p 4 = h := by
    change (p 3+carry p 3)/10 = h
    rw [hp3,hl3]
    have hhCases : h = 0 ∨ h = 1 := by omega
    rcases hhCases with hh0 | hh1eq <;> omega
  exact ⟨v,h,t,hv,hh,ht,hp0,hp1,hp2,hp3,hl1,hl2,hl3,hl4,hh1,rfl,rfl,rfl⟩

theorem actual196_two_fourteen_fourteen_small_fourth_incoming
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 6 ≤ W)
    (h0 : columnSum d W 0 = 2)
    (h1 : columnSum d W 1 = 14)
    (h2 : columnSum d W 2 = 14)
    (h3 : columnSum d W 3 ≤ 1) :
    16 ≤ k ∧ 11 ≤ W ∧
    ∃ p q r : Nat → Nat, ∃ v h t : Nat,
      v ≤ 1 ∧ h ≤ 1 ∧ t ≤ 1 ∧
      Canonical (orbit 196 (k-1)) p W ∧
      Admissible W (columnSum p W) ∧
      carry (columnSum p W) W = 0 ∧
      nextWidth (columnSum p W) W = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum p W) W i = columnSum d W i) ∧
      [columnSum p W 0,columnSum p W 1,columnSum p W 2,columnSum p W 3] =
        [1,7,7,0] ∧
      [carry (columnSum p W) 0,carry (columnSum p W) 1,
       carry (columnSum p W) 2,carry (columnSum p W) 3,
       carry (columnSum p W) 4] = [0,0,0,0,0] ∧
      [carry (columnSum p W) W,carry (columnSum p W) (W-1),
       carry (columnSum p W) (W-2),carry (columnSum p W) (W-3),
       carry (columnSum p W) (W-4)] = [0,0,0,0,columnSum d W 3] ∧
      Canonical (orbit 196 (k-2)) q (W-1) ∧
      Admissible (W-1) (columnSum q (W-1)) ∧
      carry (columnSum q (W-1)) (W-1) = 1 ∧
      nextWidth (columnSum q (W-1)) (W-1) = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum q (W-1)) (W-1) i = columnSum p W i) ∧
      [columnSum q (W-1) 0,columnSum q (W-1) 1,
       columnSum q (W-1) 2,columnSum q (W-1) 3] = [10,6,10,9] ∧
      [carry (columnSum q (W-1)) 0,carry (columnSum q (W-1)) 1,
       carry (columnSum q (W-1)) 2,carry (columnSum q (W-1)) 3,
       carry (columnSum q (W-1)) 4] = [0,1,0,1,1] ∧
      [carry (columnSum q (W-1)) (W-1),carry (columnSum q (W-1)) ((W-1)-1),
       carry (columnSum q (W-1)) ((W-1)-2),carry (columnSum q (W-1)) ((W-1)-3),
       carry (columnSum q (W-1)) ((W-1)-4)] = [1,0,1,0,0] ∧
      Canonical (orbit 196 (k-3)) r (W-2) ∧
      Admissible (W-2) (columnSum r (W-2)) ∧
      carry (columnSum r (W-2)) (W-2) = 1 ∧
      nextWidth (columnSum r (W-2)) (W-2) = W-1 ∧
      (∀ i : Nat, i < W-1 →
        nextColumns (columnSum r (W-2)) (W-2) i = columnSum q (W-1) i) ∧
      [columnSum r (W-2) 0,columnSum r (W-2) 1,
       columnSum r (W-2) 2,columnSum r (W-2) 3] = [9,16,3+9*v,6+9*h] ∧
      [carry (columnSum r (W-2)) 0,carry (columnSum r (W-2)) 1,
       carry (columnSum r (W-2)) 2,carry (columnSum r (W-2)) 3,
       carry (columnSum r (W-2)) 4] = [0,0,1,v,h] ∧
      [carry (columnSum r (W-2)) (W-2),carry (columnSum r (W-2)) ((W-2)-1),
       carry (columnSum r (W-2)) ((W-2)-2),carry (columnSum r (W-2)) ((W-2)-3),
       carry (columnSum r (W-2)) ((W-2)-4)] = [1,1,v,h,t] := by
  have hadmD := NormalizationBridge.canonical_admissible (orbit 196 k) d W hcanon
  have _hW7 : 7 ≤ W := by
    by_cases h7 : 7 ≤ W
    · exact h7
    · have _hW6 : W = 6 := by omega
      have hs := hadmD.2.2.2.1 2 (by omega)
      have hi : W-1-2 = 3 := by omega
      rw [hi,h2] at hs
      omega
  obtain ⟨p,LP,hcanP,hadmP,hLP,hnextP,hjoinP⟩ := actual_predecessor
    k W d (actual_positive_clock k W d hcanon (by omega)) hcanon (by omega)
  obtain ⟨hngP,hp0,hp1,hp2,hp3,hlP1,hlP2,hlP3,hlP4,hhP1,hhP2,hhP3,hhP4⟩ :=
    incoming_two_fourteen_fourteen_small (columnSum p LP) LP hadmP hLP
      ((hjoinP 0 (by omega)).trans h0)
      ((hjoinP 1 (by omega)).trans h1)
      ((hjoinP 2 (by omega)).trans h2)
      (by rw [hjoinP 3 (by omega)]; exact h3)
  have _hPW : LP = W := by
    simpa only [nextWidth,if_pos hngP] using hnextP
  subst LP
  have hhP4' : carry (columnSum p W) (W-4) = columnSum d W 3 :=
    hhP4.trans (hjoinP 3 (by omega))
  obtain ⟨q,LQ,hcanQ,hadmQ,_hLQ,hnextQ,hjoinQ⟩ := actual_predecessor
    (k-1) W p (actual_positive_clock (k-1) W p hcanP (by omega))
      hcanP (by omega)
  have hoQ0 := (hjoinQ 0 (by omega)).trans hp0
  have hoQ1 := (hjoinQ 1 (by omega)).trans hp1
  have hoQ2 := (hjoinQ 2 (by omega)).trans hp2
  have hoQ3 := (hjoinQ 3 (by omega)).trans hp3
  have hgQ : carry (columnSum q LQ) LQ = 1 := by
    have hb := carry_bounded (columnSum q LQ) LQ hadmQ.2.2.1 LQ (Nat.le_refl LQ)
    by_cases hng : carry (columnSum q LQ) LQ = 0
    · have _hmin := DecimalPrefixObstruction.no_overflow_outer_ge_two
        (columnSum q LQ) LQ hadmQ hng
      omega
    · omega
  have _hQW : LQ+1 = W := by
    simpa only [nextWidth,hgQ,Nat.one_ne_zero,if_false] using hnextQ
  have hQW' : LQ = W-1 := by omega
  subst LQ
  obtain ⟨u,_hu,hq0,hq1,hq2,hq3,hlQ1,hlQ2,hlQ3,hlQ4,
    hhQ1,hhQ2,hhQ3,hhQ4⟩ :=
    growing_into_one_seven_seven_zero (columnSum q (W-1)) (W-1)
      hadmQ (by omega) hgQ hoQ0 hoQ1 hoQ2 hoQ3
  have hu0 : u = 0 := by
    by_cases hz : u = 0
    · exact hz
    · have hu1 : u = 1 := by omega
      have hq15 : columnSum q (W-1) 1 = 15 := by
        simpa only [hu1,Nat.mul_one,Nat.reduceAdd] using hq1
      exact False.elim (actual_ten_fifteen_ten_impossible ((k-1)-1) (W-1) q
        hcanQ (by omega) hq0 hq15 hq2)
  have hq1' : columnSum q (W-1) 1 = 6 := by
    simpa only [hu0,Nat.mul_zero,Nat.add_zero] using hq1
  have hlQ2' : carry (columnSum q (W-1)) 2 = 0 := hlQ2.trans hu0
  have hhQ1' : carry (columnSum q (W-1)) ((W-1)-1) = 0 := hhQ1.trans hu0
  obtain ⟨r,LR,hcanR,hadmR,hLR,hnextR,hjoinR⟩ := actual_predecessor
    ((k-1)-1) (W-1) q
      (actual_positive_clock ((k-1)-1) (W-1) q hcanQ (by omega))
      hcanQ (by omega)
  have hoR0 := (hjoinR 0 (by omega)).trans hq0
  have hoR1 := (hjoinR 1 (by omega)).trans hq1'
  have hoR2 := (hjoinR 2 (by omega)).trans hq2
  have hoR3 := (hjoinR 3 (by omega)).trans hq3
  have hgR : carry (columnSum r LR) LR = 1 := by
    have hb := carry_bounded (columnSum r LR) LR hadmR.2.2.1 LR (Nat.le_refl LR)
    by_cases hng : carry (columnSum r LR) LR = 0
    · have hRW : LR = W-1 := by
        simpa only [nextWidth,if_pos hng] using hnextR
      exact False.elim (nongrowing_into_ten_six_ten_impossible
        (((k-1)-1)-1) LR r hcanR hadmR (by omega) hng hoR0 hoR1 hoR2)
    · omega
  have hRW : LR+1 = W-1 := by
    simpa only [nextWidth,hgR,Nat.one_ne_zero,if_false] using hnextR
  obtain ⟨v,h,t,hv,hh,ht,hr0,hr1,hr2,hr3,hlR1,hlR2,hlR3,hlR4,
    hhR1,hhR2,hhR3,hhR4⟩ :=
    growing_into_ten_six_ten_nine (columnSum r LR) LR hadmR hLR
      hgR hoR0 hoR1 hoR2 hoR3
  have _hLR7 : 7 ≤ LR := by
    have _hLR5 : 5 ≤ LR := by omega
    by_cases h7 : 7 ≤ LR
    · exact h7
    · have hcases : LR = 5 ∨ LR = 6 := by omega
      rcases hcases with h5 | h6
      · have hs := hadmR.2.2.2.1 1 (by omega)
        have hi : LR-1-1 = 3 := by omega
        rw [hi,hr1,hr3] at hs
        omega
      · have hs := hadmR.2.2.2.1 2 (by omega)
        have hi : LR-1-2 = 3 := by omega
        rw [hi,hr2,hr3] at hs
        omega
  have hcorner8 : LR = 8 → t = h := by
    intro h8
    have hi : LR-4 = 4 := by omega
    have htH := hhR4
    rw [hi,hlR4] at htH
    exact htH.symm
  have _hLR9 : 9 ≤ LR := by
    by_cases h9 : 9 ≤ LR
    · exact h9
    · have hcases : LR = 7 ∨ LR = 8 := by omega
      rcases hcases with h7 | h8
      · have hi : (W-1)-4 = 4 := by omega
        have hbad := hhQ4
        rw [hi,hlQ4] at hbad
        omega
      · have hs := hadmR.2.2.2.1 3 (by omega)
        have hi : LR-1-3 = 4 := by omega
        rw [hi] at hs
        have he4 := growing_emission (columnSum r LR) LR 4 hadmR
          (by decide) (by omega) hgR
        change nextColumns (columnSum r LR) LR 4 =
          (columnSum r LR 4+carry (columnSum r LR) 4)%10+
          (columnSum r LR 3+carry (columnSum r LR) (LR-4))%10 at he4
        rw [hjoinR 4 (by omega),←hs,hr3,hlR4,hhR4,hcorner8 h8] at he4
        have hmod : (6+9*h+h)%10 = 6 := by
          have hhCases : h = 0 ∨ h = 1 := by omega
          rcases hhCases with hh0 | hh1eq <;> omega
        rw [hmod] at he4
        have hhigh := (folded_carry_transition (columnSum q (W-1)) (W-1) 4
          (by omega) hadmQ.2.2.2.1).2
        rw [hhQ4] at hhigh
        omega
  have hRW' : LR = W-2 := by omega
  subst LR
  have hW11 : 11 ≤ W := by omega
  have hk16 : 16 ≤ k := by
    have _hclock := canonical_clock_width_upper (k-1) W p hcanP
    omega
  refine ⟨hk16,hW11,p,q,r,v,h,t,hv,hh,ht,hcanP,hadmP,hngP,hnextP,hjoinP,
    ?_,?_,?_,?_,hadmQ,hgQ,hnextQ,hjoinQ,?_,?_,?_,?_,hadmR,hgR,
    hnextR,hjoinR,?_,?_,?_⟩
  · simp only [hp0,hp1,hp2,hp3]
  · have hz : carry (columnSum p W) 0 = 0 := rfl
    simp only [hz,hlP1,hlP2,hlP3,hlP4]
  · simp only [hngP,hhP1,hhP2,hhP3,hhP4']
  · simpa only [Nat.sub_sub,Nat.reduceAdd] using hcanQ
  · simp only [hq0,hq1',hq2,hq3]
  · have hz : carry (columnSum q (W-1)) 0 = 0 := rfl
    simp only [hz,hlQ1,hlQ2',hlQ3,hlQ4]
  · simp only [hgQ,hhQ1',hhQ2,hhQ3,hhQ4]
  · simpa only [Nat.sub_sub,Nat.reduceAdd] using hcanR
  · simp only [hr0,hr1,hr2,hr3]
  · have hz : carry (columnSum r (W-2)) 0 = 0 := rfl
    simp only [hz,hlR1,hlR2,hlR3,hlR4]
  · simp only [hgR,hhR1,hhR2,hhR3,hhR4]

private theorem same_forward_fourth_contradiction
    (L W : Nat) (s r q : Nat → Nat)
    (hL : 4 ≤ L) (hLW : L+1 = W)
    (haS : Admissible L s) (haR : Admissible L r)
    (haQ : Admissible W q)
    (hngS : carry s L = 0) (hgR : carry r L = 1)
    (hsLow3 : carry s 3 = 0) (hsHigh3 : carry s (L-3) = 0)
    (hr2 : r 2 = 18) (hrLow3 : carry r 3 = 1)
    (hqHigh3 : carry q (W-3) = 0)
    (hSR : nextColumns s L 3 = r 3)
    (hRQ : nextColumns r L 3 = q 3)
    (hsLower : 5 ≤ s 3) (hsUpper : s 3 ≤ 9) : False := by
  have hindex : L-1-3 = L-4 := by omega
  have hsLow := (folded_carry_transition s L 3
    (by omega) haS.2.2.2.1).1
  simp only [Nat.reduceAdd, hsLow3, Nat.add_zero] at hsLow
  have hsLow4 : carry s 4 = 0 := by omega
  have hsEmit := next_column_no_overflow s L 3
    (by omega) haS.2.2.2.1 hngS
  simp only [Nat.reduceAdd, hindex, hSR, hsLow3, hsHigh3,
    hsLow4, Nat.add_zero, Nat.zero_add, Nat.mul_zero] at hsEmit
  have hrLower : 10 ≤ r 3 := by omega
  have hrUpper := haR.2.2.1 3 (by omega)
  have hrHigh4 := carry_bounded r L haR.2.2.1 (L-4) (Nat.sub_le L 4)
  have hrHigh := (folded_carry_transition r L 3
    (by omega) haR.2.2.2.1).2
  simp only [hindex] at hrHigh
  have hrHigh3 : carry r (L-3) = 1 := by omega
  have hdelayIndex : L-1-2 = L-3 := by omega
  have hrDelay := folded_delay_update r L 2 (by omega) haR.2.2.2.1
  simp only [Nat.reduceAdd, hdelayIndex, hr2, hrHigh3, Nat.reduceMod] at hrDelay
  have hrEmit := folded_emission_overflow r L 3 (by omega) hgR
  rw [hrDelay, hrLow3, hRQ] at hrEmit
  have hrMod : (r 3+1)%10+9 = r 3 := by omega
  have hqLower : 10 ≤ q 3 := by
    rw [hrEmit, hrMod]
    exact hrLower
  have hqHigh := (folded_carry_transition q W 3
    (by omega) haQ.2.2.2.1).2
  rw [hqHigh3] at hqHigh
  omega


private theorem same_forward_fourth_at_most_four
    (L W : Nat) (s r q : Nat → Nat)
    (hL : 4 ≤ L) (hLW : L+1 = W)
    (haS : Admissible L s) (haR : Admissible L r) (haQ : Admissible W q)
    (hngS : carry s L = 0) (hgR : carry r L = 1)
    (hsLow3 : carry s 3 = 0) (hsHigh3 : carry s (L-3) = 0)
    (hr2 : r 2 = 18) (hrLow3 : carry r 3 = 1)
    (hqHigh3 : carry q (W-3) = 0)
    (hSR : nextColumns s L 3 = r 3)
    (hRQ : nextColumns r L 3 = q 3) :
    s 3 ≤ 4 := by
  have hhigh := (folded_carry_transition s L 3 (by omega) haS.2.2.2.1).2
  rw [hsHigh3] at hhigh
  have hsUpper : s 3 ≤ 9 := by omega
  by_cases hsmall : s 3 ≤ 4
  · exact hsmall
  · exact False.elim (same_forward_fourth_contradiction L W s r q
      hL hLW haS haR haQ hngS hgR hsLow3 hsHigh3 hr2 hrLow3 hqHigh3
      hSR hRQ (by omega) hsUpper)

private theorem remaining_nongrowing_fourth_bounds
    (x a b y lo hi : Nat)
    (_ha : a ≤ 1) (_hb : b ≤ 1) (_hab : a ≤ b) (_hy : y ≤ 4)
    (hcell : NgCell x b (1-a) y lo hi) :
    (a = 0 → b = 0 → 10 ≤ x ∧ x ≤ 12) ∧
    (a = 0 → b = 1 → 9 ≤ x ∧ x ≤ 11) ∧
    (a = 1 → x ≤ 1) := by
  rcases hcell with ⟨_hx,_hlo,_hhi,hl,hh,he⟩
  refine ⟨?_,?_,?_⟩
  · intro ha0 hb0
    simp only [ha0,hb0,Nat.sub_zero,Nat.add_zero] at hl hh he
    constructor <;> omega
  · intro ha0 hb1
    simp only [ha0,hb1,Nat.sub_zero] at hl hh he
    constructor <;> omega
  · intro ha1
    have hb1 : b = 1 := by omega
    simp only [ha1,hb1,Nat.sub_self,Nat.add_zero] at hl hh he
    omega

theorem actual196_three_ten_fourteen_nongrowing_corner_refinement
    
    (k W a : Nat) (d : Nat → Nat)
    (ha : a ≤ 1)
    (hcanon : Canonical (orbit 196 k) d W)
    (h0 : columnSum d W 0 = 3)
    (h1 : columnSum d W 1 = 10)
    (h2 : columnSum d W 2 = 14+2*a) :
    5 ≤ W ∧ 3 ≤ k ∧
    ∃ (r : Nat → Nat) (L u v t : Nat),
      4 ≤ L ∧ L+1 = W ∧
      Canonical (orbit 196 (k-1)) r L ∧
      Admissible L (columnSum r L) ∧
      nextWidth (columnSum r L) L = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum r L) L i = columnSum d W i) ∧
      carry (columnSum r L) L = 1 ∧
      u ≤ 1 ∧ v ≤ 1 ∧ t ≤ 1 ∧
      [columnSum r L 0,columnSum r L 1,columnSum r L 2] =
        [12,7+9*u,7+2*a+9*v] ∧
      [carry (columnSum r L) 0,carry (columnSum r L) 1,
       carry (columnSum r L) 2,carry (columnSum r L) 3] = [0,1,u,v] ∧
      [carry (columnSum r L) L,carry (columnSum r L) (L-1),
       carry (columnSum r L) (L-2),carry (columnSum r L) (L-3)] = [1,u,v,t] ∧
      a+u ≤ v+1 ∧
      (a = 1 → v = 0 → t = 0) ∧
      (L = 4 → a = 0 ∧ u = v ∧ t = 1) ∧
      (L = 5 → v = 1 ∧ t = u) ∧
      (L = 6 → t = v) ∧
      (a = 1 →
        v = u ∧ 7 ≤ W ∧ 7 ≤ k ∧ 10 ≤ k ∧
        ∃ (s : Nat → Nat) (M e : Nat),
          Canonical (orbit 196 (k-2)) s M ∧
          Admissible M (columnSum s M) ∧ 4 ≤ M ∧
          nextWidth (columnSum s M) M = L ∧
          (∀ i : Nat, i < L →
            nextColumns (columnSum s M) M i = columnSum r L i) ∧
          carry (columnSum s M) M = 0 ∧ M = L ∧
          e ≤ 1 ∧ u+e ≤ 1 ∧
          [columnSum s M 0,columnSum s M 1,columnSum s M 2] =
            [6,3+5*u,9+5*e] ∧
          [carry (columnSum s M) 0,carry (columnSum s M) 1,
           carry (columnSum s M) 2,carry (columnSum s M) 3] = [0,0,0,e] ∧
          [carry (columnSum s M) M,carry (columnSum s M) (M-1),
           carry (columnSum s M) (M-2),carry (columnSum s M) (M-3)] =
            [0,0,1-u,1-u] ∧
          ((u = 0 ∧ e = 0) ∨ (u = 0 ∧ e = 1) ∨ (u = 1 ∧ e = 0)) ∧
          (u = 0 → e = 0 →
    6 ≤ M ∧
    ∃ p9 q9 r9 s9 : Nat → Nat, ∃ N9 b9 c9 h9 : Nat,
      5 ≤ N9 ∧ N9+1 = M ∧ b9 ≤ 1 ∧ c9 ≤ 1 ∧ h9 ≤ 1 ∧
      Canonical (orbit 196 (k-3)) p9 M ∧
      Admissible M (columnSum p9 M) ∧
      nextWidth (columnSum p9 M) M = M ∧
      (∀ i : Nat, i < M →
        nextColumns (columnSum p9 M) M i = columnSum s M i) ∧
      carry (columnSum p9 M) M = 0 ∧
      [(columnSum p9 M) 0,(columnSum p9 M) 1,(columnSum p9 M) 2] = [3,1,9+5*b9] ∧
      [carry (columnSum p9 M) 0,carry (columnSum p9 M) 1,
       carry (columnSum p9 M) 2,carry (columnSum p9 M) 3] = [0,0,0,b9] ∧
      [carry (columnSum p9 M) M,carry (columnSum p9 M) (M-1),
       carry (columnSum p9 M) (M-2),carry (columnSum p9 M) (M-3)] = [0,0,1,1] ∧
      Canonical (orbit 196 (k-4)) q9 M ∧
      Admissible M (columnSum q9 M) ∧
      nextWidth (columnSum q9 M) M = M ∧
      (∀ i : Nat, i < M →
        nextColumns (columnSum q9 M) M i = columnSum p9 M i) ∧
      carry (columnSum q9 M) M = 0 ∧
      [(columnSum q9 M) 0,(columnSum q9 M) 1,(columnSum q9 M) 2] = [1,10,14+2*b9] ∧
      [carry (columnSum q9 M) 0,carry (columnSum q9 M) 1,
       carry (columnSum q9 M) 2,carry (columnSum q9 M) 3] = [0,0,1,1] ∧
      [carry (columnSum q9 M) M,carry (columnSum q9 M) (M-1),
       carry (columnSum q9 M) (M-2),carry (columnSum q9 M) (M-3)] = [0,1,1,b9] ∧
      Canonical (orbit 196 (k-5)) r9 N9 ∧
      Admissible N9 (columnSum r9 N9) ∧
      nextWidth (columnSum r9 N9) N9 = M ∧
      (∀ i : Nat, i < M →
        nextColumns (columnSum r9 N9) N9 i = columnSum q9 M i) ∧
      carry (columnSum r9 N9) N9 = 1 ∧
      [(columnSum r9 N9) 0,(columnSum r9 N9) 1,(columnSum r9 N9) 2] = [10,18,5+2*b9+9*c9] ∧
      [carry (columnSum r9 N9) 0,carry (columnSum r9 N9) 1,
       carry (columnSum r9 N9) 2,carry (columnSum r9 N9) 3] = [0,1,1,c9] ∧
      [carry (columnSum r9 N9) N9,carry (columnSum r9 N9) (N9-1),
       carry (columnSum r9 N9) (N9-2),carry (columnSum r9 N9) (N9-3)] = [1,1,c9,h9] ∧
      Canonical (orbit 196 (k-6)) s9 N9 ∧
      Admissible N9 (columnSum s9 N9) ∧
      nextWidth (columnSum s9 N9) N9 = N9 ∧
      (∀ i : Nat, i < N9 →
        nextColumns (columnSum s9 N9) N9 i = columnSum r9 N9 i) ∧
      carry (columnSum s9 N9) N9 = 0 ∧
      [(columnSum s9 N9) 0,(columnSum s9 N9) 1,(columnSum s9 N9) 2] = [5,9,2+b9+5*c9] ∧
      [carry (columnSum s9 N9) 0,carry (columnSum s9 N9) 1,
       carry (columnSum s9 N9) 2,carry (columnSum s9 N9) 3] = [0,0,0,0] ∧
      [carry (columnSum s9 N9) N9,carry (columnSum s9 N9) (N9-1),
       carry (columnSum s9 N9) (N9-2),carry (columnSum s9 N9) (N9-3)] = [0,0,0,1-c9] ∧
      (b9 = 0 → c9 = 0 →
    ∃ r7 : Nat → Nat, ∃ N7 : Nat,
      Canonical (orbit 196 (k-7)) r7 N7 ∧
      Admissible N7 (columnSum r7 N7) ∧ 5 ≤ N7 ∧
      carry (columnSum r7 N7) N7 = 0 ∧ N7 = N9 ∧
      nextWidth (columnSum r7 N7) N7 = N9 ∧
      (∀ i : Nat, i < N9 → nextColumns (columnSum r7 N7) N7 i = columnSum s9 N9 i) ∧
      ∃ a7 : Nat, a7 ≤ 1 ∧
        [columnSum r7 N7 0,columnSum r7 N7 1,columnSum r7 N7 2] = [2,9+5*a7,11-a7] ∧
        [carry (columnSum r7 N7) 0,carry (columnSum r7 N7) 1,
         carry (columnSum r7 N7) 2,carry (columnSum r7 N7) 3] = [0,0,a7,1] ∧
        [carry (columnSum r7 N7) N7,carry (columnSum r7 N7) (N7-1),
         carry (columnSum r7 N7) (N7-2),carry (columnSum r7 N7) (N7-3)] = [0,1,1,a7]) ∧
      (b9 = 1 → c9 = 0 →
    ∃ r7 : Nat → Nat, ∃ N7 : Nat,
      Canonical (orbit 196 (k-7)) r7 N7 ∧
      Admissible N7 (columnSum r7 N7) ∧ 4 ≤ N7 ∧
      nextWidth (columnSum r7 N7) N7 = N9 ∧
      (∀ i : Nat, i < N9 → nextColumns (columnSum r7 N7) N7 i = columnSum s9 N9 i) ∧
      ((carry (columnSum r7 N7) N7 = 0 ∧ N7 = N9 ∧ 5 ≤ N7 ∧
        ∃ a7 : Nat, a7 ≤ 1 ∧
          [columnSum r7 N7 0,columnSum r7 N7 1,columnSum r7 N7 2] = [2,9+5*a7,11] ∧
          [carry (columnSum r7 N7) 0,carry (columnSum r7 N7) 1,
           carry (columnSum r7 N7) 2,carry (columnSum r7 N7) 3] = [0,0,a7,1] ∧
          [carry (columnSum r7 N7) N7,carry (columnSum r7 N7) (N7-1),
           carry (columnSum r7 N7) (N7-2),carry (columnSum r7 N7) (N7-3)] = [0,1,1,1-a7]) ∨
       (carry (columnSum r7 N7) N7 = 1 ∧ N7+1 = N9 ∧ 5 ≤ N7 ∧
          [columnSum r7 N7 0,columnSum r7 N7 1,columnSum r7 N7 2] = [14,13,9] ∧
          [carry (columnSum r7 N7) 0,carry (columnSum r7 N7) 1,
           carry (columnSum r7 N7) 2,carry (columnSum r7 N7) 3] = [0,1,1,1] ∧
          [carry (columnSum r7 N7) N7,carry (columnSum r7 N7) (N7-1),
           carry (columnSum r7 N7) (N7-2),carry (columnSum r7 N7) (N7-3)] = [1,1,0,0]))) ∧
      (b9 = 0 → c9 = 1 →
        8 ≤ W ∧
    6 ≤ N9 ∧ ∃ r7 : Nat → Nat, ∃ N7 : Nat,
      Canonical (orbit 196 (k-7)) r7 N7 ∧
      Admissible N7 (columnSum r7 N7) ∧ 4 ≤ N7 ∧
      nextWidth (columnSum r7 N7) N7 = N9 ∧
      (∀ i : Nat, i < N9 → nextColumns (columnSum r7 N7) N7 i = columnSum s9 N9 i) ∧
      ((carry (columnSum r7 N7) N7 = 0 ∧ N7 = N9 ∧ 6 ≤ N7 ∧
        ∃ a7 : Nat, a7 ≤ 1 ∧
          [columnSum r7 N7 0,columnSum r7 N7 1,columnSum r7 N7 2] = [2,9+5*a7,13] ∧
          [carry (columnSum r7 N7) 0,carry (columnSum r7 N7) 1,
           carry (columnSum r7 N7) 2,carry (columnSum r7 N7) 3] = [0,0,a7,1] ∧
          [carry (columnSum r7 N7) N7,carry (columnSum r7 N7) (N7-1),
           carry (columnSum r7 N7) (N7-2),carry (columnSum r7 N7) (N7-3)] = [0,1,1,1-a7]) ∨
       (carry (columnSum r7 N7) N7 = 1 ∧ N7+1 = N9 ∧ 5 ≤ N7 ∧
        ∃ a7 b7 h7 : Nat, a7 ≤ 1 ∧ b7 ≤ 1 ∧ h7 ≤ 1 ∧
          [columnSum r7 N7 0,columnSum r7 N7 1,columnSum r7 N7 2] = [14,4+9*a7,3+9*b7] ∧
          [carry (columnSum r7 N7) 0,carry (columnSum r7 N7) 1,
           carry (columnSum r7 N7) 2,carry (columnSum r7 N7) 3] = [0,1,a7,b7] ∧
          [carry (columnSum r7 N7) N7,carry (columnSum r7 N7) (N7-1),
           carry (columnSum r7 N7) (N7-2),carry (columnSum r7 N7) (N7-3)] = [1,a7,b7,h7] ∧
          (N7 = 5 → b7 = 1 ∧ h7 = a7)))) ∧
      (b9 = 1 → c9 = 1 →
    ∃ r7 : Nat → Nat, ∃ N7 : Nat,
      Canonical (orbit 196 (k-7)) r7 N7 ∧
      Admissible N7 (columnSum r7 N7) ∧ 4 ≤ N7 ∧
      nextWidth (columnSum r7 N7) N7 = N9 ∧
      (∀ i : Nat, i < N9 → nextColumns (columnSum r7 N7) N7 i = columnSum s9 N9 i) ∧
      ((carry (columnSum r7 N7) N7 = 0 ∧ N7 = N9 ∧ 5 ≤ N7 ∧
        ∃ a7 : Nat, a7 ≤ 1 ∧
          [columnSum r7 N7 0,columnSum r7 N7 1,columnSum r7 N7 2] = [2,9+5*a7,14-a7] ∧
          [carry (columnSum r7 N7) 0,carry (columnSum r7 N7) 1,
           carry (columnSum r7 N7) 2,carry (columnSum r7 N7) 3] = [0,0,a7,1] ∧
          [carry (columnSum r7 N7) N7,carry (columnSum r7 N7) (N7-1),
           carry (columnSum r7 N7) (N7-2),carry (columnSum r7 N7) (N7-3)] = [0,1,1,a7] ∧
          (N7 = 5 → a7 = 0)) ∨
       (carry (columnSum r7 N7) N7 = 1 ∧ N7+1 = N9 ∧
        ∃ a7 b7 h7 : Nat, a7 ≤ 1 ∧ b7 ≤ 1 ∧ h7 ≤ 1 ∧
          [columnSum r7 N7 0,columnSum r7 N7 1,columnSum r7 N7 2] = [14,4+9*a7,4+9*b7] ∧
          [carry (columnSum r7 N7) 0,carry (columnSum r7 N7) 1,
           carry (columnSum r7 N7) 2,carry (columnSum r7 N7) 3] = [0,1,a7,b7] ∧
          [carry (columnSum r7 N7) N7,carry (columnSum r7 N7) (N7-1),
           carry (columnSum r7 N7) (N7-2),carry (columnSum r7 N7) (N7-3)] = [1,a7,b7,h7] ∧
          (N7 = 4 → a7 = b7 ∧ h7 = 1) ∧
          (N7 = 5 → b7 = 0 ∧ h7 = a7))))) ∧
          (u = 0 → e = 1 →
            8 ≤ W ∧
    7 ≤ M ∧ ∃ p14 q14 r14 s14 : Nat → Nat, ∃ h14 : Nat, h14 ≤ 1 ∧
        Canonical (orbit 196 (k-3)) p14 M ∧
        Admissible M (columnSum p14 M) ∧
        carry (columnSum p14 M) M = 0 ∧
        nextWidth (columnSum p14 M) M = M ∧
        (∀ i : Nat, i < M →
          nextColumns (columnSum p14 M) M i = columnSum s M i) ∧
        [(columnSum p14 M) 0,(columnSum p14 M) 1,(columnSum p14 M) 2] = [3,1,17] ∧
        [carry (columnSum p14 M) 0,carry (columnSum p14 M) 1,carry (columnSum p14 M) 2,carry (columnSum p14 M) 3] = [0,0,0,1] ∧
        [carry (columnSum p14 M) M,carry (columnSum p14 M) (M-1),carry (columnSum p14 M) (M-2),carry (columnSum p14 M) (M-3)] = [0,0,1,0] ∧
        Canonical (orbit 196 (k-4)) q14 M ∧
        Admissible M (columnSum q14 M) ∧
        carry (columnSum q14 M) M = 0 ∧
        nextWidth (columnSum q14 M) M = M ∧
        (∀ i : Nat, i < M →
          nextColumns (columnSum q14 M) M i = columnSum p14 M i) ∧
        [(columnSum q14 M) 0,(columnSum q14 M) 1,(columnSum q14 M) 2] = [1,10,18] ∧
        [carry (columnSum q14 M) 0,carry (columnSum q14 M) 1,carry (columnSum q14 M) 2,carry (columnSum q14 M) 3] = [0,0,1,1] ∧
        [carry (columnSum q14 M) M,carry (columnSum q14 M) (M-1),carry (columnSum q14 M) (M-2),carry (columnSum q14 M) (M-3)] = [0,1,1,0] ∧
        Canonical (orbit 196 (k-5)) r14 (M-1) ∧
        Admissible (M-1) (columnSum r14 (M-1)) ∧
        carry (columnSum r14 (M-1)) (M-1) = 1 ∧
        nextWidth (columnSum r14 (M-1)) (M-1) = M ∧
        (∀ i : Nat, i < M →
          nextColumns (columnSum r14 (M-1)) (M-1) i = columnSum q14 M i) ∧
        [(columnSum r14 (M-1)) 0,(columnSum r14 (M-1)) 1,(columnSum r14 (M-1)) 2] = [10,18,18] ∧
        [carry (columnSum r14 (M-1)) 0,carry (columnSum r14 (M-1)) 1,carry (columnSum r14 (M-1)) 2,carry (columnSum r14 (M-1)) 3] = [0,1,1,1] ∧
        [carry (columnSum r14 (M-1)) (M-1),carry (columnSum r14 (M-1)) ((M-1)-1),carry (columnSum r14 (M-1)) ((M-1)-2),carry (columnSum r14 (M-1)) ((M-1)-3)] = [1,1,1,h14] ∧
        Canonical (orbit 196 (k-6)) s14 (M-1) ∧
        Admissible (M-1) (columnSum s14 (M-1)) ∧
        carry (columnSum s14 (M-1)) (M-1) = 0 ∧
        nextWidth (columnSum s14 (M-1)) (M-1) = (M-1) ∧
        (∀ i : Nat, i < (M-1) →
          nextColumns (columnSum s14 (M-1)) (M-1) i = columnSum r14 (M-1) i) ∧
        [(columnSum s14 (M-1)) 0,(columnSum s14 (M-1)) 1,(columnSum s14 (M-1)) 2] = [5,9,9] ∧
        [carry (columnSum s14 (M-1)) 0,carry (columnSum s14 (M-1)) 1,carry (columnSum s14 (M-1)) 2,carry (columnSum s14 (M-1)) 3] = [0,0,0,0] ∧
        [carry (columnSum s14 (M-1)) (M-1),carry (columnSum s14 (M-1)) ((M-1)-1),carry (columnSum s14 (M-1)) ((M-1)-2),carry (columnSum s14 (M-1)) ((M-1)-3)] = [0,0,0,0] ∧
    columnSum s14 (M-1) 3 ≤ 4 ∧
    ∃ r7 : Nat → Nat, ∃ N7 : Nat,
      Canonical (orbit 196 (k-7)) r7 N7 ∧
      Admissible N7 (columnSum r7 N7) ∧ 4 ≤ N7 ∧
      nextWidth (columnSum r7 N7) N7 = (M-1) ∧
      (∀ i : Nat, i < (M-1) → nextColumns (columnSum r7 N7) N7 i = columnSum s14 (M-1) i) ∧
      carry (columnSum r7 N7) N7 = 0 ∧
      ((carry (columnSum r7 N7) N7 = 0 ∧ N7 = (M-1) ∧
        ∃ a7 b7 : Nat, a7 ≤ 1 ∧ b7 ≤ 1 ∧ a7 ≤ b7 ∧
          [columnSum r7 N7 0,columnSum r7 N7 1,columnSum r7 N7 2] = [2,9+5*a7,9+5*b7] ∧
          [carry (columnSum r7 N7) 0,carry (columnSum r7 N7) 1,
           carry (columnSum r7 N7) 2,carry (columnSum r7 N7) 3] = [0,0,a7,b7] ∧
          [carry (columnSum r7 N7) N7,carry (columnSum r7 N7) (N7-1),
           carry (columnSum r7 N7) (N7-2),carry (columnSum r7 N7) (N7-3)] = [0,1,1,1-a7] ∧
          (a7 = 0 → b7 = 0 →
            10 ≤ columnSum r7 N7 3 ∧ columnSum r7 N7 3 ≤ 12) ∧
          (a7 = 0 → b7 = 1 →
            9 ≤ columnSum r7 N7 3 ∧ columnSum r7 N7 3 ≤ 11) ∧
          (a7 = 1 → columnSum r7 N7 3 ≤ 1 ∧
    23 ≤ k ∧ 11 ≤ N7 ∧
    ∃ r8 r9 r10 : Nat → Nat, ∃ v10 h10 t10 : Nat,
      v10 ≤ 1 ∧ h10 ≤ 1 ∧ t10 ≤ 1 ∧
      Canonical (orbit 196 (k-8)) r8 N7 ∧
      Admissible N7 (columnSum r8 N7) ∧
      carry (columnSum r8 N7) N7 = 0 ∧
      nextWidth (columnSum r8 N7) N7 = N7 ∧
      (∀ i : Nat, i < N7 →
        nextColumns (columnSum r8 N7) N7 i = columnSum r7 N7 i) ∧
      [columnSum r8 N7 0,columnSum r8 N7 1,columnSum r8 N7 2,columnSum r8 N7 3] =
        [1,7,7,0] ∧
      [carry (columnSum r8 N7) 0,carry (columnSum r8 N7) 1,
       carry (columnSum r8 N7) 2,carry (columnSum r8 N7) 3,
       carry (columnSum r8 N7) 4] = [0,0,0,0,0] ∧
      [carry (columnSum r8 N7) N7,carry (columnSum r8 N7) (N7-1),
       carry (columnSum r8 N7) (N7-2),carry (columnSum r8 N7) (N7-3),
       carry (columnSum r8 N7) (N7-4)] = [0,0,0,0,columnSum r7 N7 3] ∧
      Canonical (orbit 196 (k-9)) r9 (N7-1) ∧
      Admissible (N7-1) (columnSum r9 (N7-1)) ∧
      carry (columnSum r9 (N7-1)) (N7-1) = 1 ∧
      nextWidth (columnSum r9 (N7-1)) (N7-1) = N7 ∧
      (∀ i : Nat, i < N7 →
        nextColumns (columnSum r9 (N7-1)) (N7-1) i = columnSum r8 N7 i) ∧
      [columnSum r9 (N7-1) 0,columnSum r9 (N7-1) 1,
       columnSum r9 (N7-1) 2,columnSum r9 (N7-1) 3] = [10,6,10,9] ∧
      [carry (columnSum r9 (N7-1)) 0,carry (columnSum r9 (N7-1)) 1,
       carry (columnSum r9 (N7-1)) 2,carry (columnSum r9 (N7-1)) 3,
       carry (columnSum r9 (N7-1)) 4] = [0,1,0,1,1] ∧
      [carry (columnSum r9 (N7-1)) (N7-1),carry (columnSum r9 (N7-1)) ((N7-1)-1),
       carry (columnSum r9 (N7-1)) ((N7-1)-2),carry (columnSum r9 (N7-1)) ((N7-1)-3),
       carry (columnSum r9 (N7-1)) ((N7-1)-4)] = [1,0,1,0,0] ∧
      Canonical (orbit 196 (k-10)) r10 (N7-2) ∧
      Admissible (N7-2) (columnSum r10 (N7-2)) ∧
      carry (columnSum r10 (N7-2)) (N7-2) = 1 ∧
      nextWidth (columnSum r10 (N7-2)) (N7-2) = N7-1 ∧
      (∀ i : Nat, i < N7-1 →
        nextColumns (columnSum r10 (N7-2)) (N7-2) i = columnSum r9 (N7-1) i) ∧
      [columnSum r10 (N7-2) 0,columnSum r10 (N7-2) 1,
       columnSum r10 (N7-2) 2,columnSum r10 (N7-2) 3] = [9,16,3+9*v10,6+9*h10] ∧
      [carry (columnSum r10 (N7-2)) 0,carry (columnSum r10 (N7-2)) 1,
       carry (columnSum r10 (N7-2)) 2,carry (columnSum r10 (N7-2)) 3,
       carry (columnSum r10 (N7-2)) 4] = [0,0,1,v10,h10] ∧
      [carry (columnSum r10 (N7-2)) (N7-2),carry (columnSum r10 (N7-2)) ((N7-2)-1),
       carry (columnSum r10 (N7-2)) ((N7-2)-2),carry (columnSum r10 (N7-2)) ((N7-2)-3),
       carry (columnSum r10 (N7-2)) ((N7-2)-4)] = [1,1,v10,h10,t10])) ∨
       (carry (columnSum r7 N7) N7 = 1 ∧ N7+1 = (M-1) ∧ 5 ≤ N7 ∧
        ∃ a7 b7 h7 : Nat, a7 ≤ 1 ∧ b7 ≤ 1 ∧ h7 ≤ 1 ∧
          [columnSum r7 N7 0,columnSum r7 N7 1,columnSum r7 N7 2] = [14,4+9*a7,5+9*b7] ∧
          [carry (columnSum r7 N7) 0,carry (columnSum r7 N7) 1,
           carry (columnSum r7 N7) 2,carry (columnSum r7 N7) 3] = [0,1,a7,b7] ∧
          [carry (columnSum r7 N7) N7,carry (columnSum r7 N7) (N7-1),
           carry (columnSum r7 N7) (N7-2),carry (columnSum r7 N7) (N7-3)] = [1,a7,b7,h7] ∧
          b7 = 0 ∧ 9 ≤ W ∧
    a7 = 1 ∧ 6 ≤ N7 ∧ ∃ p7 q7 : Nat → Nat, ∃ j7 : Nat, j7 ≤ 1 ∧
        Canonical (orbit 196 (k-8)) p7 N7 ∧
        Admissible N7 (columnSum p7 N7) ∧
        carry (columnSum p7 N7) N7 = 0 ∧
        nextWidth (columnSum p7 N7) N7 = N7 ∧
        (∀ i : Nat, i < N7 →
          nextColumns (columnSum p7 N7) N7 i = columnSum r7 N7 i) ∧
        [(columnSum p7 N7) 0,(columnSum p7 N7) 1,(columnSum p7 N7) 2] = [7,6,12+5*b7] ∧
        [carry (columnSum p7 N7) 0,carry (columnSum p7 N7) 1,carry (columnSum p7 N7) 2,carry (columnSum p7 N7) 3] = [0,0,0,1] ∧
        [carry (columnSum p7 N7) N7,carry (columnSum p7 N7) (N7-1),carry (columnSum p7 N7) (N7-2),carry (columnSum p7 N7) (N7-3)] = [0,0,1,1-b7] ∧
        Canonical (orbit 196 (k-9)) q7 (N7-1) ∧
        Admissible (N7-1) (columnSum q7 (N7-1)) ∧
        carry (columnSum q7 (N7-1)) (N7-1) = 1 ∧
        nextWidth (columnSum q7 (N7-1)) (N7-1) = N7 ∧
        (∀ i : Nat, i < N7 →
          nextColumns (columnSum q7 (N7-1)) (N7-1) i = columnSum p7 N7 i) ∧
        [(columnSum q7 (N7-1)) 0,(columnSum q7 (N7-1)) 1,(columnSum q7 (N7-1)) 2] = [16,9,2+5*b7] ∧
        [carry (columnSum q7 (N7-1)) 0,carry (columnSum q7 (N7-1)) 1,carry (columnSum q7 (N7-1)) 2,carry (columnSum q7 (N7-1)) 3] = [0,1,1,0] ∧
        [carry (columnSum q7 (N7-1)) (N7-1),carry (columnSum q7 (N7-1)) ((N7-1)-1),carry (columnSum q7 (N7-1)) ((N7-1)-2),carry (columnSum q7 (N7-1)) ((N7-1)-3)] = [1,0,0,j7] ∧
        h7 = 0 ∧
        9 ≤ columnSum p7 N7 3 ∧ columnSum p7 N7 3 ≤ 11 ∧
        columnSum r7 N7 3 ≤ 4 ∧
        5 ≤ columnSum s14 (M-1) 3 ∧ columnSum s14 (M-1) 3 ≤ 9))) ∧
          (u = 1 →
    ∃ r8 : Nat → Nat, ∃ N8 b8 c8 h8 : Nat,
      Canonical (orbit 196 (k-3)) r8 N8 ∧ Admissible N8 (columnSum r8 N8) ∧
      5 ≤ N8 ∧ carry (columnSum r8 N8) N8 = 1 ∧ N8+1 = M ∧
      nextWidth (columnSum r8 N8) N8 = M ∧
      (∀ i : Nat, i < M →
        nextColumns (columnSum r8 N8) N8 i = columnSum s M i) ∧
      b8 ≤ 1 ∧ c8 ≤ 1 ∧ h8 ≤ 1 ∧
      [columnSum r8 N8 0,columnSum r8 N8 1,columnSum r8 N8 2] = [15,2+9*b8,7+9*c8] ∧
      [carry (columnSum r8 N8) 0,carry (columnSum r8 N8) 1,
       carry (columnSum r8 N8) 2,carry (columnSum r8 N8) 3] = [0,1,b8,c8] ∧
      [carry (columnSum r8 N8) N8,carry (columnSum r8 N8) (N8-1),
       carry (columnSum r8 N8) (N8-2),carry (columnSum r8 N8) (N8-3)] = [1,b8,c8,h8])) := by
  obtain ⟨hW5,hk3,r,L,u,v,t,hL4,hLW,hcanR,hadmR,hnextR,hjoinR,
    hgrowR,hu,hv,ht,hprefixR,hlowR,hhighR,hcorr,hforced,hcorner4,
    hcorner5,hcorner6,hselected⟩ :=
    ThreeTenFourteenFiveNineNongrowingSelection.actual196_three_ten_fourteen_five_nine_nongrowing_selection
      k W a d ha hcanon h0 h1 h2
  refine ⟨hW5,hk3,r,L,u,v,t,hL4,hLW,hcanR,hadmR,hnextR,hjoinR,
    hgrowR,hu,hv,ht,hprefixR,hlowR,hhighR,hcorr,hforced,hcorner4,
    hcorner5,hcorner6,?_⟩
  intro ha1
  obtain ⟨hvu,hW7,hk7,hk10,s,M,e,hcanS,hadmS,hM4,hnextS,hjoinS,
    hngS,hML,he,hue,hprefixS,hlowS,hhighS,hcases,hbranch9,hbranch14,hbranch8⟩ :=
    hselected ha1
  refine ⟨hvu,hW7,hk7,hk10,s,M,e,hcanS,hadmS,hM4,hnextS,hjoinS,
    hngS,hML,he,hue,hprefixS,hlowS,hhighS,hcases,hbranch9,?_,hbranch8⟩
  intro hu0 he1
  obtain ⟨hW8,hM7,p14,q14,r14,s14,h14,hh14,
    hcanP14,hadmP14,hngP14,hnextP14,hjoinP14,hpreP14,hlowP14,hhighP14,
    hcanQ14,hadmQ14,hngQ14,hnextQ14,hjoinQ14,hpreQ14,hlowQ14,hhighQ14,
    hcanR14,hadmR14,hgR14,hnextR14,hjoinR14,hpreR14,hlowR14,hhighR14,
    hcanS14,hadmS14,hngS14,hnextS14,hjoinS14,hpreS14,hlowS14,hhighS14,
    htail7⟩ := hbranch14 hu0 he1
  have hslo := hlowS14
  have hshi := hhighS14
  have hrvals := hpreR14
  have hrlo := hlowR14
  have hqhi := hhighQ14
  simp only [List.cons.injEq, and_true] at hslo hshi hrvals hrlo hqhi
  have hMpos : 1 ≤ M := Nat.le_trans (by decide : 1 ≤ 7) hM7
  have hMpred : 6 ≤ M-1 := Nat.sub_le_sub_right hM7 1
  have hMpred4 : 4 ≤ M-1 := Nat.le_trans (by decide : 4 ≤ 6) hMpred
  have hMpred_succ : M-1+1 = M := Nat.sub_add_cancel hMpos
  have hT4 := same_forward_fourth_at_most_four
    (M-1) M (columnSum s14 (M-1)) (columnSum r14 (M-1))
    (columnSum q14 M) hMpred4 hMpred_succ
    hadmS14 hadmR14 hadmQ14 hngS14 hgR14
    hslo.2.2.2 hshi.2.2.2 hrvals.2.2 hrlo.2.2.2 hqhi.2.2.2
    (hjoinS14 3 (by omega)) (hjoinR14 3 (by omega))
  refine ⟨hW8,hM7,p14,q14,r14,s14,h14,hh14,
    hcanP14,hadmP14,hngP14,hnextP14,hjoinP14,hpreP14,hlowP14,hhighP14,
    hcanQ14,hadmQ14,hngQ14,hnextQ14,hjoinQ14,hpreQ14,hlowQ14,hhighQ14,
    hcanR14,hadmR14,hgR14,hnextR14,hjoinR14,hpreR14,hlowR14,hhighR14,
    hcanS14,hadmS14,hngS14,hnextS14,hjoinS14,hpreS14,hlowS14,hhighS14,hT4,?_⟩
  obtain ⟨r7,N7,hcanR7,hadmR7,hN4,hnextR7,hjoinR7,hngR7,hcases7⟩ := htail7
  refine ⟨r7,N7,hcanR7,hadmR7,hN4,hnextR7,hjoinR7,hngR7,?_⟩
  rcases hcases7 with hng7 | hg7
  · rcases hng7 with ⟨hng7,hNW,a7,b7,ha7,hb7,hab7,hpre7,hlow7,hhigh7⟩
    have hlo := hlow7
    have hhi := hhigh7
    simp only [List.cons.injEq, and_true] at hlo hhi
    have hcell := ng_cell (columnSum r7 N7) N7 3 b7 (1-a7)
      (columnSum s14 (M-1) 3) hadmR7 (by omega) hng7
      hlo.2.2.2 hhi.2.2.2 (hjoinR7 3 (by omega))
    obtain ⟨h00,h01,h11⟩ := remaining_nongrowing_fourth_bounds
      (columnSum r7 N7 3) a7 b7 (columnSum s14 (M-1) 3)
      (carry (columnSum r7 N7) 4) (carry (columnSum r7 N7) (N7-4))
      ha7 hb7 hab7 hT4 hcell
    refine Or.inl ⟨hng7,hNW,a7,b7,ha7,hb7,hab7,hpre7,hlow7,hhigh7,h00,h01,?_⟩
    intro ha7one
    have hb7one : b7 = 1 := by omega
    have hV1 := h11 ha7one
    have hvals := hpre7
    simp only [List.cons.injEq, and_true, ha7one, hb7one, Nat.mul_one,
      Nat.reduceAdd] at hvals
    obtain ⟨_hknew,hNnew,hnew⟩ :=
      actual196_two_fourteen_fourteen_small_fourth_incoming
        (k-7) N7 r7 hcanR7 (by omega) hvals.1 hvals.2.1 hvals.2.2 hV1
    refine ⟨hV1,?_,hNnew,?_⟩
    · omega
    · simpa only [Nat.sub_sub,Nat.reduceAdd] using hnew
  · have _hg : carry (columnSum r7 N7) N7 = 1 := hg7.1
    omega

#print axioms actual196_two_fourteen_fourteen_small_fourth_incoming
#print axioms actual196_three_ten_fourteen_nongrowing_corner_refinement

end P196.Actual196NongrowthAdjacency.TwoFourteenFourteenSmallFourthIncoming
