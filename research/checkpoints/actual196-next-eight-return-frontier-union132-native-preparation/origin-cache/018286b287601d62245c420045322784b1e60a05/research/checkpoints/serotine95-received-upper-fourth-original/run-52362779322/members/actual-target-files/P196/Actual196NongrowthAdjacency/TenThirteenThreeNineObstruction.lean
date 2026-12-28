import P196.Foundations.LychrelDigitSums
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
SOURCE_ONLY_UNCOMPILED. Complementary actual [10,13,3,9] incoming lineage.
The same canonical history has three nongrowing predecessors
[5,6,11,14], [2,13,5,7], [1,6,12,13], then a growing predecessor
[10,5+9*a,7+9*b,6+9*c]. The growing profile retains all four bounded carry bits.
The retained fifth-column inequalities close this actual lineage: its last
row must have fifth column at most one and at least five. Every canonical
clock and column join remains explicit. No P196 resolution is claimed.
-/

namespace P196.Actual196NongrowthAdjacency.TenThirteenThreeNineObstruction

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

private theorem growing_head_small
    (x a b y : Nat) (hy0 : 1 ≤ y) (hy9 : y ≤ 9)
    (h : GrowingHead x a b y) :
    x = y+9 ∧ a = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _he, _ht⟩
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

private theorem high_transition
    (p : Nat → Nat) (L i : Nat) (ha : Admissible L p) (hfit : i < L) :
    carry p (L-i) = (p i + carry p (L-(i+1)))/10 := by
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using (folded_carry_transition p L i hfit ha.2.2.2.1).2

private theorem one_six_second_scalar
    (x a b : Nat) (_hx : x ≤ 18) (_ha : a ≤ 1) (_hb : b ≤ 1)
    (_ht : a = (x+b)/10)
    (_he : 6 = (x+1)%10 + (10+a)%10) :
    x = 5+9*a := by omega

private theorem one_six_twelve_third_scalar
    (x a b c : Nat) (_hx : x ≤ 18)
    (_ha : a ≤ 1) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (_ht : b = (x+c)/10)
    (_he : 12 = (x+a)%10 + (5+9*a+b)%10) :
    x = 7+9*b := by omega

private theorem ng_zero_one_three
    (x a b : Nat) (h : NgCell x 0 1 3 a b) :
    x = 11 ∧ a = 1 ∧ b = 1 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_one_one_nine
    (x a b : Nat) (h : NgCell x 1 1 9 a b) :
    x = 14 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_zero_one_six
    (x a b : Nat) (h : NgCell x 0 1 6 a b) :
    x = 13 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_one_zero_eleven
    (x a b : Nat) (h : NgCell x 1 0 11 a b) :
    x = 5 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_zero_one_five
    (x a b : Nat) (h : NgCell x 0 1 5 a b) :
    x = 12 ∧ a = 1 ∧ b = 1 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_one_one_seven
    (x a b : Nat) (h : NgCell x 1 1 7 a b) :
    x = 13 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem five_six_second_scalar
    (x a b : Nat) (_hx : x ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1)
    (_ht : a = (x+b)/10)
    (_he : 6 = (x+1)%10+(14+a)%10) :
    x = 1+9*a ∧ (x+1)/10 = a := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl <;>
    constructor <;> omega

private theorem five_six_eleven_third_scalar
    (x a b c : Nat) (_hx : x ≤ 18)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (_ht : b = (x+c)/10)
    (_he : 11 = (x+a)%10+(1+9*a+b)%10) :
    a = 0 ∧ b = 1 ∧ x = 9 ∧ c = 1 ∧ (x+a)/10 = 0 := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  have hc01 : c = 0 ∨ c = 1 := by omega
  rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl <;>
    rcases hc01 with rfl | rfl <;>
    refine ⟨by omega,by omega,by omega,by omega,by omega⟩

private theorem one_six_low_quotients
    (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    (5+9*a+1)/10 = a ∧ (7+9*b+a)/10 = b := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl <;> decide

private theorem one_six_twelve_thirteen_fourth_scalar
    (x b c t : Nat) (_hx : x ≤ 18)
    (hb : b ≤ 1) (hc : c ≤ 1) (ht : t ≤ 1)
    (_hh : c = (x+t)/10)
    (_he : 13 = (x+b)%10+(7+9*b+c)%10) :
    x = 6+9*c ∧ (x+b)/10 = c := by
  have hb01 : b = 0 ∨ b = 1 := by omega
  have hc01 : c = 0 ∨ c = 1 := by omega
  have ht01 : t = 0 ∨ t = 1 := by omega
  rcases hb01 with rfl | rfl <;> rcases hc01 with rfl | rfl <;>
    rcases ht01 with rfl | rfl <;> constructor <;> omega

private theorem ten_thirteen_forces_nongrowing
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 10) (h1 : nextColumns p L 1 = 13) :
    carry p L = 0 := by
  by_cases hng : carry p L = 0
  · exact hng
  apply False.elim
  have hbnd := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
  have hg : carry p L = 1 := by omega
  rcases growing_head p L 10 ha hg h0 with ⟨hx,hlb,hhb,he,ht⟩
  have hp0 : p 0 = 9 := by omega
  have hl1 : carry p 1 = 0 := by omega
  have hh1 : carry p (L-1) = 1 := by omega
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1+carry p 1)%10+(p 0+carry p (L-1))%10 at he1
  rw [h1,hp0,hl1,hh1] at he1
  have hm := Nat.mod_lt (p 1) (by decide : 0 < 10)
  simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at he1
  omega

private theorem two_thirteen_forces_nongrowing
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 2) (h1 : nextColumns p L 1 = 13) :
    carry p L = 0 := by
  by_cases hng : carry p L = 0
  · exact hng
  apply False.elim
  have hbnd := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
  have hg : carry p L = 1 := by omega
  obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 2 (by decide) (by decide)
    (growing_head p L 2 ha hg h0)
  have hh1b := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1+carry p 1)%10+(p 0+carry p (L-1))%10 at he1
  rw [h1,hp0,hl1] at he1
  have hm := Nat.mod_lt (p 1+1) (by decide : 0 < 10)
  have hr : (11+carry p (L-1))%10 ≤ 2 := by omega
  omega

private theorem five_six_eleven_fourteen_forces_nongrowing
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 5) (h1 : nextColumns p L 1 = 6)
    (h2 : nextColumns p L 2 = 11) (h3 : nextColumns p L 3 = 14) :
    carry p L = 0 := by
  by_cases hng : carry p L = 0
  · exact hng
  apply False.elim
  have hbnd := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
  have hg : carry p L = 1 := by omega
  obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 5 (by decide) (by decide)
    (growing_head p L 5 ha hg h0)
  let a := carry p (L-1)
  let b := carry p (L-2)
  let c := carry p (L-3)
  have hab : a ≤ 1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hbb : b ≤ 1 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hcb : c ≤ 1 := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have ht1 := high_transition p L 1 ha (by omega)
  change a = (p 1+b)/10 at ht1
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 = (p 1+carry p 1)%10+(p 0+a)%10 at he1
  rw [h1,hp0,hl1] at he1
  have hs1 := five_six_second_scalar (p 1) a b
    (ha.2.2.1 1 (by omega)) hab hbb ht1 he1
  have hl2 : carry p 2 = a := by
    change (p 1+carry p 1)/10 = a
    rw [hl1]
    exact hs1.2
  have ht2 := high_transition p L 2 ha (by omega)
  change b = (p 2+c)/10 at ht2
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 = (p 2+carry p 2)%10+(p 1+b)%10 at he2
  rw [h2,hs1.1,hl2] at he2
  obtain ⟨_ha0,_hb1,hp2,hc1,hlo3⟩ :=
    five_six_eleven_third_scalar (p 2) a b c
      (ha.2.2.1 2 (by omega)) hab hbb hcb ht2 he2
  have hl3 : carry p 3 = 0 := by
    change (p 2+carry p 2)/10 = 0
    rw [hl2]
    exact hlo3
  have he3 := growing_emission p L 3 ha (by decide) (by omega) hg
  change nextColumns p L 3 = (p 3+carry p 3)%10+(p 2+c)%10 at he3
  rw [h3,hp2,hl3,hc1] at he3
  have hm := Nat.mod_lt (p 3) (by decide : 0 < 10)
  simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at he3
  omega

private theorem incoming_ten_thirteen_three_nine_profile
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 10) (h1 : nextColumns p L 1 = 13)
    (h2 : nextColumns p L 2 = 3) (h3 : nextColumns p L 3 = 9) :
    carry p L = 0 ∧ nextWidth p L = L ∧
      [p 0,p 1,p 2,p 3] = [5,6,11,14] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,0,0,1,1] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] =
        [0,0,1,1,0] := by
  have hng := ten_thirteen_forces_nongrowing p L ha hL h0 h1
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0raw,hl1,hh1raw⟩ := ng_zero_zero _ 10 _ _
    (ng_cell p L 0 0 0 10 ha (by omega) hng hl0 hh0 h0)
  have hp0 : p 0 = 5 := by
    simpa only [Nat.reduceDiv] using hp0raw
  have hh1 : carry p (L-1) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1raw
  obtain ⟨hp1raw,hl2,hh2raw⟩ := ng_zero_zero _ 13 _ _
    (ng_cell p L 1 0 0 13 ha (by omega) hng hl1 hh1 h1)
  have hp1 : p 1 = 6 := by
    simpa only [Nat.reduceDiv] using hp1raw
  have hh2 : carry p (L-2) = 1 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh2raw
  obtain ⟨hp2,hl3,hh3⟩ := ng_zero_one_three _ _ _
    (ng_cell p L 2 0 1 3 ha (by omega) hng hl2 hh2 h2)
  obtain ⟨hp3,hl4,hh4⟩ := ng_one_one_nine _ _ _
    (ng_cell p L 3 1 1 9 ha (by omega) hng hl3 hh3 h3)
  refine ⟨hng,by simp only [nextWidth,if_pos hng],?_,?_,?_⟩
  · simp only [hp0,hp1,hp2,hp3]
  · simp only [hl0,hl1,hl2,hl3,hl4]
  · simp only [hng,hh1,hh2,hh3,hh4]

private theorem incoming_five_six_eleven_fourteen_profile
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 5) (h1 : nextColumns p L 1 = 6)
    (h2 : nextColumns p L 2 = 11) (h3 : nextColumns p L 3 = 14) :
    carry p L = 0 ∧ nextWidth p L = L ∧
      [p 0,p 1,p 2,p 3] = [2,13,5,7] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,0,1,0,0] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] =
        [0,1,0,0,0] := by
  have hng := five_six_eleven_fourteen_forces_nongrowing p L ha hL h0 h1 h2 h3
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0raw,hl1,hh1raw⟩ := ng_zero_zero _ 5 _ _
    (ng_cell p L 0 0 0 5 ha (by omega) hng hl0 hh0 h0)
  have hp0 : p 0 = 2 := by
    simpa only [Nat.reduceDiv] using hp0raw
  have hh1 : carry p (L-1) = 1 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1raw
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_one_six _ _ _
    (ng_cell p L 1 0 1 6 ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2,hl3,hh3⟩ := ng_one_zero_eleven _ _ _
    (ng_cell p L 2 1 0 11 ha (by omega) hng hl2 hh2 h2)
  obtain ⟨hp3raw,hl4,hh4raw⟩ := ng_zero_zero _ 14 _ _
    (ng_cell p L 3 0 0 14 ha (by omega) hng hl3 hh3 h3)
  have hp3 : p 3 = 7 := by
    simpa only [Nat.reduceDiv] using hp3raw
  have hh4 : carry p (L-4) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh4raw
  refine ⟨hng,by simp only [nextWidth,if_pos hng],?_,?_,?_⟩
  · simp only [hp0,hp1,hp2,hp3]
  · simp only [hl0,hl1,hl2,hl3,hl4]
  · simp only [hng,hh1,hh2,hh3,hh4]

private theorem incoming_two_thirteen_five_seven_profile
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 2) (h1 : nextColumns p L 1 = 13)
    (h2 : nextColumns p L 2 = 5) (h3 : nextColumns p L 3 = 7) :
    carry p L = 0 ∧ nextWidth p L = L ∧
      [p 0,p 1,p 2,p 3] = [1,6,12,13] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,0,0,1,1] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] =
        [0,0,1,1,0] := by
  have hng := two_thirteen_forces_nongrowing p L ha hL h0 h1
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0raw,hl1,hh1raw⟩ := ng_zero_zero _ 2 _ _
    (ng_cell p L 0 0 0 2 ha (by omega) hng hl0 hh0 h0)
  have hp0 : p 0 = 1 := by
    simpa only [Nat.reduceDiv] using hp0raw
  have hh1 : carry p (L-1) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1raw
  obtain ⟨hp1raw,hl2,hh2raw⟩ := ng_zero_zero _ 13 _ _
    (ng_cell p L 1 0 0 13 ha (by omega) hng hl1 hh1 h1)
  have hp1 : p 1 = 6 := by
    simpa only [Nat.reduceDiv] using hp1raw
  have hh2 : carry p (L-2) = 1 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh2raw
  obtain ⟨hp2,hl3,hh3⟩ := ng_zero_one_five _ _ _
    (ng_cell p L 2 0 1 5 ha (by omega) hng hl2 hh2 h2)
  obtain ⟨hp3,hl4,hh4⟩ := ng_one_one_seven _ _ _
    (ng_cell p L 3 1 1 7 ha (by omega) hng hl3 hh3 h3)
  refine ⟨hng,by simp only [nextWidth,if_pos hng],?_,?_,?_⟩
  · simp only [hp0,hp1,hp2,hp3]
  · simp only [hl0,hl1,hl2,hl3,hl4]
  · simp only [hng,hh1,hh2,hh3,hh4]

private theorem actual196_ten_thirteen_three_nine_step
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 13)
    (h2 : columnSum d W 2 = 3) (h3 : columnSum d W 3 = 9) :
    0 < k ∧ k-1 < k ∧ ∃ p : Nat → Nat,
      Canonical (orbit 196 (k-1)) p W ∧ Admissible W (columnSum p W) ∧
      carry (columnSum p W) W = 0 ∧ nextWidth (columnSum p W) W = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum p W) W i = columnSum d W i) ∧
      [columnSum p W 0,columnSum p W 1,columnSum p W 2,columnSum p W 3] =
        [5,6,11,14] ∧
      [carry (columnSum p W) 0,carry (columnSum p W) 1,carry (columnSum p W) 2,
       carry (columnSum p W) 3,carry (columnSum p W) 4] = [0,0,0,1,1] ∧
      [carry (columnSum p W) W,carry (columnSum p W) (W-1),
       carry (columnSum p W) (W-2),carry (columnSum p W) (W-3),
       carry (columnSum p W) (W-4)] = [0,0,1,1,0] := by
  have hk := actual_positive_clock k W d hcanon hW
  have hstrict : k-1 < k := by omega
  obtain ⟨p,L,hp,ha,hL,hnext,hjoin⟩ := actual_predecessor k W d hk hcanon hW
  obtain ⟨hng,hwidth,hpre,hlow,hhigh⟩ :=
    incoming_ten_thirteen_three_nine_profile (columnSum p L) L ha hL
      ((hjoin 0 (by omega)).trans h0) ((hjoin 1 (by omega)).trans h1)
      ((hjoin 2 (by omega)).trans h2) ((hjoin 3 (by omega)).trans h3)
  have hLW : L = W := hwidth.symm.trans hnext
  subst L
  exact ⟨hk,hstrict,p,hp,ha,hng,hwidth,hjoin,hpre,hlow,hhigh⟩

private theorem actual196_five_six_eleven_fourteen_step
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 5) (h1 : columnSum d W 1 = 6)
    (h2 : columnSum d W 2 = 11) (h3 : columnSum d W 3 = 14) :
    0 < k ∧ k-1 < k ∧ ∃ p : Nat → Nat,
      Canonical (orbit 196 (k-1)) p W ∧ Admissible W (columnSum p W) ∧
      carry (columnSum p W) W = 0 ∧ nextWidth (columnSum p W) W = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum p W) W i = columnSum d W i) ∧
      [columnSum p W 0,columnSum p W 1,columnSum p W 2,columnSum p W 3] =
        [2,13,5,7] ∧
      [carry (columnSum p W) 0,carry (columnSum p W) 1,carry (columnSum p W) 2,
       carry (columnSum p W) 3,carry (columnSum p W) 4] = [0,0,1,0,0] ∧
      [carry (columnSum p W) W,carry (columnSum p W) (W-1),
       carry (columnSum p W) (W-2),carry (columnSum p W) (W-3),
       carry (columnSum p W) (W-4)] = [0,1,0,0,0] := by
  have hk := actual_positive_clock k W d hcanon hW
  have hstrict : k-1 < k := by omega
  obtain ⟨p,L,hp,ha,hL,hnext,hjoin⟩ := actual_predecessor k W d hk hcanon hW
  obtain ⟨hng,hwidth,hpre,hlow,hhigh⟩ :=
    incoming_five_six_eleven_fourteen_profile (columnSum p L) L ha hL
      ((hjoin 0 (by omega)).trans h0) ((hjoin 1 (by omega)).trans h1)
      ((hjoin 2 (by omega)).trans h2) ((hjoin 3 (by omega)).trans h3)
  have hLW : L = W := hwidth.symm.trans hnext
  subst L
  exact ⟨hk,hstrict,p,hp,ha,hng,hwidth,hjoin,hpre,hlow,hhigh⟩

private theorem actual196_two_thirteen_five_seven_step
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 2) (h1 : columnSum d W 1 = 13)
    (h2 : columnSum d W 2 = 5) (h3 : columnSum d W 3 = 7) :
    0 < k ∧ k-1 < k ∧ ∃ p : Nat → Nat,
      Canonical (orbit 196 (k-1)) p W ∧ Admissible W (columnSum p W) ∧
      carry (columnSum p W) W = 0 ∧ nextWidth (columnSum p W) W = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum p W) W i = columnSum d W i) ∧
      [columnSum p W 0,columnSum p W 1,columnSum p W 2,columnSum p W 3] =
        [1,6,12,13] ∧
      [carry (columnSum p W) 0,carry (columnSum p W) 1,carry (columnSum p W) 2,
       carry (columnSum p W) 3,carry (columnSum p W) 4] = [0,0,0,1,1] ∧
      [carry (columnSum p W) W,carry (columnSum p W) (W-1),
       carry (columnSum p W) (W-2),carry (columnSum p W) (W-3),
       carry (columnSum p W) (W-4)] = [0,0,1,1,0] := by
  have hk := actual_positive_clock k W d hcanon hW
  have hstrict : k-1 < k := by omega
  obtain ⟨p,L,hp,ha,hL,hnext,hjoin⟩ := actual_predecessor k W d hk hcanon hW
  obtain ⟨hng,hwidth,hpre,hlow,hhigh⟩ :=
    incoming_two_thirteen_five_seven_profile (columnSum p L) L ha hL
      ((hjoin 0 (by omega)).trans h0) ((hjoin 1 (by omega)).trans h1)
      ((hjoin 2 (by omega)).trans h2) ((hjoin 3 (by omega)).trans h3)
  have hLW : L = W := hwidth.symm.trans hnext
  subst L
  exact ⟨hk,hstrict,p,hp,ha,hng,hwidth,hjoin,hpre,hlow,hhigh⟩

/-- Complete physical growing cover of the fourth-thirteen [1,6,12] port. -/
theorem admissible_one_six_twelve_thirteen_incoming
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 1) (h1 : nextColumns p L 1 = 6)
    (h2 : nextColumns p L 2 = 12) (h3 : nextColumns p L 3 = 13) :
    ∃ a b c t : Nat,
      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ t ≤ 1 ∧
      carry p L = 1 ∧ 7 ≤ L ∧ nextWidth p L = L+1 ∧
      [p 0,p 1,p 2,p 3] = [10,5+9*a,7+9*b,6+9*c] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,1,a,b,c] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] =
        [1,a,b,c,t] ∧
      (L = 7 → c = 0 ∧ t = b) ∧ (L = 8 → c = t) := by
  have hbnd := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
  have hg : carry p L = 1 := by
    by_cases hng : carry p L = 0
    · have hmin := DecimalPrefixObstruction.no_overflow_outer_ge_two p L ha hng
      omega
    · omega
  obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 1 (by decide) (by decide)
    (growing_head p L 1 ha hg h0)
  let a := carry p (L-1)
  let b := carry p (L-2)
  let c := carry p (L-3)
  let t := carry p (L-4)
  have hab : a ≤ 1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hbb : b ≤ 1 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hcb : c ≤ 1 := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have htb : t ≤ 1 := carry_bounded p L ha.2.2.1 (L-4) (Nat.sub_le L 4)
  have ht1 := high_transition p L 1 ha (by omega)
  change a = (p 1+b)/10 at ht1
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 = (p 1+carry p 1)%10+(p 0+a)%10 at he1
  rw [h1,hp0,hl1] at he1
  have hp1 := one_six_second_scalar (p 1) a b
    (ha.2.2.1 1 (by omega)) hab hbb ht1 he1
  have hlo := one_six_low_quotients a b hab hbb
  have hl2 : carry p 2 = a := by
    change (p 1+carry p 1)/10 = a
    rw [hp1,hl1]
    exact hlo.1
  have ht2 := high_transition p L 2 ha (by omega)
  change b = (p 2+c)/10 at ht2
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 = (p 2+carry p 2)%10+(p 1+b)%10 at he2
  rw [h2,hp1,hl2] at he2
  have hp2 := one_six_twelve_third_scalar (p 2) a b c
    (ha.2.2.1 2 (by omega)) hab hbb hcb ht2 he2
  have hl3 : carry p 3 = b := by
    change (p 2+carry p 2)/10 = b
    rw [hp2,hl2]
    exact hlo.2
  have ht3 := high_transition p L 3 ha (by omega)
  change c = (p 3+t)/10 at ht3
  have he3 := growing_emission p L 3 ha (by decide) (by omega) hg
  change nextColumns p L 3 = (p 3+carry p 3)%10+(p 2+c)%10 at he3
  rw [h3,hp2,hl3] at he3
  obtain ⟨hp3,hlo4⟩ := one_six_twelve_thirteen_fourth_scalar (p 3) b c t
    (ha.2.2.1 3 (by omega)) hbb hcb htb ht3 he3
  have hl4 : carry p 4 = c := by
    change (p 3+carry p 3)/10 = c
    rw [hl3]
    exact hlo4
  have hL7 : 7 ≤ L := by
    by_cases hwide : 7 ≤ L
    · exact hwide
    apply False.elim
    have hcases : L = 4 ∨ L = 5 ∨ L = 6 := by omega
    rcases hcases with h4 | h5 | h6
    · have hr := ha.2.2.2.1 0 (by omega)
      have hi : L-1-0 = 3 := by omega
      rw [hi,hp0,hp3] at hr
      omega
    · have hr := ha.2.2.2.1 1 (by omega)
      have hi : L-1-1 = 3 := by omega
      rw [hi,hp1,hp3] at hr
      omega
    · have hr := ha.2.2.2.1 2 (by omega)
      have hi : L-1-2 = 3 := by omega
      rw [hi,hp2,hp3] at hr
      omega
  have h7 : L = 7 → c = 0 ∧ t = b := by
    intro hlen
    have hi : 3 = L-1-3 := by omega
    have hpar := ha.2.2.2.2 3 (by omega) hi
    rw [hp3] at hpar
    have hc0 : c = 0 := by
      have hc01 : c = 0 ∨ c = 1 := by omega
      rcases hc01 with hzero | hone
      · exact hzero
      · rw [hone] at hpar
        omega
    have htb' : t = b := by
      change carry p (L-4) = b
      have hind : L-4 = 3 := by omega
      rw [hind]
      exact hl3
    exact ⟨hc0,htb'⟩
  have h8 : L = 8 → c = t := by
    intro hlen
    change c = carry p (L-4)
    have hind : L-4 = 4 := by omega
    rw [hind]
    exact hl4.symm
  have hg0 : carry p L ≠ 0 := by omega
  have hwidth : nextWidth p L = L+1 := by
    simp only [nextWidth,if_neg hg0]
  have hl0 : carry p 0 = 0 := rfl
  refine ⟨a,b,c,t,hab,hbb,hcb,htb,hg,hL7,hwidth,?_,?_,?_,h7,h8⟩
  · simp only [hp0,hp1,hp2,hp3,Nat.reduceAdd]
  · simp only [hl0,hl1,hl2,hl3,hl4]
  · change [carry p L,a,b,c,t] = [1,a,b,c,t]
    rw [hg]

/-- Actual lift on the same predecessor, with the exact smaller width retained. -/
theorem actual196_one_six_twelve_thirteen_incoming
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 1) (h1 : columnSum d W 1 = 6)
    (h2 : columnSum d W 2 = 12) (h3 : columnSum d W 3 = 13) :
    8 ≤ W ∧ 0 < k ∧ k-1 < k ∧
      ∃ p : Nat → Nat, ∃ L a b c t : Nat,
        Canonical (orbit 196 (k-1)) p L ∧ Admissible L (columnSum p L) ∧
        7 ≤ L ∧ L+1 = W ∧ L = W-1 ∧ nextWidth (columnSum p L) L = W ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum p L) L i = columnSum d W i) ∧
        a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ t ≤ 1 ∧ carry (columnSum p L) L = 1 ∧
        [columnSum p L 0,columnSum p L 1,columnSum p L 2,columnSum p L 3] =
          [10,5+9*a,7+9*b,6+9*c] ∧
        [carry (columnSum p L) 0,carry (columnSum p L) 1,carry (columnSum p L) 2,
         carry (columnSum p L) 3,carry (columnSum p L) 4] = [0,1,a,b,c] ∧
        [carry (columnSum p L) L,carry (columnSum p L) (L-1),
         carry (columnSum p L) (L-2),carry (columnSum p L) (L-3),
         carry (columnSum p L) (L-4)] = [1,a,b,c,t] ∧
        (L = 7 → c = 0 ∧ t = b) ∧ (L = 8 → c = t) := by
  have hk := actual_positive_clock k W d hcanon hW
  have hstrict : k-1 < k := by omega
  obtain ⟨p,L,hp,ha,hL,hnext,hjoin⟩ := actual_predecessor k W d hk hcanon hW
  obtain ⟨a,b,c,t,hab,hbb,hcb,htb,hg,hL7,hwidth,hpre,hlow,hhigh,h7,h8⟩ :=
    admissible_one_six_twelve_thirteen_incoming (columnSum p L) L ha hL
      ((hjoin 0 (by omega)).trans h0) ((hjoin 1 (by omega)).trans h1)
      ((hjoin 2 (by omega)).trans h2) ((hjoin 3 (by omega)).trans h3)
  have hplus : L+1 = W := hwidth.symm.trans hnext
  have hminus : L = W-1 := by omega
  have hW8 : 8 ≤ W := by
    have hle : 8 ≤ L+1 := Nat.add_le_add_right hL7 1
    exact hplus ▸ hle
  exact ⟨hW8,hk,hstrict,p,L,a,b,c,t,hp,ha,hL7,hplus,hminus,hnext,hjoin,
    hab,hbb,hcb,htb,hg,hpre,hlow,hhigh,h7,h8⟩

private theorem growing_reflected_fifth_ge_five
    (c t : Nat) (hc : c ≤ 1) (ht : t ≤ 1) :
    5 ≤ (6+9*c+t)%10 := by
  have hc01 : c = 0 ∨ c = 1 := by omega
  have ht01 : t = 0 ∨ t = 1 := by omega
  rcases hc01 with rfl | rfl <;> rcases ht01 with rfl | rfl <;> decide

private theorem ng_one_zero_output_le_four
    (x y a b : Nat) (h : NgCell x 1 0 y a b) (_hy : y ≤ 4) :
    x ≤ 1 := by
  rcases h with ⟨_hx,ha,hb,_hl,_hh,_he⟩
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl <;> omega

private theorem column_le_nine_of_zero_high
    (x t : Nat) (_h : 0 = (x+t)/10) : x ≤ 9 := by omega

private theorem half_le_four
    (x y : Nat) (_hy : y ≤ 9) (_hx : x = y/2) : x ≤ 4 := by omega

/-- The reflected fifth summand of every incoming [1,6,12,13] is at least five. -/
theorem admissible_one_six_twelve_thirteen_fifth_ge_five
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 1) (h1 : nextColumns p L 1 = 6)
    (h2 : nextColumns p L 2 = 12) (h3 : nextColumns p L 3 = 13) :
    5 ≤ nextColumns p L 4 := by
  obtain ⟨a,b,c,t,_hab,_hbb,hcb,htb,hg,hL7,_hwidth,hpre,_hlow,hhigh,_h7,_h8⟩ :=
    admissible_one_six_twelve_thirteen_incoming p L ha hL h0 h1 h2 h3
  have hp := hpre
  have hh := hhigh
  simp only [List.cons.injEq,and_true] at hp hh
  have hfit : 4 < L := Nat.lt_of_lt_of_le (by decide : 4 < 7) hL7
  have he := growing_emission p L 4 ha (by decide) hfit hg
  change nextColumns p L 4 =
    (p 4+carry p 4)%10+(p 3+carry p (L-4))%10 at he
  rw [hp.2.2.2,hh.2.2.2.2] at he
  have hmin := growing_reflected_fifth_ge_five c t hcb htb
  omega

theorem actual196_one_six_twelve_thirteen_fifth_ge_five
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 1) (h1 : columnSum d W 1 = 6)
    (h2 : columnSum d W 2 = 12) (h3 : columnSum d W 3 = 13) :
    5 ≤ columnSum d W 4 := by
  have hk := actual_positive_clock k W d hcanon hW
  have h4W : 4 < W := Nat.lt_of_lt_of_le (by decide : 4 < 5) hW
  obtain ⟨p,L,_hp,ha,hL,_hnext,hjoin⟩ := actual_predecessor k W d hk hcanon hW
  have hmin := admissible_one_six_twelve_thirteen_fifth_ge_five
    (columnSum p L) L ha hL
    ((hjoin 0 (by omega)).trans h0) ((hjoin 1 (by omega)).trans h1)
    ((hjoin 2 (by omega)).trans h2) ((hjoin 3 (by omega)).trans h3)
  rw [hjoin 4 h4W] at hmin
  exact hmin

/-- Three SAME nongrowing predecessors force the last fifth column at most one,
while its genuine growing predecessor forces that same column at least five. -/
theorem actual196_ten_thirteen_three_nine_impossible
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 13)
    (h2 : columnSum d W 2 = 3) (h3 : columnSum d W 3 = 9) : False := by
  have h4W : 4 < W := Nat.lt_of_lt_of_le (by decide : 4 < 5) hW
  obtain ⟨_hk,_hstepP,p,hcanP,haP,_hngP,_hnextP,_hjoinP,hpreP,_hlowP,hhighP⟩ :=
    actual196_ten_thirteen_three_nine_step k W d hcanon hW h0 h1 h2 h3
  have hp := hpreP
  simp only [List.cons.injEq,and_true] at hp
  obtain ⟨_hkp,_hstepQ,q,hcanQ,haQ,hngQ,_hnextQ,hjoinQ,hpreQ,hlowQ,hhighQ⟩ :=
    actual196_five_six_eleven_fourteen_step (k-1) W p hcanP hW
      hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  have hq := hpreQ
  simp only [List.cons.injEq,and_true] at hq
  obtain ⟨_hkq,_hstepR,r,hcanR,haR,hngR,_hnextR,hjoinR,hpreR,hlowR,hhighR⟩ :=
    actual196_two_thirteen_five_seven_step ((k-1)-1) W q hcanQ hW
      hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
  have hhp := hhighP
  have hlq := hlowQ
  have hhq := hhighQ
  have hlr := hlowR
  have hhr := hhighR
  simp only [List.cons.injEq,and_true] at hhp hlq hhq hlr hhr
  have hbackP := high_transition (columnSum p W) W 4 haP h4W
  rw [hhp.2.2.2.2] at hbackP
  have hp4 := column_le_nine_of_zero_high
    (columnSum p W 4) (carry (columnSum p W) (W-(4+1))) hbackP
  obtain ⟨hq4half,_hlq5,_hhq5⟩ := ng_zero_zero _ _ _ _
    (ng_cell (columnSum q W) W 4 0 0 (columnSum p W 4) haQ h4W hngQ
      hlq.2.2.2.2 hhq.2.2.2.2 (hjoinQ 4 h4W))
  have hq4 := half_le_four (columnSum q W 4) (columnSum p W 4) hp4 hq4half
  have hr4 := ng_one_zero_output_le_four _ _ _ _
    (ng_cell (columnSum r W) W 4 1 0 (columnSum q W 4) haR h4W hngR
      hlr.2.2.2.2 hhr.2.2.2.2 (hjoinR 4 h4W)) hq4
  have hr := hpreR
  simp only [List.cons.injEq,and_true] at hr
  have hmin := actual196_one_six_twelve_thirteen_fifth_ge_five
    (((k-1)-1)-1) W r hcanR hW hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
  exact (by decide : ¬ (5 ≤ 1)) (Nat.le_trans hmin hr4)

end P196.Actual196NongrowthAdjacency.TenThirteenThreeNineObstruction

#print axioms P196.Actual196NongrowthAdjacency.TenThirteenThreeNineObstruction.admissible_one_six_twelve_thirteen_incoming
#print axioms P196.Actual196NongrowthAdjacency.TenThirteenThreeNineObstruction.actual196_one_six_twelve_thirteen_incoming
#print axioms P196.Actual196NongrowthAdjacency.TenThirteenThreeNineObstruction.admissible_one_six_twelve_thirteen_fifth_ge_five
#print axioms P196.Actual196NongrowthAdjacency.TenThirteenThreeNineObstruction.actual196_one_six_twelve_thirteen_fifth_ge_five
#print axioms P196.Actual196NongrowthAdjacency.TenThirteenThreeNineObstruction.actual196_ten_thirteen_three_nine_impossible
