import P196.Foundations.LychrelDigitSums
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction
import P196.Actual196NongrowthAdjacency.OneFiveTwelveNineIncoming

/-!
SOURCE_ONLY_UNCOMPILED. The actual high-second/low-third subcase of the
one-five-twelve-nine incoming family is excluded through three SAME
nongrowing predecessors. Both fourth-column choices remain correlated.
Eighteen utility and obstruction declarations are literal donor reuse.
-/

namespace P196.Actual196NongrowthAdjacency.TenThirteenEightReturnObstruction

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

private theorem ng_zero_one_six
    (x a b : Nat) (h : NgCell x 0 1 6 a b) :
    x = 13 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  exact ⟨by omega,by omega,by omega⟩

private theorem growing_ten_thirteen_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 10) (h1 : nextColumns p L 1 = 13) :
    False := by
  have hh := growing_head p L 10 ha hg h0
  rcases hh with ⟨hx0,hl1b,hh1b,he0,ht0⟩
  have hp0 : p 0 = 9 := by omega
  have hl1 : carry p 1 = 0 := by omega
  have hh1 : carry p (L-1) = 1 := by omega
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  simp only [Nat.reduceSub,hp0,hl1,hh1,Nat.add_zero,
    Nat.reduceAdd,Nat.reduceMod,h1] at he1
  have hmod := Nat.mod_lt (p 1) (by decide : 0 < 10)
  omega

private theorem five_six_second_scalar
    (x a b : Nat) (_hx : x ≤ 18) (_ha : a ≤ 1) (_hb : b ≤ 1)
    (_ht : a = (x+b)/10)
    (_he : 6 = (x+1)%10+(14+a)%10) :
    x = 1+9*a := by omega

private theorem growing_five_six_high_third_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 5) (h1 : nextColumns p L 1 = 6)
    (h2 : 12 ≤ nextColumns p L 2) :
    False := by
  obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 5 (by decide) (by decide)
    (growing_head p L 5 ha hg h0)
  let a := carry p (L-1)
  let b := carry p (L-2)
  have hab : a ≤ 1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hbb : b ≤ 1 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hx1 := ha.2.2.1 1 (by omega)
  have hback := high_transition p L 1 ha (by omega)
  change a = (p 1+b)/10 at hback
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 = (p 1+carry p 1)%10+(p 0+a)%10 at he1
  rw [h1,hp0,hl1] at he1
  have hp1 := five_six_second_scalar (p 1) a b hx1 hab hbb hback he1
  have hl2 : carry p 2 = a := by
    change (p 1+carry p 1)/10 = a
    rw [hp1,hl1]
    omega
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 = (p 2+carry p 2)%10+(p 1+b)%10 at he2
  rw [hp1,hl2] at he2
  have hmod := Nat.mod_lt (p 2+a) (by decide : 0 < 10)
  have hright : (1+9*a+b)%10 ≤ 2 := by omega
  omega

private theorem growing_two_thirteen_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 2) (h1 : nextColumns p L 1 = 13) :
    False := by
  obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 2 (by decide) (by decide)
    (growing_head p L 2 ha hg h0)
  have hh1b := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  simp only [Nat.reduceSub,hp0,hl1,Nat.reduceAdd,h1] at he1
  have hmod := Nat.mod_lt (p 1+1) (by decide : 0 < 10)
  have hright : (11+carry p (L-1))%10 ≤ 2 := by omega
  omega

private theorem one_six_second_scalar
    (x a b : Nat) (hx : x ≤ 18) (_ha : a ≤ 1) (hb : b ≤ 1)
    (hback : a = (x+b)/10)
    (hemit : 6 = (x+1)%10+(10+a)%10) :
    x = 5+9*a := by
  omega

private theorem ng_zero_one_eight
    (x a b : Nat) (h : NgCell x 0 1 8 a b) :
    x = 14 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨hx,ha,hb,hl,hh,he⟩
  have hxv : x = 14 := by omega
  subst x
  have hav : a = 1 := by
    simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv] using hl
  exact ⟨rfl,hav,by omega⟩

private theorem ng_one_zero_fourteen
    (x a b : Nat) (h : NgCell x 1 0 14 a b) :
    x = 6 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨hx,ha,hb,hl,hh,he⟩
  have hxv : x = 6 := by omega
  subst x
  have hav : a = 0 := by
    simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv] using hl
  exact ⟨rfl,hav,by omega⟩

private theorem ng_one_zero_one_or_ten
    (x c a b : Nat) (hc : c ≤ 1)
    (h : NgCell x 1 0 (1+9*c) a b) :
    x = 4*c ∧ a = 0 ∧ b = c := by
  rcases h with ⟨hx,ha,hb,hl,hh,he⟩
  have hcases : c = 0 ∨ c = 1 := by omega
  rcases hcases with rfl | rfl
  · have hxv : x = 0 := by omega
    subst x
    have hav : a = 0 := by
      simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv] using hl
    exact ⟨rfl,hav,by omega⟩
  · have hxv : x = 4 := by omega
    subst x
    have hav : a = 0 := by
      simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv] using hl
    exact ⟨rfl,hav,by omega⟩

private theorem ng_zero_one_zero_or_four
    (x c a b : Nat) (hc : c ≤ 1)
    (h : NgCell x 0 1 (4*c) a b) :
    x = 10+2*c ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨hx,ha,hb,hl,hh,he⟩
  have hcases : c = 0 ∨ c = 1 := by omega
  rcases hcases with rfl | rfl
  · have hxv : x = 10 := by omega
    subst x
    have hav : a = 1 := by
      simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv] using hl
    exact ⟨rfl,hav,by omega⟩
  · have hxv : x = 12 := by omega
    subst x
    have hav : a = 1 := by
      simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv] using hl
    exact ⟨rfl,hav,by omega⟩

private theorem ng_one_zero_ten_or_twelve
    (x c a b : Nat) (hc : c ≤ 1)
    (h : NgCell x 1 0 (10+2*c) a b) :
    x = 4+c ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨hx,ha,hb,hl,hh,he⟩
  have hcases : c = 0 ∨ c = 1 := by omega
  rcases hcases with rfl | rfl
  · have hxv : x = 4 := by omega
    subst x
    have hav : a = 0 := by
      simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv] using hl
    exact ⟨rfl,hav,by omega⟩
  · have hxv : x = 5 := by omega
    subst x
    have hav : a = 0 := by
      simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv] using hl
    exact ⟨rfl,hav,by omega⟩

private theorem one_six_thirteen_third_scalar
    (x a b c : Nat) (_hx : x ≤ 18)
    (_ha : a ≤ 1) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (_hback : b = (x+c)/10)
    (_hemit : 13 = (x+a)%10+(5+9*a+b)%10) :
    x = 8+9*b := by omega

private theorem incoming_ten_thirteen_eight_one_or_ten_profile
    (p : Nat → Nat) (L c : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (hc : c ≤ 1)
    (h0 : nextColumns p L 0 = 10) (h1 : nextColumns p L 1 = 13)
    (h2 : nextColumns p L 2 = 8) (h3 : nextColumns p L 3 = 1+9*c) :
    carry p L = 0 ∧
      [p 0,p 1,p 2,p 3] = [5,6,14,4*c] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,0,0,1,0] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] =
        [0,0,1,0,c] := by
  have hng : carry p L = 0 := by
    by_cases hnot : carry p L = 0
    · exact hnot
    apply False.elim
    have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    exact growing_ten_thirteen_impossible p L ha _hL hg h0 h1
  have hh0 : carry p (L-0) = 0 := by
    simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 10 _ _
    (ng_cell p L 0 0 0 10 ha (by omega) hng rfl hh0 h0)
  have hh1' : carry p (L-1) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_zero _ 13 _ _
    (ng_cell p L 1 0 0 13 ha (by omega) hng hl1 hh1' h1)
  have hh2' : carry p (L-2) = 1 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh2
  obtain ⟨hp2,hl3,hh3⟩ := ng_zero_one_eight _ _ _
    (ng_cell p L 2 0 1 8 ha (by omega) hng hl2 hh2' h2)
  have hh3' : carry p (L-3) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh3
  have hcell3 := ng_cell p L 3 1 0 (1+9*c)
    ha (by omega) hng hl3 hh3' h3
  change NgCell (p 3) 1 0 (1+9*c) (carry p 4) (carry p (L-4)) at hcell3
  obtain ⟨hp3,hl4,hh4⟩ := ng_one_zero_one_or_ten (p 3) c
    (carry p 4) (carry p (L-4)) hc hcell3
  refine ⟨hng,?_,?_,?_⟩
  · simp only [hp0,hp1,hp2,hp3,Nat.reduceDiv]
  · simp only [show carry p 0 = 0 from rfl,hl1,hl2,hl3,hl4,Nat.reduceAdd]
  · simp only [hng,hh1',hh2',hh3',hh4]

private theorem incoming_five_six_fourteen_zero_or_four_profile
    (p : Nat → Nat) (L c : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (hc : c ≤ 1)
    (h0 : nextColumns p L 0 = 5) (h1 : nextColumns p L 1 = 6)
    (h2 : nextColumns p L 2 = 14) (h3 : nextColumns p L 3 = 4*c) :
    carry p L = 0 ∧
      [p 0,p 1,p 2,p 3] = [2,13,6,10+2*c] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,0,1,0,1] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] =
        [0,1,0,1,0] := by
  have hng : carry p L = 0 := by
    by_cases hnot : carry p L = 0
    · exact hnot
    apply False.elim
    have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    exact growing_five_six_high_third_impossible p L ha _hL hg h0 h1 (by omega)
  have hh0 : carry p (L-0) = 0 := by
    simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 5 _ _
    (ng_cell p L 0 0 0 5 ha (by omega) hng rfl hh0 h0)
  have hh1' : carry p (L-1) = 1 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_one_six _ _ _
    (ng_cell p L 1 0 1 6 ha (by omega) hng hl1 hh1' h1)
  have hh2' : carry p (L-2) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh2
  obtain ⟨hp2,hl3,hh3⟩ := ng_one_zero_fourteen _ _ _
    (ng_cell p L 2 1 0 14 ha (by omega) hng hl2 hh2' h2)
  have hh3' : carry p (L-3) = 1 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh3
  have hcell3 := ng_cell p L 3 0 1 (4*c)
    ha (by omega) hng hl3 hh3' h3
  change NgCell (p 3) 0 1 (4*c) (carry p 4) (carry p (L-4)) at hcell3
  obtain ⟨hp3,hl4,hh4⟩ := ng_zero_one_zero_or_four (p 3) c
    (carry p 4) (carry p (L-4)) hc hcell3
  refine ⟨hng,?_,?_,?_⟩
  · simp only [hp0,hp1,hp2,hp3,Nat.reduceDiv]
  · simp only [show carry p 0 = 0 from rfl,hl1,hl2,hl3,hl4,Nat.reduceAdd]
  · simp only [hng,hh1',hh2',hh3',hh4]

private theorem incoming_two_thirteen_six_ten_or_twelve_profile
    (p : Nat → Nat) (L c : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (hc : c ≤ 1)
    (h0 : nextColumns p L 0 = 2) (h1 : nextColumns p L 1 = 13)
    (h2 : nextColumns p L 2 = 6) (h3 : nextColumns p L 3 = 10+2*c) :
    carry p L = 0 ∧
      [p 0,p 1,p 2,p 3] = [1,6,13,4+c] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,0,0,1,0] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] =
        [0,0,1,0,1] := by
  have hng : carry p L = 0 := by
    by_cases hnot : carry p L = 0
    · exact hnot
    apply False.elim
    have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    exact growing_two_thirteen_impossible p L ha _hL hg h0 h1
  have hh0 : carry p (L-0) = 0 := by
    simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 2 _ _
    (ng_cell p L 0 0 0 2 ha (by omega) hng rfl hh0 h0)
  have hh1' : carry p (L-1) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_zero _ 13 _ _
    (ng_cell p L 1 0 0 13 ha (by omega) hng hl1 hh1' h1)
  have hh2' : carry p (L-2) = 1 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh2
  obtain ⟨hp2,hl3,hh3⟩ := ng_zero_one_six _ _ _
    (ng_cell p L 2 0 1 6 ha (by omega) hng hl2 hh2' h2)
  have hh3' : carry p (L-3) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh3
  have hcell3 := ng_cell p L 3 1 0 (10+2*c)
    ha (by omega) hng hl3 hh3' h3
  change NgCell (p 3) 1 0 (10+2*c) (carry p 4) (carry p (L-4)) at hcell3
  obtain ⟨hp3,hl4,hh4⟩ := ng_one_zero_ten_or_twelve (p 3) c
    (carry p 4) (carry p (L-4)) hc hcell3
  refine ⟨hng,?_,?_,?_⟩
  · simp only [hp0,hp1,hp2,hp3,Nat.reduceDiv]
  · simp only [show carry p 0 = 0 from rfl,hl1,hl2,hl3,hl4,Nat.reduceAdd]
  · simp only [hng,hh1',hh2',hh3',hh4]

theorem admissible_one_six_thirteen_fourth_ge_seven
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 1) (h1 : nextColumns p L 1 = 6)
    (h2 : nextColumns p L 2 = 13) :
    7 ≤ nextColumns p L 3 := by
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
  have hab : a ≤ 1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hbb : b ≤ 1 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hcb : c ≤ 1 := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have hx1 := ha.2.2.1 1 (by omega)
  have hx2 := ha.2.2.1 2 (by omega)
  have hback1 := high_transition p L 1 ha (by omega)
  change a = (p 1+b)/10 at hback1
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 = (p 1+carry p 1)%10+(p 0+a)%10 at he1
  rw [h1,hp0,hl1] at he1
  have hp1 := one_six_second_scalar (p 1) a b hx1 hab hbb hback1 he1
  have hl2 : carry p 2 = a := by
    change (p 1+carry p 1)/10 = a
    rw [hp1,hl1]
    omega
  have hback2 := high_transition p L 2 ha (by omega)
  change b = (p 2+c)/10 at hback2
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 = (p 2+carry p 2)%10+(p 1+b)%10 at he2
  rw [h2,hp1,hl2] at he2
  have hp2 := one_six_thirteen_third_scalar (p 2) a b c hx2 hab hbb hcb hback2 he2
  have hl3 : carry p 3 = b := by
    change (p 2+carry p 2)/10 = b
    rw [hp2,hl2]
    omega
  have he3 := growing_emission p L 3 ha (by decide) (by omega) hg
  change nextColumns p L 3 = (p 3+carry p 3)%10+(p 2+c)%10 at he3
  rw [hp2,hl3] at he3
  have hright : 7 ≤ (8+9*b+c)%10 := by omega
  omega

theorem actual196_one_six_thirteen_fourth_ge_seven
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 1) (h1 : columnSum d W 1 = 6)
    (h2 : columnSum d W 2 = 13) :
    7 ≤ columnSum d W 3 := by
  obtain ⟨p,L,hcanP,ha,hL,hnext,hjoin⟩ :=
    actual_predecessor k W d (actual_positive_clock k W d hcanon hW) hcanon hW
  have hbound := admissible_one_six_thirteen_fourth_ge_seven (columnSum p L) L ha hL
    ((hjoin 0 (by omega)).trans h0) ((hjoin 1 (by omega)).trans h1)
    ((hjoin 2 (by omega)).trans h2)
  rw [hjoin 3 (by omega)] at hbound
  exact hbound

theorem actual196_ten_thirteen_eight_one_or_ten_impossible
    (k W c : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W) (hc : c ≤ 1)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 13)
    (h2 : columnSum d W 2 = 8) (h3 : columnSum d W 3 = 1+9*c) :
    False := by
  have hk : 0 < k := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hcanP,haP,hL,hnextP,hjoinP⟩ :=
    actual_predecessor k W d hk hcanon hW
  obtain ⟨hngP,hpreP,hlowP,hhighP⟩ :=
    incoming_ten_thirteen_eight_one_or_ten_profile (columnSum p L) L c haP hL hc
      ((hjoinP 0 (by omega)).trans h0) ((hjoinP 1 (by omega)).trans h1)
      ((hjoinP 2 (by omega)).trans h2) ((hjoinP 3 (by omega)).trans h3)
  have hLW : L = W := by
    simpa only [nextWidth,if_pos hngP] using hnextP
  subst L
  have hp := hpreP
  simp only [List.cons.injEq,and_true] at hp
  have hkP : 0 < k-1 := actual_positive_clock (k-1) W p hcanP hW
  obtain ⟨q,M,hcanQ,haQ,hM,hnextQ,hjoinQ⟩ :=
    actual_predecessor (k-1) W p hkP hcanP hW
  obtain ⟨hngQ,hpreQ,hlowQ,hhighQ⟩ :=
    incoming_five_six_fourteen_zero_or_four_profile (columnSum q M) M c haQ hM hc
      ((hjoinQ 0 (by omega)).trans hp.1) ((hjoinQ 1 (by omega)).trans hp.2.1)
      ((hjoinQ 2 (by omega)).trans hp.2.2.1) ((hjoinQ 3 (by omega)).trans hp.2.2.2)
  have hMW : M = W := by
    simpa only [nextWidth,if_pos hngQ] using hnextQ
  subst M
  have hq := hpreQ
  simp only [List.cons.injEq,and_true] at hq
  have hkQ : 0 < (k-1)-1 := actual_positive_clock ((k-1)-1) W q hcanQ hW
  obtain ⟨r,N,hcanR,haR,hN,hnextR,hjoinR⟩ :=
    actual_predecessor ((k-1)-1) W q hkQ hcanQ hW
  obtain ⟨hngR,hpreR,hlowR,hhighR⟩ :=
    incoming_two_thirteen_six_ten_or_twelve_profile (columnSum r N) N c haR hN hc
      ((hjoinR 0 (by omega)).trans hq.1) ((hjoinR 1 (by omega)).trans hq.2.1)
      ((hjoinR 2 (by omega)).trans hq.2.2.1) ((hjoinR 3 (by omega)).trans hq.2.2.2)
  have hNW : N = W := by
    simpa only [nextWidth,if_pos hngR] using hnextR
  subst N
  have hr := hpreR
  simp only [List.cons.injEq,and_true] at hr
  have hbound := actual196_one_six_thirteen_fourth_ge_seven (((k-1)-1)-1) W r hcanR hW
    hr.1 hr.2.1 hr.2.2.1
  have hlast : columnSum r W 3 = 4+c := hr.2.2.2
  omega

theorem actual196_one_five_twelve_nine_high_second_selection
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 1) (h1 : columnSum d W 1 = 5)
    (h2 : columnSum d W 2 = 12) (h3 : columnSum d W 3 = 9) :
    8 ≤ W ∧ 0 < k ∧ (k-1) < k ∧
      ∃ p : Nat → Nat, ∃ a b c t : Nat,
        a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ t ≤ 1 ∧
        Canonical (orbit 196 (k-1)) p (W-1) ∧
        Admissible (W-1) (columnSum p (W-1)) ∧
        carry (columnSum p (W-1)) (W-1) = 1 ∧
        nextWidth (columnSum p (W-1)) (W-1) = W ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum p (W-1)) (W-1) i = columnSum d W i) ∧
        [columnSum p (W-1) 0,columnSum p (W-1) 1,
         columnSum p (W-1) 2,columnSum p (W-1) 3] =
          [10,4+9*a,8+9*b,1+9*c] ∧
        [carry (columnSum p (W-1)) 0,carry (columnSum p (W-1)) 1,
         carry (columnSum p (W-1)) 2,carry (columnSum p (W-1)) 3,
         carry (columnSum p (W-1)) 4] = [0,1,a,b,c] ∧
        [carry (columnSum p (W-1)) (W-1),carry (columnSum p (W-1)) ((W-1)-1),
         carry (columnSum p (W-1)) ((W-1)-2),carry (columnSum p (W-1)) ((W-1)-3),
         carry (columnSum p (W-1)) ((W-1)-4)] = [1,a,b,c,t] ∧ (a = 1 → b = 1) := by
  obtain ⟨hW8,hk,hstrict,p,a,b,c,t,ha,hb,hc,ht,
    hcanP,hadmP,hgP,hnextP,hjoinP,hpreP,hlowP,hhighP⟩ :=
    OneFiveTwelveNineIncoming.actual196_one_five_twelve_nine_incoming
      k W d hcanon hW h0 h1 h2 h3
  refine ⟨hW8,hk,hstrict,p,a,b,c,t,ha,hb,hc,ht,
    hcanP,hadmP,hgP,hnextP,hjoinP,hpreP,hlowP,hhighP,?_⟩
  intro ha1
  by_cases hbnot : b = 1
  · exact hbnot
  apply False.elim
  have hb0 : b = 0 := by omega
  have hp := hpreP
  simp only [List.cons.injEq,and_true] at hp
  exact actual196_ten_thirteen_eight_one_or_ten_impossible (k-1) (W-1) c p
    hcanP (by omega) hc hp.1
    (by simpa only [ha1,Nat.mul_one,Nat.reduceAdd] using hp.2.1)
    (by simpa only [hb0,Nat.mul_zero,Nat.add_zero] using hp.2.2.1)
    hp.2.2.2

end P196.Actual196NongrowthAdjacency.TenThirteenEightReturnObstruction

#print axioms P196.Actual196NongrowthAdjacency.TenThirteenEightReturnObstruction.admissible_one_six_thirteen_fourth_ge_seven
#print axioms P196.Actual196NongrowthAdjacency.TenThirteenEightReturnObstruction.actual196_one_six_thirteen_fourth_ge_seven
#print axioms P196.Actual196NongrowthAdjacency.TenThirteenEightReturnObstruction.actual196_ten_thirteen_eight_one_or_ten_impossible
#print axioms P196.Actual196NongrowthAdjacency.TenThirteenEightReturnObstruction.actual196_one_five_twelve_nine_high_second_selection
