import P196.Foundations.LychrelDigitSums
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction
import P196.Actual196NongrowthAdjacency.ZeroArmIncomingObstructions

/-!
SOURCE_ONLY_UNCOMPILED. Two forced backward chains constrain the
high-second zero-arm family. Every step uses the same actual canonical
predecessor and proves unchanged width. Growth alternatives are excluded
explicitly; boundary alternatives are retained through inequalities.
This module and its source-only obstruction dependency both require
strict native compilation and complete imported audits.
-/

namespace P196.Actual196NongrowthAdjacency.ZeroArmHighSecondChainObstruction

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

private theorem ng_zero_one_five
    (x a b : Nat) (h : NgCell x 0 1 5 a b) :
    x = 12 ∧ a = 1 ∧ b = 1 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  exact ⟨by omega,by omega,by omega⟩

private theorem ng_one_one_eleven
    (x a b : Nat) (h : NgCell x 1 1 11 a b) :
    x = 15 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  exact ⟨by omega,by omega,by omega⟩

private theorem ng_zero_one_six
    (x a b : Nat) (h : NgCell x 0 1 6 a b) :
    x = 13 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  exact ⟨by omega,by omega,by omega⟩

private theorem ng_one_zero_twelve
    (x a b : Nat) (h : NgCell x 1 0 12 a b) :
    x = 5 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  exact ⟨by omega,by omega,by omega⟩

private theorem ng_zero_one_fifteen
    (x a b : Nat) (h : NgCell x 0 1 15 a b) :
    x = 17 ∧ a = 1 ∧ b = 1 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  exact ⟨by omega,by omega,by omega⟩

private theorem ng_one_one_seventeen
    (x a b : Nat) (h : NgCell x 1 1 17 a b) :
    x = 18 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  exact ⟨by omega,by omega,by omega⟩

private theorem ng_zero_one_fourteen
    (x a b : Nat) (h : NgCell x 0 1 14 a b) :
    x = 17 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  exact ⟨by omega,by omega,by omega⟩

private theorem ng_one_zero_seventeen
    (x a b : Nat) (h : NgCell x 1 0 17 a b) :
    x = 8 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  exact ⟨by omega,by omega,by omega⟩

private theorem ng_zero_one_eight
    (x a b : Nat) (h : NgCell x 0 1 8 a b) :
    x = 14 ∧ a = 1 ∧ b = 0 := by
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

private theorem growing_five_six_twelve_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 5) (h1 : nextColumns p L 1 = 6)
    (h2 : nextColumns p L 2 = 12) :
    False := by
  exact growing_five_six_high_third_impossible p L ha _hL hg h0 h1 (by omega)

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

private theorem incoming_ten_thirteen_five_eleven
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 10) (h1 : nextColumns p L 1 = 13)
    (h2 : nextColumns p L 2 = 5) (h3 : nextColumns p L 3 = 11) :
    carry p L = 0 ∧ p 0 = 5 ∧ p 1 = 6 ∧ p 2 = 12 ∧ p 3 = 15 := by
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
  obtain ⟨hp2,hl3,hh3⟩ := ng_zero_one_five _ _ _
    (ng_cell p L 2 0 1 5 ha (by omega) hng hl2 hh2' h2)
  have hh3' : carry p (L-3) = 1 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh3
  obtain ⟨hp3,hl4,hh4⟩ := ng_one_one_eleven _ _ _
    (ng_cell p L 3 1 1 11 ha (by omega) hng hl3 hh3' h3)
  exact ⟨hng,
    by simpa only [Nat.reduceDiv] using hp0,
    by simpa only [Nat.reduceDiv] using hp1,
    hp2,hp3⟩

private theorem incoming_five_six_twelve_fifteen
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 5) (h1 : nextColumns p L 1 = 6)
    (h2 : nextColumns p L 2 = 12) (h3 : nextColumns p L 3 = 15) :
    carry p L = 0 ∧ p 0 = 2 ∧ p 1 = 13 ∧ p 2 = 5 ∧ p 3 = 17 := by
  have hng : carry p L = 0 := by
    by_cases hnot : carry p L = 0
    · exact hnot
    apply False.elim
    have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    exact growing_five_six_twelve_impossible p L ha _hL hg h0 h1 h2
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
  obtain ⟨hp2,hl3,hh3⟩ := ng_one_zero_twelve _ _ _
    (ng_cell p L 2 1 0 12 ha (by omega) hng hl2 hh2' h2)
  have hh3' : carry p (L-3) = 1 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh3
  obtain ⟨hp3,hl4,hh4⟩ := ng_zero_one_fifteen _ _ _
    (ng_cell p L 3 0 1 15 ha (by omega) hng hl3 hh3' h3)
  exact ⟨hng,
    by simpa only [Nat.reduceDiv] using hp0,
    by simpa only [Nat.reduceDiv] using hp1,
    hp2,hp3⟩

private theorem incoming_two_thirteen_five_seventeen
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 2) (h1 : nextColumns p L 1 = 13)
    (h2 : nextColumns p L 2 = 5) (h3 : nextColumns p L 3 = 17) :
    carry p L = 0 ∧ p 0 = 1 ∧ p 1 = 6 ∧ p 2 = 12 ∧ p 3 = 18 := by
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
  obtain ⟨hp2,hl3,hh3⟩ := ng_zero_one_five _ _ _
    (ng_cell p L 2 0 1 5 ha (by omega) hng hl2 hh2' h2)
  have hh3' : carry p (L-3) = 1 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh3
  obtain ⟨hp3,hl4,hh4⟩ := ng_one_one_seventeen _ _ _
    (ng_cell p L 3 1 1 17 ha (by omega) hng hl3 hh3' h3)
  exact ⟨hng,
    by simpa only [Nat.reduceDiv] using hp0,
    by simpa only [Nat.reduceDiv] using hp1,
    hp2,hp3⟩

private theorem one_six_second_scalar
    (x a b : Nat) (_hx : x ≤ 18) (_ha : a ≤ 1) (_hb : b ≤ 1)
    (_ht : a = (x+b)/10)
    (_he : 6 = (x+1)%10 + (10+a)%10) :
    x = 5+9*a := by omega

private theorem one_six_fourteen_reflected_remainder
    (x a b c : Nat) (_hx : x ≤ 18)
    (_ha : a ≤ 1) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (_ht : b = (x+c)/10)
    (_he : 14 = (x+a)%10+(5+9*a+b)%10) :
    8 ≤ (x+c)%10 := by
  have haCases : a = 0 ∨ a = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases haCases with rfl | rfl <;>
    rcases hbCases with rfl | rfl <;>
      rcases hcCases with rfl | rfl <;> omega

private theorem incoming_one_six_fourteen_fourth_ge_eight
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 1) (h1 : nextColumns p L 1 = 6)
    (h2 : nextColumns p L 2 = 14) :
    8 ≤ nextColumns p L 3 := by
  have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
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
  have hright := one_six_fourteen_reflected_remainder
    (p 2) a b c hx2 hab hbb hcb hback2 he2
  have he3 := growing_emission p L 3 ha (by decide) (by omega) hg
  change nextColumns p L 3 = (p 3+carry p 3)%10+(p 2+c)%10 at he3
  omega

private theorem incoming_ten_thirteen_fourteen_bound
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 10) (h1 : nextColumns p L 1 = 13)
    (h2 : nextColumns p L 2 = 14) :
    carry p L = 0 ∧ p 0 = 5 ∧ p 1 = 6 ∧ p 2 = 17 ∧ p 3 ≤ 9 := by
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
  obtain ⟨hp2,hl3,hh3⟩ := ng_zero_one_fourteen _ _ _
    (ng_cell p L 2 0 1 14 ha (by omega) hng hl2 hh2' h2)
  have hh3' : carry p (L-3) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh3
  have hp3 : p 3 ≤ 9 := by
    have ht3 := high_transition p L 3 ha (by omega)
    rw [hh3'] at ht3
    omega
  exact ⟨hng,
    by simpa only [Nat.reduceDiv] using hp0,
    by simpa only [Nat.reduceDiv] using hp1,
    hp2,hp3⟩

private theorem incoming_five_six_seventeen_bound
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 5) (h1 : nextColumns p L 1 = 6)
    (h2 : nextColumns p L 2 = 17)
    (h3 : nextColumns p L 3 ≤ 9) :
    carry p L = 0 ∧ p 0 = 2 ∧ p 1 = 13 ∧ p 2 = 8 ∧ p 3 ≤ 4 := by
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
  obtain ⟨hp2,hl3,hh3⟩ := ng_one_zero_seventeen _ _ _
    (ng_cell p L 2 1 0 17 ha (by omega) hng hl2 hh2' h2)
  have hh3' : carry p (L-3) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh3
  have hp3 : p 3 ≤ 4 := by
    obtain ⟨hcol,_,_⟩ := ng_zero_zero _ (nextColumns p L 3) _ _
      (ng_cell p L 3 0 0 (nextColumns p L 3) ha (by omega) hng hl3 hh3' rfl)
    omega
  exact ⟨hng,
    by simpa only [Nat.reduceDiv] using hp0,
    by simpa only [Nat.reduceDiv] using hp1,
    hp2,hp3⟩

private theorem incoming_two_thirteen_eight_bound
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 2) (h1 : nextColumns p L 1 = 13)
    (h2 : nextColumns p L 2 = 8)
    (h3 : nextColumns p L 3 ≤ 4) :
    carry p L = 0 ∧ p 0 = 1 ∧ p 1 = 6 ∧ p 2 = 14 ∧ p 3 ≤ 1 := by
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
  obtain ⟨hp2,hl3,hh3⟩ := ng_zero_one_eight _ _ _
    (ng_cell p L 2 0 1 8 ha (by omega) hng hl2 hh2' h2)
  have hh3' : carry p (L-3) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh3
  have hp3 : p 3 ≤ 1 := by
    have hcell := ng_cell p L 3 1 0 (nextColumns p L 3) ha
      (by omega) hng hl3 hh3' rfl
    rcases hcell with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
    omega
  exact ⟨hng,
    by simpa only [Nat.reduceDiv] using hp0,
    by simpa only [Nat.reduceDiv] using hp1,
    hp2,hp3⟩

/-- Three forced same-width predecessor rows contradict the [1,6,12] bound. -/
theorem actual196_ten_thirteen_five_eleven_impossible
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 13)
    (h2 : columnSum d W 2 = 5) (h3 : columnSum d W 3 = 11) :
    False := by
  obtain ⟨p,L,hp,ha,hL,hnext,hjoin⟩ := actual_predecessor
    k W d (actual_positive_clock k W d hcanon hW) hcanon hW
  obtain ⟨hng,hp0,hp1,hp2,hp3⟩ := incoming_ten_thirteen_five_eleven
    (columnSum p L) L ha hL
      ((hjoin 0 (by omega)).trans h0) ((hjoin 1 (by omega)).trans h1)
      ((hjoin 2 (by omega)).trans h2) ((hjoin 3 (by omega)).trans h3)
  have hLW : L = W := by
    simpa only [nextWidth,if_pos hng] using hnext
  subst L
  obtain ⟨q,M,hq,hqa,hM,hqnext,hqjoin⟩ := actual_predecessor
    (k-1) W p (actual_positive_clock (k-1) W p hp hW) hp hW
  obtain ⟨hqng,hq0,hq1,hq2,hq3⟩ := incoming_five_six_twelve_fifteen
    (columnSum q M) M hqa hM
      ((hqjoin 0 (by omega)).trans hp0) ((hqjoin 1 (by omega)).trans hp1)
      ((hqjoin 2 (by omega)).trans hp2) ((hqjoin 3 (by omega)).trans hp3)
  have hMW : M = W := by
    simpa only [nextWidth,if_pos hqng] using hqnext
  subst M
  obtain ⟨r,N,hr,hra,hN,hrnext,hrjoin⟩ := actual_predecessor
    ((k-1)-1) W q (actual_positive_clock ((k-1)-1) W q hq hW) hq hW
  obtain ⟨hrng,hr0,hr1,hr2,hr3⟩ := incoming_two_thirteen_five_seventeen
    (columnSum r N) N hra hN
      ((hrjoin 0 (by omega)).trans hq0) ((hrjoin 1 (by omega)).trans hq1)
      ((hrjoin 2 (by omega)).trans hq2) ((hrjoin 3 (by omega)).trans hq3)
  have hNW : N = W := by
    simpa only [nextWidth,if_pos hrng] using hrnext
  subst N
  have hbound := ZeroArmIncomingObstructions.actual196_one_six_twelve_fourth_le_seventeen
    (((k-1)-1)-1) W r hr hW hr0 hr1 hr2
  omega

/-- The j=1 high-second zero-arm exterior must retain c≤b. -/
theorem actual196_ten_thirteen_j_one_selector
    (k W b c : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (hb : b ≤ 1) (hc : c ≤ 1)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 13)
    (h2 : columnSum d W 2 = 5+9*b) (h3 : columnSum d W 3 = 2+9*c) :
    c ≤ b := by
  by_cases hnot : c ≤ b
  · exact hnot
  apply False.elim
  have hb0 : b = 0 := by omega
  have hc1 : c = 1 := by omega
  exact actual196_ten_thirteen_five_eleven_impossible k W d hcanon hW h0 h1
    (by simpa only [hb0,Nat.mul_zero,Nat.add_zero] using h2)
    (by simpa only [hc1,Nat.mul_one,Nat.reduceAdd] using h3)

/-- Every actual [1,6,14] prefix has fourth column at least8. -/
theorem actual196_one_six_fourteen_fourth_ge_eight
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 1) (h1 : columnSum d W 1 = 6)
    (h2 : columnSum d W 2 = 14) :
    8 ≤ columnSum d W 3 := by
  obtain ⟨p,L,hp,ha,hL,hnext,hjoin⟩ := actual_predecessor
    k W d (actual_positive_clock k W d hcanon hW) hcanon hW
  have hbound := incoming_one_six_fourteen_fourth_ge_eight (columnSum p L) L ha hL
    ((hjoin 0 (by omega)).trans h0) ((hjoin 1 (by omega)).trans h1)
    ((hjoin 2 (by omega)).trans h2)
  rw [hjoin 3 (by omega)] at hbound
  exact hbound

/-- Actual [10,13,14] is impossible, with no restriction on its fourth column. -/
theorem actual196_ten_thirteen_fourteen_impossible
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 13)
    (h2 : columnSum d W 2 = 14) :
    False := by
  obtain ⟨p,L,hp,ha,hL,hnext,hjoin⟩ := actual_predecessor
    k W d (actual_positive_clock k W d hcanon hW) hcanon hW
  obtain ⟨hng,hp0,hp1,hp2,hp3⟩ := incoming_ten_thirteen_fourteen_bound
    (columnSum p L) L ha hL
      ((hjoin 0 (by omega)).trans h0) ((hjoin 1 (by omega)).trans h1)
      ((hjoin 2 (by omega)).trans h2)
  have hLW : L = W := by
    simpa only [nextWidth,if_pos hng] using hnext
  subst L
  obtain ⟨q,M,hq,hqa,hM,hMnext,hqjoin⟩ := actual_predecessor
    (k-1) W p (actual_positive_clock (k-1) W p hp hW) hp hW
  have hqOut3 : nextColumns (columnSum q M) M 3 ≤ 9 := by
    rw [hqjoin 3 (by omega)]
    exact hp3
  obtain ⟨hqng,hq0,hq1,hq2,hq3⟩ := incoming_five_six_seventeen_bound
    (columnSum q M) M hqa hM
      ((hqjoin 0 (by omega)).trans hp0) ((hqjoin 1 (by omega)).trans hp1)
      ((hqjoin 2 (by omega)).trans hp2) hqOut3
  have hMW : M = W := by
    simpa only [nextWidth,if_pos hqng] using hMnext
  subst M
  obtain ⟨r,N,hr,hra,hN,hrnext,hrjoin⟩ := actual_predecessor
    ((k-1)-1) W q (actual_positive_clock ((k-1)-1) W q hq hW) hq hW
  have hrOut3 : nextColumns (columnSum r N) N 3 ≤ 4 := by
    rw [hrjoin 3 (by omega)]
    exact hq3
  obtain ⟨hrng,hr0,hr1,hr2,hr3⟩ := incoming_two_thirteen_eight_bound
    (columnSum r N) N hra hN
      ((hrjoin 0 (by omega)).trans hq0) ((hrjoin 1 (by omega)).trans hq1)
      ((hrjoin 2 (by omega)).trans hq2) hrOut3
  have hNW : N = W := by
    simpa only [nextWidth,if_pos hrng] using hrnext
  subst N
  have hbound := actual196_one_six_fourteen_fourth_ge_eight
    (((k-1)-1)-1) W r hr hW hr0 hr1 hr2
  omega

/-- The high-second correlated zero-arm family has both remaining bits zero. -/
theorem actual196_ten_thirteen_correlated_bits_zero
    (k W j b c : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (hj : j ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hzero : j = 0 → c ≤ b)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 13)
    (h2 : columnSum d W 2 = 5+9*b) (h3 : columnSum d W 3 = 2*j+9*c) :
    b = 0 ∧ c = 0 := by
  have hb0 : b = 0 := by
    by_cases hnot : b = 0
    · exact hnot
    apply False.elim
    have hb1 : b = 1 := by omega
    exact actual196_ten_thirteen_fourteen_impossible k W d hcanon hW h0 h1
      (by simpa only [hb1,Nat.mul_one,Nat.reduceAdd] using h2)
  have hc0 : c = 0 := by
    by_cases hj0 : j = 0
    · have hcb := hzero hj0
      omega
    · have hj1 : j = 1 := by omega
      have hcb := actual196_ten_thirteen_j_one_selector k W b c d
        hcanon hW hb hc h0 h1 h2
          (by simpa only [hj1,Nat.mul_one] using h3)
      omega
  exact ⟨hb0,hc0⟩

end P196.Actual196NongrowthAdjacency.ZeroArmHighSecondChainObstruction

#print axioms P196.Actual196NongrowthAdjacency.ZeroArmHighSecondChainObstruction.actual196_ten_thirteen_five_eleven_impossible
#print axioms P196.Actual196NongrowthAdjacency.ZeroArmHighSecondChainObstruction.actual196_ten_thirteen_j_one_selector
#print axioms P196.Actual196NongrowthAdjacency.ZeroArmHighSecondChainObstruction.actual196_one_six_fourteen_fourth_ge_eight
#print axioms P196.Actual196NongrowthAdjacency.ZeroArmHighSecondChainObstruction.actual196_ten_thirteen_fourteen_impossible
#print axioms P196.Actual196NongrowthAdjacency.ZeroArmHighSecondChainObstruction.actual196_ten_thirteen_correlated_bits_zero
