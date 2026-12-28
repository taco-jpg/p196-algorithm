import P196.Foundations.LychrelDigitSums
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction
import P196.Actual196NongrowthAdjacency.TwoFourteenFourteenSmallFourthIncoming

/-!
A source-only continuation of the actual [2,14,14] small-fourth branch.
The actual [9,16,3,6] prefix is excluded by three forced nongrowing
predecessors [4,18,1,3], [2,9,0,11], [1,4,10,5], followed by an impossible
incoming step. The complete parent history is retained, with v=0 forcing h=1.
No orbit occurrence or global first-palindrome exclusion is asserted.

Initial utilities are copied literally from source91a315 of the pending
TwoFourteenFourteenSmallFourthIncoming. They apply accepted Foundation and
PrefixObstruction theorems directly. Native verification is pending.
-/

namespace P196.Actual196NongrowthAdjacency.TwoFourteenFourteenZeroBranchFourthSelection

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

private theorem ng_zero_one_sixteen
    (x a b : Nat) (hn : NgCell x 0 1 16 a b) :
    x = 18 ∧ a = 1 ∧ b = 0 := by
  rcases hn with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_one_zero_three
    (x a b : Nat) (hn : NgCell x 1 0 3 a b) :
    x = 1 ∧ a = 0 ∧ b = 0 := by
  rcases hn with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_zero_one_zero
    (x a b : Nat) (hn : NgCell x 0 1 0 a b) :
    x = 10 ∧ a = 1 ∧ b = 0 := by
  rcases hn with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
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


private theorem growing_plus_seven_second_scalar
    (x y a b : Nat) (_hy0 : 1 ≤ y) (_hy9 : y ≤ 9)
    (hx : x ≤ 18) (_ha : a ≤ 1) (hb : b ≤ 1)
    (hback : a = (x+b)/10)
    (hemit : y+7 = (x+1)%10+(y+9+a)%10) :
    x = 7+9*a := by
  omega

private theorem growing_plus_seven_third_ge_six
    (p : Nat → Nat) (L y : Nat)
    (ha : Admissible L p) (_hL : 3 ≤ L)
    (hy0 : 1 ≤ y) (hy9 : y ≤ 9) (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = y)
    (h1 : nextColumns p L 1 = y+7) :
    6 ≤ nextColumns p L 2 := by
  obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ y hy0 hy9
    (growing_head p L y ha hg h0)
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
  have hp1 := growing_plus_seven_second_scalar
    (p 1) y a b hy0 hy9 hx1 hab hbb hback he1
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 = (p 2+carry p 2)%10+(p 1+b)%10 at he2
  rw [hp1] at he2
  omega

private theorem incoming_nine_sixteen_three_six
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 9)
    (h1 : nextColumns p L 1 = 16)
    (h2 : nextColumns p L 2 = 3)
    (h3 : nextColumns p L 3 = 6) :
    carry p L = 0 ∧ p 0 = 4 ∧ p 1 = 18 ∧ p 2 = 1 ∧ p 3 = 3 := by
  by_cases hng : carry p L = 0
  · have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
    obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 9 _ _
      (ng_cell p L 0 0 0 9 ha (by omega) hng rfl hh0 h0)
    have hh1' : carry p (L-1) = 1 := by
      simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1
    have hc1 := ng_cell p L 1 0 1 16 ha (by omega) hng hl1 hh1' h1
    have hfirst : p 1 = 18 ∧ carry p 2 = 1 ∧ carry p (L-2) = 0 :=
      ng_zero_one_sixteen _ _ _ hc1
    obtain ⟨hp1,hl2,hh2⟩ := hfirst
    have hc2 := ng_cell p L 2 1 0 3 ha (by omega) hng hl2 hh2 h2
    have hsecond : p 2 = 1 ∧ carry p 3 = 0 ∧ carry p (L-3) = 0 :=
      ng_one_zero_three _ _ _ hc2
    obtain ⟨hp2,hl3,hh3⟩ := hsecond
    obtain ⟨hp3,_hl4,_hh4⟩ := ng_zero_zero _ 6 _ _
      (ng_cell p L 3 0 0 6 ha (by omega) hng hl3 hh3 h3)
    refine ⟨hng,?_,hp1,hp2,?_⟩
    · simpa only [Nat.reduceDiv] using hp0
    · simpa only [Nat.reduceDiv] using hp3
  · have _hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    have _hthird := growing_plus_seven_third_ge_six p L 9 ha
      (by omega) (by decide) (by decide) hg h0 h1
    omega

private theorem incoming_four_eighteen_one_three
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 4)
    (h1 : nextColumns p L 1 = 18)
    (h2 : nextColumns p L 2 = 1)
    (h3 : nextColumns p L 3 = 3) :
    carry p L = 0 ∧ p 0 = 2 ∧ p 1 = 9 ∧ p 2 = 0 ∧ p 3 = 11 := by
  by_cases hng : carry p L = 0
  · have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
    obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 4 _ _
      (ng_cell p L 0 0 0 4 ha (by omega) hng rfl hh0 h0)
    have hh1' : carry p (L-1) = 0 := by
      simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1
    obtain ⟨hp1,hl2,hh2⟩ := ng_zero_zero _ 18 _ _
      (ng_cell p L 1 0 0 18 ha (by omega) hng hl1 hh1' h1)
    have hh2' : carry p (L-2) = 0 := by
      simpa only [Nat.reduceAdd,Nat.reduceMod] using hh2
    obtain ⟨hp2,hl3,hh3⟩ := ng_zero_zero _ 1 _ _
      (ng_cell p L 2 0 0 1 ha (by omega) hng hl2 hh2' h2)
    have hh3' : carry p (L-3) = 1 := by
      simpa only [Nat.reduceAdd,Nat.reduceMod] using hh3
    have hc3 := ng_cell p L 3 0 1 3 ha (by omega) hng hl3 hh3' h3
    have hp3 : p 3 = 11 := by
      rcases hc3 with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
      omega
    refine ⟨hng,?_,?_,?_,hp3⟩
    · simpa only [Nat.reduceDiv] using hp0
    · simpa only [Nat.reduceDiv] using hp1
    · simpa only [Nat.reduceDiv] using hp2
  · have _hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 4 (by decide) (by decide)
      (growing_head p L 4 ha hg h0)
    have _hbb := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
    have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
    simp only [Nat.reduceSub,h0,h1,hp0,hl1,Nat.reduceAdd] at he1
    omega

private theorem incoming_two_nine_zero_eleven
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 2)
    (h1 : nextColumns p L 1 = 9)
    (h2 : nextColumns p L 2 = 0)
    (h3 : nextColumns p L 3 = 11) :
    carry p L = 0 ∧ p 0 = 1 ∧ p 1 = 4 ∧ p 2 = 10 ∧ p 3 = 5 := by
  by_cases hng : carry p L = 0
  · have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
    obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 2 _ _
      (ng_cell p L 0 0 0 2 ha (by omega) hng rfl hh0 h0)
    have hh1' : carry p (L-1) = 0 := by
      simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1
    obtain ⟨hp1,hl2,hh2⟩ := ng_zero_zero _ 9 _ _
      (ng_cell p L 1 0 0 9 ha (by omega) hng hl1 hh1' h1)
    have hh2' : carry p (L-2) = 1 := by
      simpa only [Nat.reduceAdd,Nat.reduceMod] using hh2
    have hc2 := ng_cell p L 2 0 1 0 ha (by omega) hng hl2 hh2' h2
    have hsecond : p 2 = 10 ∧ carry p 3 = 1 ∧ carry p (L-3) = 0 :=
      ng_zero_one_zero _ _ _ hc2
    obtain ⟨hp2,hl3,hh3⟩ := hsecond
    have hc3 := ng_cell p L 3 1 0 11 ha (by omega) hng hl3 hh3 h3
    have hp3 : p 3 = 5 := by
      rcases hc3 with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
      omega
    refine ⟨hng,?_,?_,hp2,hp3⟩
    · simpa only [Nat.reduceDiv] using hp0
    · simpa only [Nat.reduceDiv] using hp1
  · have _hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    have _hthird := growing_plus_seven_third_ge_six p L 2 ha
      (by omega) (by decide) (by decide) hg h0 h1
    omega

private theorem one_four_second_scalar
    (x a b : Nat) (hx : x ≤ 18) (_ha : a ≤ 1) (hb : b ≤ 1)
    (hback : a = (x+b)/10)
    (hemit : 4 = (x+1)%10+(10+a)%10) :
    x = 3+9*a := by
  omega

private theorem one_four_third_scalar
    (x a b c : Nat) (hx : x ≤ 18)
    (_ha : a ≤ 1) (_hb : b ≤ 1) (hc : c ≤ 1)
    (hback : b = (x+c)/10)
    (hemit : 10 = (x+a)%10+(3+9*a+b)%10) :
    x = 7+9*b := by
  omega

private theorem incoming_one_four_ten_five_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 1)
    (h1 : nextColumns p L 1 = 4)
    (h2 : nextColumns p L 2 = 10)
    (h3 : nextColumns p L 3 = 5) : False := by
  have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
  have hg : carry p L = 1 := by
    by_cases hng : carry p L = 0
    · have _hmin := DecimalPrefixObstruction.no_overflow_outer_ge_two p L ha hng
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
  have hp1 := one_four_second_scalar (p 1) a b hx1 hab hbb hback1 he1
  have hl2 : carry p 2 = a := by
    change (p 1+carry p 1)/10 = a
    rw [hp1,hl1]
    omega
  have hback2 := high_transition p L 2 ha (by omega)
  change b = (p 2+c)/10 at hback2
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 = (p 2+carry p 2)%10+(p 1+b)%10 at he2
  rw [h2,hp1,hl2] at he2
  have hp2 := one_four_third_scalar (p 2) a b c hx2 hab hbb hcb hback2 he2
  have he3 := growing_emission p L 3 ha (by decide) (by omega) hg
  change nextColumns p L 3 = (p 3+carry p 3)%10+(p 2+c)%10 at he3
  rw [h3,hp2] at he3
  omega


private theorem actual_one_four_ten_five_impossible
    (k W : Nat) (d : Nat → Nat)
    (hc : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 1)
    (h1 : columnSum d W 1 = 4)
    (h2 : columnSum d W 2 = 10)
    (h3 : columnSum d W 3 = 5) : False := by
  obtain ⟨p,L,_hcan,ha,hL,_hwidth,hjoin⟩ := actual_predecessor
    k W d (actual_positive_clock k W d hc hW) hc hW
  exact incoming_one_four_ten_five_impossible (columnSum p L) L ha hL
    ((hjoin 0 (by omega)).trans h0)
    ((hjoin 1 (by omega)).trans h1)
    ((hjoin 2 (by omega)).trans h2)
    ((hjoin 3 (by omega)).trans h3)

private theorem actual_two_nine_zero_eleven_impossible
    (k W : Nat) (d : Nat → Nat)
    (hc : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 2)
    (h1 : columnSum d W 1 = 9)
    (h2 : columnSum d W 2 = 0)
    (h3 : columnSum d W 3 = 11) : False := by
  obtain ⟨p,L,hcan,ha,hL,hwidth,hjoin⟩ := actual_predecessor
    k W d (actual_positive_clock k W d hc hW) hc hW
  obtain ⟨hng,hp0,hp1,hp2,hp3⟩ := incoming_two_nine_zero_eleven
    (columnSum p L) L ha hL
    ((hjoin 0 (by omega)).trans h0)
    ((hjoin 1 (by omega)).trans h1)
    ((hjoin 2 (by omega)).trans h2)
    ((hjoin 3 (by omega)).trans h3)
  have hLW : L = W := by
    simpa only [nextWidth,if_pos hng] using hwidth
  exact actual_one_four_ten_five_impossible (k-1) L p hcan
    (by omega) hp0 hp1 hp2 hp3

private theorem actual_four_eighteen_one_three_impossible
    (k W : Nat) (d : Nat → Nat)
    (hc : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 4)
    (h1 : columnSum d W 1 = 18)
    (h2 : columnSum d W 2 = 1)
    (h3 : columnSum d W 3 = 3) : False := by
  obtain ⟨p,L,hcan,ha,hL,hwidth,hjoin⟩ := actual_predecessor
    k W d (actual_positive_clock k W d hc hW) hc hW
  obtain ⟨hng,hp0,hp1,hp2,hp3⟩ := incoming_four_eighteen_one_three
    (columnSum p L) L ha hL
    ((hjoin 0 (by omega)).trans h0)
    ((hjoin 1 (by omega)).trans h1)
    ((hjoin 2 (by omega)).trans h2)
    ((hjoin 3 (by omega)).trans h3)
  have hLW : L = W := by
    simpa only [nextWidth,if_pos hng] using hwidth
  exact actual_two_nine_zero_eleven_impossible (k-1) L p hcan
    (by omega) hp0 hp1 hp2 hp3

theorem actual196_nine_sixteen_three_six_impossible
    (k W : Nat) (d : Nat → Nat)
    (hc : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 9)
    (h1 : columnSum d W 1 = 16)
    (h2 : columnSum d W 2 = 3)
    (h3 : columnSum d W 3 = 6) : False := by
  obtain ⟨p,L,hcan,ha,hL,hwidth,hjoin⟩ := actual_predecessor
    k W d (actual_positive_clock k W d hc hW) hc hW
  obtain ⟨hng,hp0,hp1,hp2,hp3⟩ := incoming_nine_sixteen_three_six
    (columnSum p L) L ha hL
    ((hjoin 0 (by omega)).trans h0)
    ((hjoin 1 (by omega)).trans h1)
    ((hjoin 2 (by omega)).trans h2)
    ((hjoin 3 (by omega)).trans h3)
  have hLW : L = W := by
    simpa only [nextWidth,if_pos hng] using hwidth
  exact actual_four_eighteen_one_three_impossible (k-1) L p hcan
    (by omega) hp0 hp1 hp2 hp3

theorem actual196_two_fourteen_fourteen_zero_branch_fourth_selection
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 6 ≤ W)
    (h0 : columnSum d W 0 = 2)
    (h1 : columnSum d W 1 = 14)
    (h2 : columnSum d W 2 = 14)
    (h3 : columnSum d W 3 ≤ 1) :
    16 ≤ k ∧ 11 ≤ W ∧
    ∃ p q r : Nat → Nat, ∃ v h t : Nat,
      v ≤ 1 ∧ h ≤ 1 ∧ t ≤ 1 ∧ (v = 0 → h = 1) ∧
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
  obtain ⟨hk16,hW11,p,q,r,v,h,t,hv,hh,ht,
    hcanP,hadmP,hngP,hnextP,hjoinP,hprefixP,hlowP,hhighP,
    hcanQ,hadmQ,hgQ,hnextQ,hjoinQ,hprefixQ,hlowQ,hhighQ,
    hcanR,hadmR,hgR,hnextR,hjoinR,hprefixR,hlowR,hhighR⟩ :=
    TwoFourteenFourteenSmallFourthIncoming.actual196_two_fourteen_fourteen_small_fourth_incoming
      k W d hcanon hW h0 h1 h2 h3
  have hselect : v = 0 → h = 1 := by
    intro hv0
    by_cases hh0 : h = 0
    · have hpre := hprefixR
      simp only [List.cons.injEq,and_true,hv0,hh0,Nat.mul_zero,Nat.add_zero] at hpre
      exact False.elim (actual196_nine_sixteen_three_six_impossible
        (k-3) (W-2) r hcanR (by omega)
        hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2)
    · omega
  exact ⟨hk16,hW11,p,q,r,v,h,t,hv,hh,ht,hselect,
    hcanP,hadmP,hngP,hnextP,hjoinP,hprefixP,hlowP,hhighP,
    hcanQ,hadmQ,hgQ,hnextQ,hjoinQ,hprefixQ,hlowQ,hhighQ,
    hcanR,hadmR,hgR,hnextR,hjoinR,hprefixR,hlowR,hhighR⟩

end P196.Actual196NongrowthAdjacency.TwoFourteenFourteenZeroBranchFourthSelection

#print axioms P196.Actual196NongrowthAdjacency.TwoFourteenFourteenZeroBranchFourthSelection.actual196_nine_sixteen_three_six_impossible
#print axioms P196.Actual196NongrowthAdjacency.TwoFourteenFourteenZeroBranchFourthSelection.actual196_two_fourteen_fourteen_zero_branch_fourth_selection
