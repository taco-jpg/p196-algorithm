import P196.Foundations.LychrelDigitSums
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction
import P196.Actual196NongrowthAdjacency.TenThirteenSixteenReturnFrontier

/-!
SOURCE_ONLY_UNCOMPILED. The surviving low-second [10,4,16,9] row has
three SAME-width nongrowing predecessors, then one growing predecessor.
The complete exit [10,4+9*a,7+9*b,8+9*c] retains every carry bit.
The separate [10,13,16] fourth-nine theorem excludes only a=b=1.
No occurrence, closed return family, or global P196 conclusion is claimed.
-/

namespace P196.Actual196NongrowthAdjacency.TenFourSixteenNineReturnFrontier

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

private theorem five_two_forces_nongrowing
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 5) (h1 : nextColumns p L 1 = 2) :
    carry p L = 0 := by
  by_cases hn : carry p L = 0
  · exact hn
  · apply False.elim
    have hbound := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 5 (by decide) (by decide)
      (growing_head p L 5 ha hg h0)
    have hb := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
    have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
    change nextColumns p L 1 =
      (p 1+carry p 1)%10+(p 0+carry p (L-1))%10 at he1
    rw [h1,hp0,hl1] at he1
    have hright : 4 ≤ (14+carry p (L-1))%10 := by omega
    omega

private theorem two_eleven_growing_second_scalar
    (x a b : Nat) (_hx : x ≤ 18) (_ha : a ≤ 1) (_hb : b ≤ 1)
    (_hback : a = (x+b)/10)
    (_hemit : 11 = (x+1)%10+(11+a)%10) :
    x = 18 ∧ a = 1 := by
  have haCases : a = 0 ∨ a = 1 := by omega
  rcases haCases with rfl | rfl
  all_goals constructor <;> omega

private theorem two_eleven_small_third_forces_nongrowing
    (p : Nat → Nat) (L T : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (hT : T ≤ 7)
    (h0 : nextColumns p L 0 = 2) (h1 : nextColumns p L 1 = 11)
    (h2 : nextColumns p L 2 = T) : carry p L = 0 := by
  by_cases hn : carry p L = 0
  · exact hn
  · apply False.elim
    have hbound := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 2 (by decide) (by decide)
      (growing_head p L 2 ha hg h0)
    let a := carry p (L-1)
    let b := carry p (L-2)
    have ha1 : a ≤ 1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
    have hb1 : b ≤ 1 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
    have hx1 := ha.2.2.1 1 (by omega)
    have hback1 := high_transition p L 1 ha (by omega)
    change a = (p 1+b)/10 at hback1
    have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
    change nextColumns p L 1 = (p 1+carry p 1)%10+(p 0+a)%10 at he1
    rw [h1,hp0,hl1] at he1
    obtain ⟨hp1,haeq⟩ :=
      two_eleven_growing_second_scalar (p 1) a b hx1 ha1 hb1 hback1 he1
    have hl2 : carry p 2 = 1 := by
      change (p 1+carry p 1)/10 = 1
      omega
    have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
    change nextColumns p L 2 = (p 2+carry p 2)%10+(p 1+b)%10 at he2
    rw [h2,hp1,hl2] at he2
    have hright : 8 ≤ (18+b)%10 := by omega
    omega

private theorem ng_zero_one_two
    (x a b : Nat) (h : NgCell x 0 1 2 a b) :
    x = 11 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx,_ha,_hb,hl,hh,he⟩
  have hx : x = 11 := by omega
  have ha : a = 1 := by
    simpa only [hx,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv] using hl
  have hb : b = 0 := by omega
  exact ⟨hx,ha,hb⟩

private theorem growing_ten_four_second_scalar
    (x a : Nat) (_hx : x ≤ 18) (_ha : a ≤ 1)
    (_ht : 1 = (x+a)/10) (_he : 4 = x%10) :
    x = 14 := by omega

private theorem one_five_second_scalar
    (x a b : Nat) (_hx : x ≤ 18) (_ha : a ≤ 1) (_hb : b ≤ 1)
    (_ht : a = (x+b)/10)
    (_he : 5 = (x+1)%10 + (10+a)%10) :
    x = 4+9*a := by omega

private theorem one_five_eleven_third_scalar
    (x a b c : Nat) (_hx : x ≤ 18)
    (ha : a ≤ 1) (hb : b ≤ 1) (_hc : c ≤ 1)
    (_hback : b = (x+c)/10)
    (_hemit : 11 = (x+a)%10+(4+9*a+b)%10) :
    x = 7+9*b := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl <;> omega

private theorem one_five_eleven_low_quotients
    (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    (4+9*a+1)/10 = a ∧ (7+9*b+a)/10 = b := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl <;> decide

private theorem clock_step (k : Nat) (hk : 0 < k) : k-1 < k := by
  omega

private theorem fourth_clock_steps (k : Nat) (hk : 0 < k-3) :
    0 < k ∧ 0 < k-1 ∧ 0 < k-2 ∧ 0 < k-3 ∧
    k-1 < k ∧ k-2 < k-1 ∧ k-3 < k-2 ∧ k-4 < k-3 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

private theorem successor_sub_width
    (L W : Nat) (hLW : L+1 = W) : L = W-1 := by
  omega

private theorem one_five_eleven_growing_prefix
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 1) (h1 : nextColumns p L 1 = 5)
    (h2 : nextColumns p L 2 = 11) :
    ∃ a b c t : Nat,
      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ t ≤ 1 ∧ carry p L = 1 ∧
      p 0 = 10 ∧ p 1 = 4+9*a ∧ p 2 = 7+9*b ∧
      carry p 1 = 1 ∧ carry p 2 = a ∧ carry p 3 = b ∧
      carry p (L-1) = a ∧ carry p (L-2) = b ∧
      carry p (L-3) = c ∧ carry p (L-4) = t := by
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
  have hp1 := one_five_second_scalar (p 1) a b
    (ha.2.2.1 1 (by omega)) hab hbb ht1 he1
  have hlo := one_five_eleven_low_quotients a b hab hbb
  have hl2 : carry p 2 = a := by
    change (p 1+carry p 1)/10 = a
    rw [hp1,hl1]
    exact hlo.1
  have ht2 := high_transition p L 2 ha (by omega)
  change b = (p 2+c)/10 at ht2
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 = (p 2+carry p 2)%10+(p 1+b)%10 at he2
  rw [h2,hp1,hl2] at he2
  have hp2 := one_five_eleven_third_scalar (p 2) a b c
    (ha.2.2.1 2 (by omega)) hab hbb hcb ht2 he2
  have hl3 : carry p 3 = b := by
    change (p 2+carry p 2)/10 = b
    rw [hp2,hl2]
    exact hlo.2
  exact ⟨a,b,c,t,hab,hbb,hcb,htb,hg,
    by simpa only [Nat.reduceAdd] using hp0,hp1,hp2,hl1,hl2,hl3,
    rfl,rfl,rfl,rfl⟩


private theorem ng_one_zero_eight
    (x a b : Nat) (h : NgCell x 1 0 8 a b) :
    x = 3 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx,ha,hb,_hl,_hh,_he⟩
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl
  all_goals refine ⟨by omega,by omega,by omega⟩

private theorem ng_zero_one_four
    (x a b : Nat) (h : NgCell x 0 1 4 a b) :
    x = 12 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx,ha,hb,_hl,_hh,_he⟩
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl
  all_goals refine ⟨by omega,by omega,by omega⟩

private theorem ng_zero_one_three
    (x a b : Nat) (h : NgCell x 0 1 3 a b) :
    x = 11 ∧ a = 1 ∧ b = 1 := by
  rcases h with ⟨_hx,ha,hb,_hl,_hh,_he⟩
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl
  all_goals refine ⟨by omega,by omega,by omega⟩

private theorem ng_one_one_twelve
    (x a b : Nat) (h : NgCell x 1 1 12 a b) :
    x = 15 ∧ a = 1 ∧ b = 1 := by
  rcases h with ⟨_hx,ha,hb,_hl,_hh,_he⟩
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl
  all_goals refine ⟨by omega,by omega,by omega⟩

private theorem one_five_eleven_fifteen_fourth_scalar
    (x b c t : Nat) (_hx : x ≤ 18)
    (hb : b ≤ 1) (hc : c ≤ 1) (_ht : t ≤ 1)
    (_hback : c = (x+t)/10)
    (_hemit : 15 = (x+b)%10+(7+9*b+c)%10) :
    x = 8+9*c ∧ (x+b)/10 = c := by
  have hb01 : b = 0 ∨ b = 1 := by omega
  have hc01 : c = 0 ∨ c = 1 := by omega
  rcases hb01 with rfl | rfl <;> rcases hc01 with rfl | rfl
  all_goals constructor <;> omega

private theorem both_bits_of_sum_gt_one
    (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1)
    (hbad : ¬ a+b ≤ 1) : a = 1 ∧ b = 1 := by
  omega

private theorem eight_plus_nine_ne_nine (c : Nat) : 8+9*c ≠ 9 := by
  omega

private theorem successor_width_seven
    (L W : Nat) (hL : 7 ≤ L) (hLW : L+1 = W) : 8 ≤ W := by
  omega

private theorem ten_four_sixteen_forces_nongrowing
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 10) (h1 : nextColumns p L 1 = 4)
    (h2 : nextColumns p L 2 = 16) :
    carry p L = 0 := by
  by_cases hng : carry p L = 0
  · exact hng
  · apply False.elim
    have hbnd := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    rcases growing_head p L 10 ha hg h0 with ⟨hx0,hl1b,hh1b,he0,ht0⟩
    have hp0 : p 0 = 9 := by omega
    have hl1 : carry p 1 = 0 := by omega
    have hh1 : carry p (L-1) = 1 := by omega
    have hh2b := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
    have ht1 := high_transition p L 1 ha (by omega)
    change carry p (L-1) = (p 1+carry p (L-2))/10 at ht1
    rw [hh1] at ht1
    have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
    change nextColumns p L 1 =
      (p 1+carry p 1)%10+(p 0+carry p (L-1))%10 at he1
    rw [h1,hp0,hl1,hh1] at he1
    simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at he1
    have hp1 := growing_ten_four_second_scalar (p 1) (carry p (L-2))
      (ha.2.2.1 1 (by omega)) hh2b ht1 he1
    have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
    change nextColumns p L 2 =
      (p 2+carry p 2)%10+(p 1+carry p (L-2))%10 at he2
    rw [h2,hp1] at he2
    have hm := Nat.mod_lt (p 2+carry p 2) (by decide : 0 < 10)
    have hr : (14+carry p (L-2))%10 ≤ 5 := by omega
    omega

private theorem one_five_eleven_fifteen_physical
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 1) (h1 : nextColumns p L 1 = 5)
    (h2 : nextColumns p L 2 = 11) (h3 : nextColumns p L 3 = 15) :
    ∃ a b c t : Nat,
      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ t ≤ 1 ∧
      carry p L = 1 ∧ 7 ≤ L ∧ nextWidth p L = L+1 ∧
      [p 0,p 1,p 2,p 3] = [10,4+9*a,7+9*b,8+9*c] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,1,a,b,c] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] =
        [1,a,b,c,t] ∧
      (L = 7 → c = 0 ∧ t = b) ∧ (L = 8 → c = t) := by
  obtain ⟨a,b,c,t,hab,hbb,hcb,htb,hg,hp0,hp1,hp2,hl1,hl2,hl3,
    hha,hhb,hhc,hht⟩ := one_five_eleven_growing_prefix p L ha hL h0 h1 h2
  have ht3 := high_transition p L 3 ha (by omega)
  change carry p (L-3) = (p 3+carry p (L-4))/10 at ht3
  rw [hhc,hht] at ht3
  have he3 := growing_emission p L 3 ha (by decide) (by omega) hg
  change nextColumns p L 3 = (p 3+carry p 3)%10+(p 2+carry p (L-3))%10 at he3
  rw [h3,hp2,hl3,hhc] at he3
  obtain ⟨hp3,hlo4⟩ := one_five_eleven_fifteen_fourth_scalar
    (p 3) b c t (ha.2.2.1 3 (by omega)) hbb hcb htb ht3 he3
  have hl4 : carry p 4 = c := by
    change (p 3+carry p 3)/10 = c
    rw [hl3]
    exact hlo4
  have hL7 : 7 ≤ L := by
    by_cases hwide : 7 ≤ L
    · exact hwide
    · apply False.elim
      have hcases : L = 4 ∨ L = 5 ∨ L = 6 := by omega
      rcases hcases with h4 | h5 | h6
      · have hr := ha.2.2.2.1 0 (by omega)
        have hind : L-1-0 = 3 := by omega
        rw [hind,hp0,hp3] at hr
        omega
      · have hr := ha.2.2.2.1 1 (by omega)
        have hind : L-1-1 = 3 := by omega
        rw [hind,hp1,hp3] at hr
        omega
      · have hr := ha.2.2.2.1 2 (by omega)
        have hind : L-1-2 = 3 := by omega
        rw [hind,hp2,hp3] at hr
        omega
  have h7 : L = 7 → c = 0 ∧ t = b := by
    intro hlen
    have hind : 3 = L-1-3 := by omega
    have hpar := ha.2.2.2.2 3 (by omega) hind
    rw [hp3] at hpar
    have hc0 : c = 0 := by
      have hc01 : c = 0 ∨ c = 1 := by omega
      rcases hc01 with hzero | hone
      · exact hzero
      · rw [hone] at hpar
        omega
    have htb' : t = b := by
      have hind' : L-4 = 3 := by omega
      rw [hind',hl3] at hht
      exact hht.symm
    exact ⟨hc0,htb'⟩
  have h8 : L = 8 → c = t := by
    intro hlen
    have hind : L-4 = 4 := by omega
    rw [hind,hl4] at hht
    exact hht
  have hg0 : carry p L ≠ 0 := by omega
  have hwidth : nextWidth p L = L+1 := by
    simp only [nextWidth,if_neg hg0]
  have hl0 : carry p 0 = 0 := rfl
  refine ⟨a,b,c,t,hab,hbb,hcb,htb,hg,hL7,hwidth,?_,?_,?_,h7,h8⟩
  · simp only [hp0,hp1,hp2,hp3]
  · simp only [hl0,hl1,hl2,hl3,hl4]
  · simp only [hg,hha,hhb,hhc,hht]

private theorem incoming_ten_four_sixteen_nine_profile
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 10) (h1 : nextColumns p L 1 = 4)
    (h2 : nextColumns p L 2 = 16) (h3 : nextColumns p L 3 = 9) :
    carry p L = 0 ∧ nextWidth p L = L ∧
      [p 0,p 1,p 2,p 3] = [5,2,8,4] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,0,0,0,0] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] =
        [0,0,0,0,1] := by
  have hng := ten_four_sixteen_forces_nongrowing p L ha hL h0 h1 h2
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0raw,hl1,hh1raw⟩ := ng_zero_zero _ 10 _ _
    (ng_cell p L 0 0 0 10 ha (by omega) hng hl0 hh0 h0)
  have hp0 : p 0 = 5 := by simpa only [Nat.reduceDiv] using hp0raw
  have hh1 : carry p (L-1) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1raw
  obtain ⟨hp1raw,hl2,hh2raw⟩ := ng_zero_zero _ 4 _ _
    (ng_cell p L 1 0 0 4 ha (by omega) hng hl1 hh1 h1)
  have hp1 : p 1 = 2 := by simpa only [Nat.reduceDiv] using hp1raw
  have hh2 : carry p (L-2) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh2raw
  obtain ⟨hp2raw,hl3,hh3raw⟩ := ng_zero_zero _ 16 _ _
    (ng_cell p L 2 0 0 16 ha (by omega) hng hl2 hh2 h2)
  have hp2 : p 2 = 8 := by simpa only [Nat.reduceDiv] using hp2raw
  have hh3 : carry p (L-3) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh3raw
  obtain ⟨hp3raw,hl4,hh4raw⟩ := ng_zero_zero _ 9 _ _
    (ng_cell p L 3 0 0 9 ha (by omega) hng hl3 hh3 h3)
  have hp3 : p 3 = 4 := by simpa only [Nat.reduceDiv] using hp3raw
  have hh4 : carry p (L-4) = 1 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh4raw
  refine ⟨hng,by simp only [nextWidth,if_pos hng],?_,?_,?_⟩
  · simp only [hp0,hp1,hp2,hp3]
  · simp only [Nat.reduceAdd,hl0,hl1,hl2,hl3,hl4]
  · simp only [Nat.reduceAdd,hng,hh1,hh2,hh3,hh4]

private theorem incoming_five_two_eight_four_profile
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 5) (h1 : nextColumns p L 1 = 2)
    (h2 : nextColumns p L 2 = 8) (h3 : nextColumns p L 3 = 4) :
    carry p L = 0 ∧ nextWidth p L = L ∧
      [p 0,p 1,p 2,p 3] = [2,11,3,12] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,0,1,0,1] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] =
        [0,1,0,1,0] := by
  have hng := five_two_forces_nongrowing p L ha hL h0 h1
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0raw,hl1,hh1raw⟩ := ng_zero_zero _ 5 _ _
    (ng_cell p L 0 0 0 5 ha (by omega) hng hl0 hh0 h0)
  have hp0 : p 0 = 2 := by simpa only [Nat.reduceDiv] using hp0raw
  have hh1 : carry p (L-1) = 1 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1raw
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_one_two _ _ _
    (ng_cell p L 1 0 1 2 ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2,hl3,hh3⟩ := ng_one_zero_eight _ _ _
    (ng_cell p L 2 1 0 8 ha (by omega) hng hl2 hh2 h2)
  obtain ⟨hp3,hl4,hh4⟩ := ng_zero_one_four _ _ _
    (ng_cell p L 3 0 1 4 ha (by omega) hng hl3 hh3 h3)
  refine ⟨hng,by simp only [nextWidth,if_pos hng],?_,?_,?_⟩
  · simp only [hp0,hp1,hp2,hp3]
  · simp only [Nat.reduceAdd,hl0,hl1,hl2,hl3,hl4]
  · simp only [Nat.reduceAdd,hng,hh1,hh2,hh3,hh4]

private theorem incoming_two_eleven_three_twelve_profile
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 2) (h1 : nextColumns p L 1 = 11)
    (h2 : nextColumns p L 2 = 3) (h3 : nextColumns p L 3 = 12) :
    carry p L = 0 ∧ nextWidth p L = L ∧
      [p 0,p 1,p 2,p 3] = [1,5,11,15] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,0,0,1,1] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] =
        [0,0,1,1,1] := by
  have hng := two_eleven_small_third_forces_nongrowing p L 3 ha hL (by decide) h0 h1 h2
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0raw,hl1,hh1raw⟩ := ng_zero_zero _ 2 _ _
    (ng_cell p L 0 0 0 2 ha (by omega) hng hl0 hh0 h0)
  have hp0 : p 0 = 1 := by simpa only [Nat.reduceDiv] using hp0raw
  have hh1 : carry p (L-1) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1raw
  obtain ⟨hp1raw,hl2,hh2raw⟩ := ng_zero_zero _ 11 _ _
    (ng_cell p L 1 0 0 11 ha (by omega) hng hl1 hh1 h1)
  have hp1 : p 1 = 5 := by simpa only [Nat.reduceDiv] using hp1raw
  have hh2 : carry p (L-2) = 1 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh2raw
  obtain ⟨hp2,hl3,hh3⟩ := ng_zero_one_three _ _ _
    (ng_cell p L 2 0 1 3 ha (by omega) hng hl2 hh2 h2)
  obtain ⟨hp3,hl4,hh4⟩ := ng_one_one_twelve _ _ _
    (ng_cell p L 3 1 1 12 ha (by omega) hng hl3 hh3 h3)
  refine ⟨hng,by simp only [nextWidth,if_pos hng],?_,?_,?_⟩
  · simp only [hp0,hp1,hp2,hp3]
  · simp only [Nat.reduceAdd,hl0,hl1,hl2,hl3,hl4]
  · simp only [Nat.reduceAdd,hng,hh1,hh2,hh3,hh4]

/-- The actual fourth15 row has a SAME growing predecessor, with a+b≤1. -/
theorem actual196_one_five_eleven_fifteen_incoming
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 1) (h1 : columnSum d W 1 = 5)
    (h2 : columnSum d W 2 = 11) (h3 : columnSum d W 3 = 15) :
    8 ≤ W ∧ 0 < k ∧ k-1 < k ∧
      ∃ p : Nat → Nat, ∃ L a b c t : Nat,
        Canonical (orbit 196 (k-1)) p L ∧ Admissible L (columnSum p L) ∧
        7 ≤ L ∧ L+1 = W ∧ L = W-1 ∧ nextWidth (columnSum p L) L = W ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum p L) L i = columnSum d W i) ∧
        a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ t ≤ 1 ∧ carry (columnSum p L) L = 1 ∧
        [columnSum p L 0,columnSum p L 1,columnSum p L 2,columnSum p L 3] =
          [10,4+9*a,7+9*b,8+9*c] ∧
        [carry (columnSum p L) 0,carry (columnSum p L) 1,carry (columnSum p L) 2,
         carry (columnSum p L) 3,carry (columnSum p L) 4] = [0,1,a,b,c] ∧
        [carry (columnSum p L) L,carry (columnSum p L) (L-1),
         carry (columnSum p L) (L-2),carry (columnSum p L) (L-3),
         carry (columnSum p L) (L-4)] = [1,a,b,c,t] ∧
        (L = 7 → c = 0 ∧ t = b) ∧ (L = 8 → c = t) ∧ a+b ≤ 1 := by
  have hk := actual_positive_clock k W d hcanon hW
  have h0W : 0 < W := by omega
  have h1W : 1 < W := by omega
  have h2W : 2 < W := by omega
  have h3W : 3 < W := by omega
  obtain ⟨p,L,hcanP,ha,hL,hnext,hjoin⟩ :=
    actual_predecessor k W d hk hcanon hW
  obtain ⟨a,b,c,t,hab,hbb,hcb,htb,hg,hL7,hwidth,hpre,hlo,hhi,h7,h8⟩ :=
    one_five_eleven_fifteen_physical (columnSum p L) L ha hL
      ((hjoin 0 h0W).trans h0) ((hjoin 1 h1W).trans h1)
      ((hjoin 2 h2W).trans h2) ((hjoin 3 h3W).trans h3)
  have hLW : L+1 = W := hwidth.symm.trans hnext
  have hL5 : 5 ≤ L := Nat.le_trans (by decide : 5 ≤ 7) hL7
  have hselected : a+b ≤ 1 := by
    by_cases hgood : a+b ≤ 1
    · exact hgood
    · apply False.elim
      obtain ⟨ha1,hb1⟩ := both_bits_of_sum_gt_one a b hab hbb hgood
      have hcols := hpre
      simp only [List.cons.injEq,and_true] at hcols
      have hp1 : columnSum p L 1 = 13 := by
        simpa only [ha1,Nat.mul_one,Nat.reduceAdd] using hcols.2.1
      have hp2 : columnSum p L 2 = 16 := by
        simpa only [hb1,Nat.mul_one,Nat.reduceAdd] using hcols.2.2.1
      have hbad :=
        TenThirteenSixteenReturnFrontier.actual196_ten_thirteen_sixteen_fourth_eq_nine
          (k-1) L p hcanP hL5 hcols.1 hp1 hp2
      exact eight_plus_nine_ne_nine c (hcols.2.2.2.symm.trans hbad)
  exact ⟨successor_width_seven L W hL7 hLW,hk,clock_step k hk,
    p,L,a,b,c,t,hcanP,ha,hL7,hLW,successor_sub_width L W hLW,hnext,hjoin,
    hab,hbb,hcb,htb,hg,hpre,hlo,hhi,h7,h8,hselected⟩

/-- Four strictly earlier actual rows retain the complete incoming history. -/
theorem actual196_ten_four_sixteen_nine_return_frontier
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 4)
    (h2 : columnSum d W 2 = 16) (h3 : columnSum d W 3 = 9) :
    8 ≤ W ∧ ∃ p q r : Nat → Nat,
      Canonical (orbit 196 (k-1)) p W ∧
      Canonical (orbit 196 (k-2)) q W ∧
      Canonical (orbit 196 (k-3)) r W ∧
      Admissible W (columnSum p W) ∧
      Admissible W (columnSum q W) ∧
      Admissible W (columnSum r W) ∧
      (0 < k ∧ 0 < k-1 ∧ 0 < k-2 ∧ 0 < k-3 ∧
         k-1 < k ∧ k-2 < k-1 ∧ k-3 < k-2 ∧ k-4 < k-3) ∧
      nextWidth (columnSum p W) W = W ∧
      nextWidth (columnSum q W) W = W ∧
      nextWidth (columnSum r W) W = W ∧
      (∀ i : Nat, i < W →
         nextColumns (columnSum p W) W i = columnSum d W i) ∧
      (∀ i : Nat, i < W →
         nextColumns (columnSum q W) W i = columnSum p W i) ∧
      (∀ i : Nat, i < W →
         nextColumns (columnSum r W) W i = columnSum q W i) ∧
      carry (columnSum p W) W = 0 ∧
      carry (columnSum q W) W = 0 ∧
      carry (columnSum r W) W = 0 ∧
      [columnSum p W 0,columnSum p W 1,columnSum p W 2,columnSum p W 3] = [5,2,8,4] ∧
      [carry (columnSum p W) 0,carry (columnSum p W) 1,carry (columnSum p W) 2,
        carry (columnSum p W) 3,carry (columnSum p W) 4] = [0,0,0,0,0] ∧
      [carry (columnSum p W) W,carry (columnSum p W) (W-1),
        carry (columnSum p W) (W-2),carry (columnSum p W) (W-3),
        carry (columnSum p W) (W-4)] = [0,0,0,0,1] ∧
      [columnSum q W 0,columnSum q W 1,columnSum q W 2,columnSum q W 3] = [2,11,3,12] ∧
      [carry (columnSum q W) 0,carry (columnSum q W) 1,carry (columnSum q W) 2,
        carry (columnSum q W) 3,carry (columnSum q W) 4] = [0,0,1,0,1] ∧
      [carry (columnSum q W) W,carry (columnSum q W) (W-1),
        carry (columnSum q W) (W-2),carry (columnSum q W) (W-3),
        carry (columnSum q W) (W-4)] = [0,1,0,1,0] ∧
      [columnSum r W 0,columnSum r W 1,columnSum r W 2,columnSum r W 3] = [1,5,11,15] ∧
      [carry (columnSum r W) 0,carry (columnSum r W) 1,carry (columnSum r W) 2,
        carry (columnSum r W) 3,carry (columnSum r W) 4] = [0,0,0,1,1] ∧
      [carry (columnSum r W) W,carry (columnSum r W) (W-1),
        carry (columnSum r W) (W-2),carry (columnSum r W) (W-3),
        carry (columnSum r W) (W-4)] = [0,0,1,1,1] ∧
      ∃ s : Nat → Nat, ∃ L a b c t : Nat,
        Canonical (orbit 196 (k-4)) s L ∧ Admissible L (columnSum s L) ∧
        7 ≤ L ∧ L+1 = W ∧ L = W-1 ∧ nextWidth (columnSum s L) L = W ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum s L) L i = columnSum r W i) ∧
        a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ t ≤ 1 ∧ carry (columnSum s L) L = 1 ∧
        [columnSum s L 0,columnSum s L 1,columnSum s L 2,columnSum s L 3] =
          [10,4+9*a,7+9*b,8+9*c] ∧
        [carry (columnSum s L) 0,carry (columnSum s L) 1,carry (columnSum s L) 2,
         carry (columnSum s L) 3,carry (columnSum s L) 4] = [0,1,a,b,c] ∧
        [carry (columnSum s L) L,carry (columnSum s L) (L-1),
         carry (columnSum s L) (L-2),carry (columnSum s L) (L-3),
         carry (columnSum s L) (L-4)] = [1,a,b,c,t] ∧
        (L = 7 → c = 0 ∧ t = b) ∧ (L = 8 → c = t) ∧ a+b ≤ 1 := by
  have hk := actual_positive_clock k W d hcanon hW
  have h0W : 0 < W := by omega
  have h1W : 1 < W := by omega
  have h2W : 2 < W := by omega
  have h3W : 3 < W := by omega
  obtain ⟨p,LP,hcanP,haP,hLP,hnextP,hjoinP⟩ :=
    actual_predecessor k W d hk hcanon hW
  obtain ⟨hngP,hwidthP,hpreP,hloP,hhiP⟩ :=
    incoming_ten_four_sixteen_nine_profile (columnSum p LP) LP haP hLP
      ((hjoinP 0 h0W).trans h0) ((hjoinP 1 h1W).trans h1)
      ((hjoinP 2 h2W).trans h2) ((hjoinP 3 h3W).trans h3)
  have hLPW : LP = W := hwidthP.symm.trans hnextP
  subst LP
  have hcolsP := hpreP
  simp only [List.cons.injEq,and_true] at hcolsP
  have hkP := actual_positive_clock (k-1) W p hcanP hW
  obtain ⟨q,LQ,hcanQraw,haQ,hLQ,hnextQ,hjoinQ⟩ :=
    actual_predecessor (k-1) W p hkP hcanP hW
  obtain ⟨hngQ,hwidthQ,hpreQ,hloQ,hhiQ⟩ :=
    incoming_five_two_eight_four_profile (columnSum q LQ) LQ haQ hLQ
      ((hjoinQ 0 h0W).trans hcolsP.1) ((hjoinQ 1 h1W).trans hcolsP.2.1)
      ((hjoinQ 2 h2W).trans hcolsP.2.2.1) ((hjoinQ 3 h3W).trans hcolsP.2.2.2)
  have hLQW : LQ = W := hwidthQ.symm.trans hnextQ
  subst LQ
  have hcanQ : Canonical (orbit 196 (k-2)) q W := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using hcanQraw
  have hcolsQ := hpreQ
  simp only [List.cons.injEq,and_true] at hcolsQ
  have hkQ := actual_positive_clock (k-2) W q hcanQ hW
  obtain ⟨r,LR,hcanRraw,haR,hLR,hnextR,hjoinR⟩ :=
    actual_predecessor (k-2) W q hkQ hcanQ hW
  obtain ⟨hngR,hwidthR,hpreR,hloR,hhiR⟩ :=
    incoming_two_eleven_three_twelve_profile (columnSum r LR) LR haR hLR
      ((hjoinR 0 h0W).trans hcolsQ.1) ((hjoinR 1 h1W).trans hcolsQ.2.1)
      ((hjoinR 2 h2W).trans hcolsQ.2.2.1) ((hjoinR 3 h3W).trans hcolsQ.2.2.2)
  have hLRW : LR = W := hwidthR.symm.trans hnextR
  subst LR
  have hcanR : Canonical (orbit 196 (k-3)) r W := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using hcanRraw
  have hcolsR := hpreR
  simp only [List.cons.injEq,and_true] at hcolsR
  have hkR := actual_positive_clock (k-3) W r hcanR hW
  have hclocks := fourth_clock_steps k hkR
  obtain ⟨hW8,_hkR,_hstep,s,L,a,b,c,t,hcanSraw,haS,hL7,hLW,hLsub,
    hnextS,hjoinS,hab,hbb,hcb,htb,hgS,hpreS,hloS,hhiS,h7,h8,hselected⟩ :=
    actual196_one_five_eleven_fifteen_incoming (k-3) W r hcanR hW
      hcolsR.1 hcolsR.2.1 hcolsR.2.2.1 hcolsR.2.2.2
  have hcanS : Canonical (orbit 196 (k-4)) s L := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using hcanSraw
  exact ⟨hW8,p,q,r,hcanP,hcanQ,hcanR,haP,haQ,haR,hclocks,
    hnextP,hnextQ,hnextR,hjoinP,hjoinQ,hjoinR,hngP,hngQ,hngR,
    hpreP,hloP,hhiP,hpreQ,hloQ,hhiQ,hpreR,hloR,hhiR,
    s,L,a,b,c,t,hcanS,haS,hL7,hLW,hLsub,hnextS,hjoinS,
    hab,hbb,hcb,htb,hgS,hpreS,hloS,hhiS,h7,h8,hselected⟩

end P196.Actual196NongrowthAdjacency.TenFourSixteenNineReturnFrontier

#print axioms P196.Actual196NongrowthAdjacency.TenFourSixteenNineReturnFrontier.actual196_one_five_eleven_fifteen_incoming
#print axioms P196.Actual196NongrowthAdjacency.TenFourSixteenNineReturnFrontier.actual196_ten_four_sixteen_nine_return_frontier
