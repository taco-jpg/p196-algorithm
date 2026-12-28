import P196.Foundations.LychrelDigitSums
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
SOURCE_ONLY_UNCOMPILED. The actual [10,4,3,9] return obstruction.
Twenty utility/scalar declarations are literal accepted Task42 donor reuse.
The new proofs retain both fourth9/14 histories until the final actual bound.
No orbit occurrence or resolution of P196 is asserted by this checkpoint.
-/

namespace P196.Actual196NongrowthAdjacency.TenFourThreeNineObstruction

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

private theorem one_five_second_scalar
    (x a b : Nat) (_hx : x ≤ 18) (_ha : a ≤ 1) (_hb : b ≤ 1)
    (_ht : a = (x+b)/10)
    (_he : 5 = (x+1)%10 + (10+a)%10) :
    x = 4+9*a := by omega

private theorem one_five_ten_third_scalar
    (x a b c : Nat) (_hx : x ≤ 18)
    (_ha : a ≤ 1) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (_ht : b = (x+c)/10)
    (_he : 10 = (x+a)%10+(4+9*a+b)%10) :
    x = 6+9*b := by
  have haCases : a = 0 ∨ a = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases haCases with rfl | rfl <;>
    rcases hbCases with rfl | rfl <;> omega

private theorem growing_ten_four_second_scalar
    (x a : Nat) (_hx : x ≤ 18) (_ha : a ≤ 1)
    (_ht : 1 = (x+a)/10) (_he : 4 = x%10) :
    x = 14 := by omega

private theorem ng_zero_one_two
    (x a b : Nat) (h : NgCell x 0 1 2 a b) :
    x = 11 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx,_ha,_hb,hl,hh,he⟩
  have hx : x = 11 := by omega
  have ha : a = 1 := by
    simpa only [hx,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv] using hl
  have hb : b = 0 := by omega
  exact ⟨hx,ha,hb⟩

private theorem ng_zero_one_zero
    (x a b : Nat) (h : NgCell x 0 1 0 a b) :
    x = 10 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx,_ha,_hb,hl,hh,he⟩
  have hx : x = 10 := by omega
  have ha : a = 1 := by
    simpa only [hx,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv] using hl
  have hb : b = 0 := by omega
  exact ⟨hx,ha,hb⟩

private theorem one_five_ten_reflected_ge_five
    (b c : Nat) (hb : b ≤ 1) (hc : c ≤ 1) :
    5 ≤ (6+9*b+c)%10 := by
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases hbCases with hb0 | hb1
  · rw [hb0]
    omega
  · rw [hb1]
    omega

/-- Every physical incoming [1,5,10] row has fourth column at least5. -/
theorem admissible_one_five_ten_fourth_ge_five
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 1) (h1 : nextColumns p L 1 = 5)
    (h2 : nextColumns p L 2 = 10) :
    5 ≤ nextColumns p L 3 := by
  have hbL := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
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
  have hback1 := high_transition p L 1 ha (by omega)
  change a = (p 1+b)/10 at hback1
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 = (p 1+carry p 1)%10+(p 0+a)%10 at he1
  rw [h1,hp0,hl1] at he1
  have hp1 := one_five_second_scalar (p 1) a b
    (ha.2.2.1 1 (by omega)) hab hbb hback1 he1
  have hl2 : carry p 2 = a := by
    change (p 1+carry p 1)/10 = a
    rw [hp1,hl1]
    omega
  have hback2 := high_transition p L 2 ha (by omega)
  change b = (p 2+c)/10 at hback2
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 = (p 2+carry p 2)%10+(p 1+b)%10 at he2
  rw [h2,hp1,hl2] at he2
  have hp2 := one_five_ten_third_scalar (p 2) a b c
    (ha.2.2.1 2 (by omega)) hab hbb hcb hback2 he2
  have hl3 : carry p 3 = b := by
    change (p 2+carry p 2)/10 = b
    rw [hp2,hl2]
    omega
  have he3 := growing_emission p L 3 ha (by decide) (by omega) hg
  change nextColumns p L 3 = (p 3+carry p 3)%10+(p 2+c)%10 at he3
  rw [hp2,hl3] at he3
  have hreflect := one_five_ten_reflected_ge_five b c hbb hcb
  omega

/-- The lower bound is transported through the SAME actual canonical predecessor. -/
theorem actual196_one_five_ten_fourth_ge_five
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 1) (h1 : columnSum d W 1 = 5)
    (h2 : columnSum d W 2 = 10) :
    5 ≤ columnSum d W 3 := by
  obtain ⟨p,L,hp,ha,hL,hnext,hjoin⟩ := actual_predecessor
    k W d (actual_positive_clock k W d hcanon hW) hcanon hW
  have hbound := admissible_one_five_ten_fourth_ge_five (columnSum p L) L ha hL
    ((hjoin 0 (by omega)).trans h0) ((hjoin 1 (by omega)).trans h1)
    ((hjoin 2 (by omega)).trans h2)
  rw [hjoin 3 (by omega)] at hbound
  exact hbound

private theorem ten_four_three_forces_nongrowing
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 10) (h1 : nextColumns p L 1 = 4)
    (h2 : nextColumns p L 2 = 3) :
    carry p L = 0 := by
  by_cases hn : carry p L = 0
  · exact hn
  · apply False.elim
    have hbound := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    have hh := growing_head p L 10 ha hg h0
    rcases hh with ⟨hx0,hl1b,hh1b,he0,ht0⟩
    have hp0 : p 0 = 9 := by omega
    have hl1 : carry p 1 = 0 := by omega
    have hh1 : carry p (L-1) = 1 := by omega
    let b := carry p (L-2)
    have hb : b ≤ 1 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
    have hback1 := high_transition p L 1 ha (by omega)
    change carry p (L-1) = (p 1+b)/10 at hback1
    rw [hh1] at hback1
    have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
    change nextColumns p L 1 = (p 1+carry p 1)%10+(p 0+carry p (L-1))%10 at he1
    simp only [h1,hp0,hl1,hh1,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at he1
    have hp1 := growing_ten_four_second_scalar (p 1) b
      (ha.2.2.1 1 (by omega)) hb hback1 he1
    have hl2 : carry p 2 = 1 := by
      change (p 1+carry p 1)/10 = 1
      rw [hp1,hl1]
    have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
    change nextColumns p L 2 = (p 2+carry p 2)%10+(p 1+b)%10 at he2
    rw [h2,hp1,hl2] at he2
    have hright : 4 ≤ (14+b)%10 := by omega
    omega

private theorem ng_zero_one_nine_wrap
    (x a b : Nat) (h : NgCell x 0 1 9 a b) :
    x = 9+5*a ∧ b = 1 := by
  rcases h with ⟨hx,ha,hb,hl,hh,he⟩
  have haCases : a = 0 ∨ a = 1 := by omega
  rcases haCases with ha0 | ha1
  all_goals constructor <;> omega

private theorem ng_one_zero_one
    (x a b : Nat) (h : NgCell x 1 0 1 a b) :
    x = 0 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨hx,ha,hb,hl,hh,he⟩
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_zero_zero_nine_plus_five
    (x a b e : Nat) (he : e ≤ 1) (h : NgCell x 0 0 (9+5*e) a b) :
    x = 4+3*e ∧ a = 0 ∧ b = 1-e := by
  obtain ⟨hx,ha,hb⟩ := ng_zero_zero x (9+5*e) a b h
  have heCases : e = 0 ∨ e = 1 := by omega
  rcases heCases with he0 | he1
  all_goals refine ⟨?_,ha,?_⟩ <;> omega

private theorem ng_one_zero_four_plus_three
    (x a b e : Nat) (he : e ≤ 1) (h : NgCell x 1 0 (4+3*e) a b) :
    x = 1+2*e ∧ a = 0 ∧ b = 1-e := by
  rcases h with ⟨hx,ha,hb,hl,hh,hemit⟩
  have heCases : e = 0 ∨ e = 1 := by omega
  rcases heCases with he0 | he1
  all_goals refine ⟨?_,?_,?_⟩ <;> omega

private theorem incoming_ten_four_three_nine_profile
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 10) (h1 : nextColumns p L 1 = 4)
    (h2 : nextColumns p L 2 = 3) (h3 : nextColumns p L 3 = 9) :
    ∃ e : Nat, e ≤ 1 ∧ carry p L = 0 ∧
      [p 0,p 1,p 2,p 3] = [5,2,1,9+5*e] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,0,0,0,e] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] =
        [0,0,0,1,1] := by
  have hng := ten_four_three_forces_nongrowing p L ha hL h0 h1 h2
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 10 _ _
    (ng_cell p L 0 0 0 10 ha (by omega) hng rfl hh0 h0)
  have hp0' : p 0 = 5 := by simpa only [Nat.reduceDiv] using hp0
  have hh1' : carry p (L-1) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_zero _ 4 _ _
    (ng_cell p L 1 0 0 4 ha (by omega) hng hl1 hh1' h1)
  have hp1' : p 1 = 2 := by simpa only [Nat.reduceDiv] using hp1
  have hh2' : carry p (L-2) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh2
  obtain ⟨hp2,hl3,hh3⟩ := ng_zero_zero _ 3 _ _
    (ng_cell p L 2 0 0 3 ha (by omega) hng hl2 hh2' h2)
  have hp2' : p 2 = 1 := by simpa only [Nat.reduceDiv] using hp2
  have hh3' : carry p (L-3) = 1 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh3
  have hc3 := ng_cell p L 3 0 1 9 ha (by omega) hng hl3 hh3' h3
  change NgCell (p 3) 0 1 9 (carry p 4) (carry p (L-4)) at hc3
  obtain ⟨hp3,hh4⟩ := ng_zero_one_nine_wrap _ _ _ hc3
  have he : carry p 4 ≤ 1 := carry_bounded p L ha.2.2.1 4 (by omega)
  have hl0 : carry p 0 = 0 := rfl
  refine ⟨carry p 4,he,hng,?_,?_,?_⟩
  · simp only [hp0',hp1',hp2',hp3]
  · simp only [hl0,hl1,hl2,hl3]
  · simp only [hng,hh1',hh2',hh3',hh4]

private theorem incoming_five_two_one_nine_plus_five_profile
    (p : Nat → Nat) (L e : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (he : e ≤ 1)
    (h0 : nextColumns p L 0 = 5) (h1 : nextColumns p L 1 = 2)
    (h2 : nextColumns p L 2 = 1) (h3 : nextColumns p L 3 = 9+5*e) :
    carry p L = 0 ∧
      [p 0,p 1,p 2,p 3] = [2,11,0,4+3*e] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,0,1,0,0] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] =
        [0,1,0,0,1-e] := by
  have hng := five_two_forces_nongrowing p L ha hL h0 h1
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 5 _ _
    (ng_cell p L 0 0 0 5 ha (by omega) hng rfl hh0 h0)
  have hp0' : p 0 = 2 := by simpa only [Nat.reduceDiv] using hp0
  have hh1' : carry p (L-1) = 1 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1
  have hc1 := ng_cell p L 1 0 1 2 ha (by omega) hng hl1 hh1' h1
  change NgCell (p 1) 0 1 2 (carry p 2) (carry p (L-2)) at hc1
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_one_two _ _ _ hc1
  have hc2 := ng_cell p L 2 1 0 1 ha (by omega) hng hl2 hh2 h2
  change NgCell (p 2) 1 0 1 (carry p 3) (carry p (L-3)) at hc2
  obtain ⟨hp2,hl3,hh3⟩ := ng_one_zero_one _ _ _ hc2
  have hc3 := ng_cell p L 3 0 0 (9+5*e) ha (by omega) hng hl3 hh3 h3
  change NgCell (p 3) 0 0 (9+5*e) (carry p 4) (carry p (L-4)) at hc3
  obtain ⟨hp3,hl4,hh4⟩ := ng_zero_zero_nine_plus_five _ _ _ e he hc3
  have hl0 : carry p 0 = 0 := rfl
  refine ⟨hng,?_,?_,?_⟩
  · simp only [hp0',hp1,hp2,hp3]
  · simp only [hl0,hl1,hl2,hl3,hl4]
  · simp only [hng,hh1',hh2,hh3,hh4]

private theorem incoming_two_eleven_zero_four_plus_three_profile
    (p : Nat → Nat) (L e : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (he : e ≤ 1)
    (h0 : nextColumns p L 0 = 2) (h1 : nextColumns p L 1 = 11)
    (h2 : nextColumns p L 2 = 0) (h3 : nextColumns p L 3 = 4+3*e) :
    carry p L = 0 ∧
      [p 0,p 1,p 2,p 3] = [1,5,10,1+2*e] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,0,0,1,0] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] =
        [0,0,1,0,1-e] := by
  have hng := two_eleven_small_third_forces_nongrowing p L 0 ha hL (by decide) h0 h1 h2
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 2 _ _
    (ng_cell p L 0 0 0 2 ha (by omega) hng rfl hh0 h0)
  have hp0' : p 0 = 1 := by simpa only [Nat.reduceDiv] using hp0
  have hh1' : carry p (L-1) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_zero _ 11 _ _
    (ng_cell p L 1 0 0 11 ha (by omega) hng hl1 hh1' h1)
  have hp1' : p 1 = 5 := by simpa only [Nat.reduceDiv] using hp1
  have hh2' : carry p (L-2) = 1 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh2
  have hc2 := ng_cell p L 2 0 1 0 ha (by omega) hng hl2 hh2' h2
  change NgCell (p 2) 0 1 0 (carry p 3) (carry p (L-3)) at hc2
  obtain ⟨hp2,hl3,hh3⟩ := ng_zero_one_zero _ _ _ hc2
  have hc3 := ng_cell p L 3 1 0 (4+3*e) ha (by omega) hng hl3 hh3 h3
  change NgCell (p 3) 1 0 (4+3*e) (carry p 4) (carry p (L-4)) at hc3
  obtain ⟨hp3,hl4,hh4⟩ := ng_one_zero_four_plus_three _ _ _ e he hc3
  have hl0 : carry p 0 = 0 := rfl
  refine ⟨hng,?_,?_,?_⟩
  · simp only [hp0',hp1',hp2,hp3]
  · simp only [hl0,hl1,hl2,hl3,hl4]
  · simp only [hng,hh1',hh2',hh3,hh4]

private theorem terminal_small_fourth_contradiction
    (e : Nat) (he : e ≤ 1) (hbound : 5 ≤ 1+2*e) : False := by
  omega

/-- All three predecessor rows are SAME actual rows; both e bits end below the bound5. -/
theorem actual196_ten_four_three_nine_impossible
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 4)
    (h2 : columnSum d W 2 = 3) (h3 : columnSum d W 3 = 9) :
    False := by
  have hk := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hcanP,haP,hL,hnextP,hjoinP⟩ := actual_predecessor k W d hk hcanon hW
  obtain ⟨e,he,hngP,hpreP,_hlowP,_hhighP⟩ :=
    incoming_ten_four_three_nine_profile (columnSum p L) L haP hL
      ((hjoinP 0 (by omega)).trans h0) ((hjoinP 1 (by omega)).trans h1)
      ((hjoinP 2 (by omega)).trans h2) ((hjoinP 3 (by omega)).trans h3)
  have hLW : L = W := by
    simpa only [nextWidth,hngP,if_pos rfl] using hnextP
  subst L
  have hp := hpreP
  simp only [List.cons.injEq,and_true] at hp
  have hkP := actual_positive_clock (k-1) W p hcanP hW
  obtain ⟨q,M,hcanQ,haQ,hM,hnextQ,hjoinQ⟩ :=
    actual_predecessor (k-1) W p hkP hcanP hW
  obtain ⟨hngQ,hpreQ,_hlowQ,_hhighQ⟩ :=
    incoming_five_two_one_nine_plus_five_profile (columnSum q M) M e haQ hM he
      ((hjoinQ 0 (by omega)).trans hp.1) ((hjoinQ 1 (by omega)).trans hp.2.1)
      ((hjoinQ 2 (by omega)).trans hp.2.2.1) ((hjoinQ 3 (by omega)).trans hp.2.2.2)
  have hMW : M = W := by
    simpa only [nextWidth,hngQ,if_pos rfl] using hnextQ
  subst M
  have hq := hpreQ
  simp only [List.cons.injEq,and_true] at hq
  have hkQ := actual_positive_clock ((k-1)-1) W q hcanQ hW
  obtain ⟨r,N,hcanR,haR,hN,hnextR,hjoinR⟩ :=
    actual_predecessor ((k-1)-1) W q hkQ hcanQ hW
  obtain ⟨hngR,hpreR,_hlowR,_hhighR⟩ :=
    incoming_two_eleven_zero_four_plus_three_profile (columnSum r N) N e haR hN he
      ((hjoinR 0 (by omega)).trans hq.1) ((hjoinR 1 (by omega)).trans hq.2.1)
      ((hjoinR 2 (by omega)).trans hq.2.2.1) ((hjoinR 3 (by omega)).trans hq.2.2.2)
  have hNW : N = W := by
    simpa only [nextWidth,hngR,if_pos rfl] using hnextR
  subst N
  have hr := hpreR
  simp only [List.cons.injEq,and_true] at hr
  have hbound := actual196_one_five_ten_fourth_ge_five
    (((k-1)-1)-1) W r hcanR hW hr.1 hr.2.1 hr.2.2.1
  have hsmall : 5 ≤ 1+2*e := by
    simpa only [hr.2.2.2] using hbound
  exact terminal_small_fourth_contradiction e he hsmall

end P196.Actual196NongrowthAdjacency.TenFourThreeNineObstruction

#print axioms P196.Actual196NongrowthAdjacency.TenFourThreeNineObstruction.admissible_one_five_ten_fourth_ge_five
#print axioms P196.Actual196NongrowthAdjacency.TenFourThreeNineObstruction.actual196_one_five_ten_fourth_ge_five
#print axioms P196.Actual196NongrowthAdjacency.TenFourThreeNineObstruction.actual196_ten_four_three_nine_impossible
