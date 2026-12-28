import P196.Foundations.LychrelDigitSums
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction
import P196.Actual196NongrowthAdjacency.ZeroArmHighSecondChainObstruction

/-!
SOURCE_ONLY_UNCOMPILED. Actual [10,13,16] forces fourth column9 and
returns through three SAME-width nongrowing predecessors to [1,6,14,9].
The existing actual [1,6,14] lower bound selects the fourth-cell wrap.
Every predecessor is canonical at its exact preceding clock, with full
column joins and carry vectors. No occurrence or global closure is claimed.
-/

namespace P196.Actual196NongrowthAdjacency.TenThirteenSixteenReturnFrontier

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

private theorem ng_one_zero_eighteen
    (x a b : Nat) (h : NgCell x 1 0 18 a b) :
    x = 8 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨hx,ha,hb,hl,hh,he⟩
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_zero_one_eight
    (x a b : Nat) (h : NgCell x 0 1 8 a b) :
    x = 14 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨hx,ha,hb,hl,hh,he⟩
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl <;>
    refine ⟨by omega,by omega,by omega⟩

private theorem five_six_delayed_third_upper
    (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    (1+9*a+b)%10 ≤ 2 := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl <;> decide

private theorem ng_zero_one_sixteen
    (x a b : Nat) (h : NgCell x 0 1 16 a b) :
    x = 18 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx,ha,hb,_hl,_hh,_he⟩
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl <;>
    refine ⟨by omega,by omega,by omega⟩

private theorem ng_high_zero_input_le_nine
    (x lo y a b : Nat) (h : NgCell x lo 0 y a b) : x ≤ 9 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  omega

private theorem ng_zero_one_bounded_input_le_fourteen
    (x y a b : Nat) (h : NgCell x 0 1 y a b) (hy : y ≤ 9) :
    x ≤ 14 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  omega

private theorem ng_one_zero_actual_lower_selects_wrap
    (x y a b : Nat) (h : NgCell x 1 0 y a b)
    (hx : 8 ≤ x) (hy : y ≤ 14) :
    x = 9 ∧ a = 1 ∧ b = 0 ∧ y = 9 := by
  rcases h with ⟨_hx,ha,_hb,_hl,_hh,_he⟩
  have ha01 : a = 0 ∨ a = 1 := by omega
  rcases ha01 with rfl | rfl
  all_goals refine ⟨by omega,by omega,by omega,by omega⟩

private theorem ng_zero_one_nine_input
    (y a b : Nat) (h : NgCell 9 0 1 y a b) :
    y = 9 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  refine ⟨by omega,by omega,by omega⟩

private theorem ng_one_zero_nine_input
    (y a b : Nat) (h : NgCell 9 1 0 y a b) :
    y = 9 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  refine ⟨by omega,by omega,by omega⟩

private theorem five_six_eighteen_forces_nongrowing
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 5) (h1 : nextColumns p L 1 = 6)
    (h2 : nextColumns p L 2 = 18) :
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
  have hab : a ≤ 1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hbb : b ≤ 1 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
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
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 = (p 2+carry p 2)%10+(p 1+b)%10 at he2
  rw [h2,hs1.1,hl2] at he2
  have hm := Nat.mod_lt (p 2+a) (by decide : 0 < 10)
  have hr := five_six_delayed_third_upper a b hab hbb
  omega

private theorem incoming_ten_thirteen_sixteen_prefix
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 10) (h1 : nextColumns p L 1 = 13)
    (h2 : nextColumns p L 2 = 16) :
    carry p L = 0 ∧ nextWidth p L = L ∧
    p 0 = 5 ∧ p 1 = 6 ∧ p 2 = 18 ∧
    carry p 1 = 0 ∧ carry p 2 = 0 ∧ carry p 3 = 1 ∧
    carry p (L-1) = 0 ∧ carry p (L-2) = 1 ∧ carry p (L-3) = 0 := by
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
  obtain ⟨hp2,hl3,hh3⟩ := ng_zero_one_sixteen _ _ _
    (ng_cell p L 2 0 1 16 ha (by omega) hng hl2 hh2 h2)
  exact ⟨hng,by simp only [nextWidth,if_pos hng],
    hp0,hp1,hp2,hl1,hl2,hl3,hh1,hh2,hh3⟩

private theorem incoming_five_six_eighteen_prefix
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 5) (h1 : nextColumns p L 1 = 6)
    (h2 : nextColumns p L 2 = 18) :
    carry p L = 0 ∧ nextWidth p L = L ∧
    p 0 = 2 ∧ p 1 = 13 ∧ p 2 = 8 ∧
    carry p 1 = 0 ∧ carry p 2 = 1 ∧ carry p 3 = 0 ∧
    carry p (L-1) = 1 ∧ carry p (L-2) = 0 ∧ carry p (L-3) = 1 := by
  have hng := five_six_eighteen_forces_nongrowing p L ha hL h0 h1 h2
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
  obtain ⟨hp2,hl3,hh3⟩ := ng_one_zero_eighteen _ _ _
    (ng_cell p L 2 1 0 18 ha (by omega) hng hl2 hh2 h2)
  exact ⟨hng,by simp only [nextWidth,if_pos hng],
    hp0,hp1,hp2,hl1,hl2,hl3,hh1,hh2,hh3⟩

private theorem incoming_two_thirteen_eight_prefix
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 2) (h1 : nextColumns p L 1 = 13)
    (h2 : nextColumns p L 2 = 8) :
    carry p L = 0 ∧ nextWidth p L = L ∧
    p 0 = 1 ∧ p 1 = 6 ∧ p 2 = 14 ∧
    carry p 1 = 0 ∧ carry p 2 = 0 ∧ carry p 3 = 1 ∧
    carry p (L-1) = 0 ∧ carry p (L-2) = 1 ∧ carry p (L-3) = 0 := by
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
  obtain ⟨hp2,hl3,hh3⟩ := ng_zero_one_eight _ _ _
    (ng_cell p L 2 0 1 8 ha (by omega) hng hl2 hh2 h2)
  exact ⟨hng,by simp only [nextWidth,if_pos hng],
    hp0,hp1,hp2,hl1,hl2,hl3,hh1,hh2,hh3⟩

private theorem preceding_clock_lt
    (k : Nat) (hk : 0 < k) : k-1 < k := by
  omega

/-- The full actual return; the fourth column is selected without a fourth premise. -/
theorem actual196_ten_thirteen_sixteen_return_frontier
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 13)
    (h2 : columnSum d W 2 = 16) :
    columnSum d W 3 = 9 ∧
    0 < k ∧ 0 < k-1 ∧ 0 < (k-1)-1 ∧
    k-1 < k ∧ (k-1)-1 < k-1 ∧ ((k-1)-1)-1 < (k-1)-1 ∧
    ((k-1)-1)-1 < k ∧
    ∃ p q r : Nat → Nat,
      Canonical (orbit 196 (k-1)) p W ∧
      Canonical (orbit 196 ((k-1)-1)) q W ∧
      Canonical (orbit 196 (((k-1)-1)-1)) r W ∧
      Admissible W (columnSum p W) ∧
      Admissible W (columnSum q W) ∧
      Admissible W (columnSum r W) ∧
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
      [columnSum p W 0,columnSum p W 1,columnSum p W 2,columnSum p W 3] =
        [5,6,18,9] ∧
      [carry (columnSum p W) 0,carry (columnSum p W) 1,carry (columnSum p W) 2,
        carry (columnSum p W) 3,carry (columnSum p W) 4] = [0,0,0,1,1] ∧
      [carry (columnSum p W) W,carry (columnSum p W) (W-1),
        carry (columnSum p W) (W-2),carry (columnSum p W) (W-3),
        carry (columnSum p W) (W-4)] = [0,0,1,0,0] ∧
      [columnSum q W 0,columnSum q W 1,columnSum q W 2,columnSum q W 3] =
        [2,13,8,9] ∧
      [carry (columnSum q W) 0,carry (columnSum q W) 1,carry (columnSum q W) 2,
        carry (columnSum q W) 3,carry (columnSum q W) 4] = [0,0,1,0,0] ∧
      [carry (columnSum q W) W,carry (columnSum q W) (W-1),
        carry (columnSum q W) (W-2),carry (columnSum q W) (W-3),
        carry (columnSum q W) (W-4)] = [0,1,0,1,1] ∧
      [columnSum r W 0,columnSum r W 1,columnSum r W 2,columnSum r W 3] =
        [1,6,14,9] ∧
      [carry (columnSum r W) 0,carry (columnSum r W) 1,carry (columnSum r W) 2,
        carry (columnSum r W) 3,carry (columnSum r W) 4] = [0,0,0,1,1] ∧
      [carry (columnSum r W) W,carry (columnSum r W) (W-1),
        carry (columnSum r W) (W-2),carry (columnSum r W) (W-3),
        carry (columnSum r W) (W-4)] = [0,0,1,0,0] := by
  have hfit0 : 0 < W := Nat.lt_of_lt_of_le (by decide : 0 < 5) hW
  have hfit1 : 1 < W := Nat.lt_of_lt_of_le (by decide : 1 < 5) hW
  have hfit2 : 2 < W := Nat.lt_of_lt_of_le (by decide : 2 < 5) hW
  have hfit3 : 3 < W := Nat.lt_of_lt_of_le (by decide : 3 < 5) hW
  have hk := actual_positive_clock k W d hcanon hW
  obtain ⟨p,Lp,hpcanon,hpa,hLp,hpnext,hpjoin⟩ :=
    actual_predecessor k W d hk hcanon hW
  obtain ⟨hpng,hpwidth,hp0,hp1,hp2,hpl1,hpl2,hpl3,hph1,hph2,hph3⟩ :=
    incoming_ten_thirteen_sixteen_prefix (columnSum p Lp) Lp hpa hLp
      ((hpjoin 0 hfit0).trans h0) ((hpjoin 1 hfit1).trans h1)
      ((hpjoin 2 hfit2).trans h2)
  have hLpW : Lp = W := hpwidth.symm.trans hpnext
  subst Lp
  have hkp := actual_positive_clock (k-1) W p hpcanon hW
  obtain ⟨q,Lq,hqcanon,hqa,hLq,hqnext,hqjoin⟩ :=
    actual_predecessor (k-1) W p hkp hpcanon hW
  obtain ⟨hqng,hqwidth,hq0,hq1,hq2,hql1,hql2,hql3,hqh1,hqh2,hqh3⟩ :=
    incoming_five_six_eighteen_prefix (columnSum q Lq) Lq hqa hLq
      ((hqjoin 0 hfit0).trans hp0) ((hqjoin 1 hfit1).trans hp1)
      ((hqjoin 2 hfit2).trans hp2)
  have hLqW : Lq = W := hqwidth.symm.trans hqnext
  subst Lq
  have hkq := actual_positive_clock ((k-1)-1) W q hqcanon hW
  obtain ⟨r,Lr,hrcanon,hra,hLr,hrnext,hrjoin⟩ :=
    actual_predecessor ((k-1)-1) W q hkq hqcanon hW
  obtain ⟨hrng,hrwidth,hr0,hr1,hr2,hrl1,hrl2,hrl3,hrh1,hrh2,hrh3⟩ :=
    incoming_two_thirteen_eight_prefix (columnSum r Lr) Lr hra hLr
      ((hrjoin 0 hfit0).trans hq0) ((hrjoin 1 hfit1).trans hq1)
      ((hrjoin 2 hfit2).trans hq2)
  have hLrW : Lr = W := hrwidth.symm.trans hrnext
  subst Lr
  have hpcell := ng_cell (columnSum p W) W 3 1 0 (columnSum d W 3)
    hpa hfit3 hpng hpl3 hph3 (hpjoin 3 hfit3)
  have hp3upper := ng_high_zero_input_le_nine _ _ _ _ _ hpcell
  have hqcell := ng_cell (columnSum q W) W 3 0 1 (columnSum p W 3)
    hqa hfit3 hqng hql3 hqh3 (hqjoin 3 hfit3)
  have hq3upper := ng_zero_one_bounded_input_le_fourteen _ _ _ _ hqcell hp3upper
  have hrcell := ng_cell (columnSum r W) W 3 1 0 (columnSum q W 3)
    hra hfit3 hrng hrl3 hrh3 (hrjoin 3 hfit3)
  have hr3lower :=
    ZeroArmHighSecondChainObstruction.actual196_one_six_fourteen_fourth_ge_eight
      (((k-1)-1)-1) W r hrcanon hW hr0 hr1 hr2
  obtain ⟨hr3,hrl4,hrh4,hq3⟩ :=
    ng_one_zero_actual_lower_selects_wrap _ _ _ _ hrcell hr3lower hq3upper
  have hqcell' : NgCell 9 0 1 (columnSum p W 3)
      (carry (columnSum q W) 4) (carry (columnSum q W) (W-4)) := by
    simpa only [hq3] using hqcell
  obtain ⟨hp3,hql4,hqh4⟩ := ng_zero_one_nine_input _ _ _ hqcell'
  have hpcell' : NgCell 9 1 0 (columnSum d W 3)
      (carry (columnSum p W) 4) (carry (columnSum p W) (W-4)) := by
    simpa only [hp3] using hpcell
  obtain ⟨hd3,hpl4,hph4⟩ := ng_one_zero_nine_input _ _ _ hpcell'
  have hklt := preceding_clock_lt k hk
  have hkplt := preceding_clock_lt (k-1) hkp
  have hkqlt := preceding_clock_lt ((k-1)-1) hkq
  have hkreturn : ((k-1)-1)-1 < k :=
    Nat.lt_trans hkqlt (Nat.lt_trans hkplt hklt)
  refine ⟨hd3,hk,hkp,hkq,hklt,hkplt,hkqlt,hkreturn,p,q,r,
    hpcanon,hqcanon,hrcanon,hpa,hqa,hra,hpnext,hqnext,hrnext,
    hpjoin,hqjoin,hrjoin,hpng,hqng,hrng,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [hp0,hp1,hp2,hp3]
  · have hl0 : carry (columnSum p W) 0 = 0 := rfl
    simp only [hl0,hpl1,hpl2,hpl3,hpl4]
  · simp only [hpng,hph1,hph2,hph3,hph4]
  · simp only [hq0,hq1,hq2,hq3]
  · have hl0 : carry (columnSum q W) 0 = 0 := rfl
    simp only [hl0,hql1,hql2,hql3,hql4]
  · simp only [hqng,hqh1,hqh2,hqh3,hqh4]
  · simp only [hr0,hr1,hr2,hr3]
  · have hl0 : carry (columnSum r W) 0 = 0 := rfl
    simp only [hl0,hrl1,hrl2,hrl3,hrl4]
  · simp only [hrng,hrh1,hrh2,hrh3,hrh4]

/-- In particular, fourth2 and fourth11 are excluded by the exact fourth9 selection. -/
theorem actual196_ten_thirteen_sixteen_fourth_eq_nine
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 13)
    (h2 : columnSum d W 2 = 16) :
    columnSum d W 3 = 9 := by
  exact (actual196_ten_thirteen_sixteen_return_frontier
    k W d hcanon hW h0 h1 h2).1

end P196.Actual196NongrowthAdjacency.TenThirteenSixteenReturnFrontier

#print axioms P196.Actual196NongrowthAdjacency.TenThirteenSixteenReturnFrontier.actual196_ten_thirteen_sixteen_return_frontier
#print axioms P196.Actual196NongrowthAdjacency.TenThirteenSixteenReturnFrontier.actual196_ten_thirteen_sixteen_fourth_eq_nine
