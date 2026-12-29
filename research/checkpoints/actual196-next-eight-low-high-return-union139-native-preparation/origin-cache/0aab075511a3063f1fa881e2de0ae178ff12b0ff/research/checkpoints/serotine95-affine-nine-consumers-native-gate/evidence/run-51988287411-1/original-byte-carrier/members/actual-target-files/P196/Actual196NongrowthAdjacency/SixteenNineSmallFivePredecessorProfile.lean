import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.SixteenNineSmallFivePredecessorProfile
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

private theorem nongrowing_outer_scalar
    (x y : Nat) (hx : 0 < x)
    (hback : (x + y) / 10 = 0)
    (hout : x % 10 + (x + y) % 10 = 1) : False := by
  omega

private theorem nongrowing_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p)
    (hng : carry p L = 0) (hzero : nextColumns p L 0 = 1) : False := by
  have hc0 : carry p 0 = 0 := rfl
  have hback := (folded_carry_transition p L 0 ha.1 ha.2.2.2.1).2
  have hback' : (p 0 + carry p (L - 1)) / 10 = 0 := by
    simpa only [Nat.sub_zero, hng] using hback.symm
  have he := folded_emission_no_overflow p L 0 ha.1 ha.2.2.2.1 hng
  have hout : p 0 % 10 + (p 0 + carry p (L - 1)) % 10 = 1 := by
    simpa only [Nat.sub_zero, hc0, Nat.add_zero] using he.symm.trans hzero
  exact nongrowing_outer_scalar (p 0) (carry p (L - 1)) ha.2.1 hback' hout


private theorem ng_zero_zero
    (x y a b : Nat) (hn : NgCell x 0 0 y a b) :
    x = y/2 ∧ a = 0 ∧ b = y%2 := by
  rcases hn with ⟨_hx,_ha,_hb,_hl,_hu,_he⟩
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_zero_one_small
    (x u a b : Nat) (_huBound : u ≤ 7) (hn : NgCell x 0 1 u a b) :
    x = 10+u/2 ∧ a = 1 ∧ b = u%2 := by
  rcases hn with ⟨_hx,_ha,_hb,_hl,_hu,_he⟩
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_eight_four_third
    (x u a b : Nat) (_huBound : u ≤ 7) (hn : NgCell x 0 0 (10+u/2) a b) :
    x = 5+u/4 ∧ a = 0 ∧ b = (u/2)%2 := by
  rcases hn with ⟨_hx,_ha,_hb,_hl,_hu,_he⟩
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_five_six_third
    (x t a b : Nat) (_htBound : t ≤ 1) (hn : NgCell x 0 0 (5+t) a b) :
    x = 2+t ∧ a = 0 ∧ b = 1-t := by
  rcases hn with ⟨_hx,_ha,_hb,_hl,_hu,_he⟩
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_two_three_third
    (x t a b : Nat) (_htBound : t ≤ 1) (hn : NgCell x 0 1 (2+t) a b) :
    x = 11 ∧ a = 1 ∧ b = t := by
  rcases hn with ⟨_hx,_ha,_hb,_hl,_hu,_he⟩
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem growing_second_floor_thirteen_seventeen
    (x lo h q : Nat) (_hh : h ≤ 1) (hq : q = 13 ∨ q = 17) :
    q-10 ≤ (x+lo)%10 + (q+h)%10 := by
  have _hbase : 10 ≤ q ∧ q ≤ 18 := by
    rcases hq with rfl | rfl <;> decide
  have hdelay : (q+h)%10 = q-10+h := by omega
  rw [hdelay]
  omega

private theorem growing_second_zero_remainder
    (x a h b q : Nat) (_hx : x ≤ 18) (_ha : a ≤ 1)
    (_hh : h ≤ 1) (_hb : b ≤ 1) (hq : q = 10 ∨ q = 11)
    (_hl : a = (x+1)/10) (_hback : h = (x+b)/10)
    (_hout : (x+1)%10 + (q+h)%10 = q-10) :
    x = 9 ∧ a = 1 ∧ h = 0 ∧ b = 0 := by
  have hhcase : h = 0 ∨ h = 1 := by omega
  rcases hq with rfl | rfl <;> rcases hhcase with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceSub] at _hout
  all_goals
    refine ⟨?_,?_,?_,?_⟩ <;> omega

private theorem growing_one_zero_eleven_third
    (x a h : Nat) (_hx : x ≤ 18) (_ha : a ≤ 1) (_hh : h ≤ 1)
    (_hl : a = (x+1)/10) (_hback : 0 = (x+h)/10)
    (_hout : (x+1)%10 + 9 = 11) :
    x = 1 ∧ a = 0 := by
  refine ⟨?_,?_⟩ <;> omega

private theorem incoming_sixteen_nine_small
    (p : Nat → Nat) (L u : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hu : u ≤ 7) (h0 : nextColumns p L 0 = 16)
    (h1 : nextColumns p L 1 = 9) (h2 : nextColumns p L 2 = u) :
    carry p L = 0 ∧ p 0 = 8 ∧ p 1 = 4 ∧ p 2 = 10+u/2 ∧
      carry p 1 = 0 ∧ carry p 2 = 0 ∧ carry p 3 = 1 ∧
      carry p (L-1) = 0 ∧ carry p (L-2) = 1 ∧ carry p (L-3) = u%2 := by
  have hng : carry p L = 0 := by
    by_cases hn : carry p L = 0
    · exact hn
    have hbit := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    have he := growing_outer_at_most_ten p L ha hg
    omega
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 16 _ _
    (ng_cell p L 0 0 0 16 ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_zero _ 9 _ _
    (ng_cell p L 1 0 0 9 ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2,hl3,hh3⟩ := ng_zero_one_small _ u _ _ hu
    (ng_cell p L 2 0 1 u ha (by omega) hng hl2 hh2 h2)
  exact ⟨hng,hp0,hp1,hp2,hl1,hl2,hl3,hh1,hh2,hh3⟩

private theorem incoming_eight_four
    (p : Nat → Nat) (L u : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hu : u ≤ 7) (h0 : nextColumns p L 0 = 8)
    (h1 : nextColumns p L 1 = 4) (h2 : nextColumns p L 2 = 10+u/2) :
    carry p L = 0 ∧ p 0 = 4 ∧ p 1 = 2 ∧ p 2 = 5+u/4 ∧
      carry p 1 = 0 ∧ carry p 2 = 0 ∧ carry p 3 = 0 ∧
      carry p (L-1) = 0 ∧ carry p (L-2) = 0 ∧ carry p (L-3) = (u/2)%2 := by
  have hng : carry p L = 0 := by
    by_cases hn : carry p L = 0
    · exact hn
    have hbit := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    obtain ⟨hp0,_hl1⟩ := growing_head_small _ _ _ 8 (by decide) (by decide)
      (growing_head p L 8 ha hg h0)
    have hh1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
    have he1 := growing_emission p L 1 ha (by omega) (by omega) hg
    change nextColumns p L 1 = (p 1+carry p 1)%10 + (p 0+carry p (L-1))%10 at he1
    rw [h1,hp0] at he1
    have hfloor := growing_second_floor_thirteen_seventeen
      (p 1) (carry p 1) (carry p (L-1)) 17 hh1 (Or.inr rfl)
    omega
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 8 _ _
    (ng_cell p L 0 0 0 8 ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_zero _ 4 _ _
    (ng_cell p L 1 0 0 4 ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2,hl3,hh3⟩ := ng_eight_four_third _ u _ _ hu
    (ng_cell p L 2 0 0 (10+u/2) ha (by omega) hng hl2 hh2 h2)
  exact ⟨hng,hp0,hp1,hp2,hl1,hl2,hl3,hh1,hh2,hh3⟩

private theorem incoming_four_two
    (p : Nat → Nat) (L t : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (ht : t ≤ 1) (h0 : nextColumns p L 0 = 4)
    (h1 : nextColumns p L 1 = 2) (h2 : nextColumns p L 2 = 5+t) :
    carry p L = 0 ∧ p 0 = 2 ∧ p 1 = 1 ∧ p 2 = 2+t ∧
      carry p 1 = 0 ∧ carry p 2 = 0 ∧ carry p 3 = 0 ∧
      carry p (L-1) = 0 ∧ carry p (L-2) = 0 ∧ carry p (L-3) = 1-t := by
  have hng : carry p L = 0 := by
    by_cases hn : carry p L = 0
    · exact hn
    have hbit := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    obtain ⟨hp0,_hl1⟩ := growing_head_small _ _ _ 4 (by decide) (by decide)
      (growing_head p L 4 ha hg h0)
    have hh1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
    have he1 := growing_emission p L 1 ha (by omega) (by omega) hg
    change nextColumns p L 1 = (p 1+carry p 1)%10 + (p 0+carry p (L-1))%10 at he1
    rw [h1,hp0] at he1
    have hfloor := growing_second_floor_thirteen_seventeen
      (p 1) (carry p 1) (carry p (L-1)) 13 hh1 (Or.inl rfl)
    omega
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 4 _ _
    (ng_cell p L 0 0 0 4 ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_zero _ 2 _ _
    (ng_cell p L 1 0 0 2 ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2,hl3,hh3⟩ := ng_five_six_third _ t _ _ ht
    (ng_cell p L 2 0 0 (5+t) ha (by omega) hng hl2 hh2 h2)
  exact ⟨hng,hp0,hp1,hp2,hl1,hl2,hl3,hh1,hh2,hh3⟩

private theorem incoming_two_one
    (p : Nat → Nat) (L t : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (ht : t ≤ 1) (h0 : nextColumns p L 0 = 2)
    (h1 : nextColumns p L 1 = 1) (h2 : nextColumns p L 2 = 2+t) :
    carry p L = 0 ∧ p 0 = 1 ∧ p 1 = 0 ∧ p 2 = 11 ∧
      carry p 1 = 0 ∧ carry p 2 = 0 ∧ carry p 3 = 1 ∧
      carry p (L-1) = 0 ∧ carry p (L-2) = 1 ∧ carry p (L-3) = t := by
  have hng : carry p L = 0 := by
    by_cases hn : carry p L = 0
    · exact hn
    have hbit := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 2 (by decide) (by decide)
      (growing_head p L 2 ha hg h0)
    have hh1b := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
    have hh2b := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
    have hl2b := carry_bounded p L ha.2.2.1 2 (by omega)
    have hl2 : carry p 2 = (p 1+1)/10 := by
      simpa only [hl1] using (folded_carry_transition p L 1 (by omega) ha.2.2.2.1).1
    have ht1 := high_transition p L 1 ha (by omega)
    have he1 := growing_emission p L 1 ha (by omega) (by omega) hg
    change nextColumns p L 1 = (p 1+carry p 1)%10 + (p 0+carry p (L-1))%10 at he1
    rw [h1,hp0,hl1] at he1
    obtain ⟨hp1,_hl2,_hh1,hh2⟩ := growing_second_zero_remainder
      (p 1) (carry p 2) (carry p (L-1)) (carry p (L-2)) 11
      (ha.2.2.1 1 (by omega)) hl2b hh1b hh2b (Or.inr rfl) hl2 ht1 he1.symm
    have he2 := growing_emission p L 2 ha (by omega) (by omega) hg
    change nextColumns p L 2 = (p 2+carry p 2)%10 + (p 1+carry p (L-2))%10 at he2
    rw [h2,hp1,hh2] at he2
    simp only [Nat.add_zero,Nat.reduceMod] at he2
    omega
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 2 _ _
    (ng_cell p L 0 0 0 2 ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_zero _ 1 _ _
    (ng_cell p L 1 0 0 1 ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2,hl3,hh3⟩ := ng_two_three_third _ t _ _ ht
    (ng_cell p L 2 0 1 (2+t) ha (by omega) hng hl2 hh2 h2)
  exact ⟨hng,hp0,hp1,hp2,hl1,hl2,hl3,hh1,hh2,hh3⟩

private theorem incoming_one_zero_eleven
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 1)
    (h1 : nextColumns p L 1 = 0) (h2 : nextColumns p L 2 = 11) :
    carry p L = 1 ∧ p 0 = 10 ∧ p 1 = 9 ∧ p 2 = 1 ∧
      carry p 1 = 1 ∧ carry p 2 = 1 ∧ carry p 3 = 0 ∧
      carry p (L-1) = 0 ∧ carry p (L-2) = 0 := by
  have hg : carry p L = 1 := by
    have hbit := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    by_cases hn : carry p L = 0
    · exact (nongrowing_impossible p L ha hn h0).elim
    · omega
  obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 1 (by decide) (by decide)
    (growing_head p L 1 ha hg h0)
  have hh1b := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hh2b := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hl2b := carry_bounded p L ha.2.2.1 2 (by omega)
  have hl2 : carry p 2 = (p 1+1)/10 := by
    simpa only [hl1] using (folded_carry_transition p L 1 (by omega) ha.2.2.2.1).1
  have ht1 := high_transition p L 1 ha (by omega)
  have he1 := growing_emission p L 1 ha (by omega) (by omega) hg
  change nextColumns p L 1 = (p 1+carry p 1)%10 + (p 0+carry p (L-1))%10 at he1
  rw [h1,hp0,hl1] at he1
  obtain ⟨hp1,hl2',hh1,hh2⟩ := growing_second_zero_remainder
    (p 1) (carry p 2) (carry p (L-1)) (carry p (L-2)) 10
    (ha.2.2.1 1 (by omega)) hl2b hh1b hh2b (Or.inl rfl) hl2 ht1 he1.symm
  have hh3b := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have hl3b := carry_bounded p L ha.2.2.1 3 (by omega)
  have hl3 : carry p 3 = (p 2+1)/10 := by
    simpa only [hl2'] using (folded_carry_transition p L 2 (by omega) ha.2.2.2.1).1
  have ht2 : 0 = (p 2+carry p (L-3))/10 := by
    simpa only [hh2] using high_transition p L 2 ha (by omega)
  have he2 := growing_emission p L 2 ha (by omega) (by omega) hg
  change nextColumns p L 2 = (p 2+carry p 2)%10 + (p 1+carry p (L-2))%10 at he2
  rw [h2,hp1,hl2',hh2] at he2
  simp only [Nat.add_zero,Nat.reduceMod] at he2
  obtain ⟨hp2,hl3'⟩ := growing_one_zero_eleven_third
    (p 2) (carry p 3) (carry p (L-3))
    (ha.2.2.1 2 (by omega)) hl3b hh3b hl3 ht2 he2.symm
  exact ⟨hg,hp0,hp1,hp2,hl1,hl2',hl3',hh1,hh2⟩

theorem actual196_sixteen_nine_small_five_predecessor_profile
    (k W u : Nat) (d : Nat → Nat)
    (hk : 5 ≤ k) (hcanon : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)
    (hu : u ≤ 7) (h0 : columnSum d W 0 = 16)
    (h1 : columnSum d W 1 = 9) (h2 : columnSum d W 2 = u) :
    7 ≤ W ∧ ∃ r s t v z : Nat → Nat, ∃ h : Nat, h ≤ 1 ∧
        Canonical (orbit 196 (k-1)) r W ∧
        Admissible W (columnSum r W) ∧
        carry (columnSum r W) W = 0 ∧
        nextWidth (columnSum r W) W = W ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum r W) W i = columnSum d W i) ∧
        [(columnSum r W) 0,(columnSum r W) 1,(columnSum r W) 2] = [8,4,10+u/2] ∧
        [carry (columnSum r W) 0,carry (columnSum r W) 1,carry (columnSum r W) 2,carry (columnSum r W) 3] = [0,0,0,1] ∧
        [carry (columnSum r W) W,carry (columnSum r W) (W-1),carry (columnSum r W) (W-2),carry (columnSum r W) (W-3)] = [0,0,1,u%2] ∧
        Canonical (orbit 196 (k-2)) s W ∧
        Admissible W (columnSum s W) ∧
        carry (columnSum s W) W = 0 ∧
        nextWidth (columnSum s W) W = W ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum s W) W i = columnSum r W i) ∧
        [(columnSum s W) 0,(columnSum s W) 1,(columnSum s W) 2] = [4,2,5+u/4] ∧
        [carry (columnSum s W) 0,carry (columnSum s W) 1,carry (columnSum s W) 2,carry (columnSum s W) 3] = [0,0,0,0] ∧
        [carry (columnSum s W) W,carry (columnSum s W) (W-1),carry (columnSum s W) (W-2),carry (columnSum s W) (W-3)] = [0,0,0,(u/2)%2] ∧
        Canonical (orbit 196 (k-3)) t W ∧
        Admissible W (columnSum t W) ∧
        carry (columnSum t W) W = 0 ∧
        nextWidth (columnSum t W) W = W ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum t W) W i = columnSum s W i) ∧
        [(columnSum t W) 0,(columnSum t W) 1,(columnSum t W) 2] = [2,1,2+u/4] ∧
        [carry (columnSum t W) 0,carry (columnSum t W) 1,carry (columnSum t W) 2,carry (columnSum t W) 3] = [0,0,0,0] ∧
        [carry (columnSum t W) W,carry (columnSum t W) (W-1),carry (columnSum t W) (W-2),carry (columnSum t W) (W-3)] = [0,0,0,1-u/4] ∧
        Canonical (orbit 196 (k-4)) v W ∧
        Admissible W (columnSum v W) ∧
        carry (columnSum v W) W = 0 ∧
        nextWidth (columnSum v W) W = W ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum v W) W i = columnSum t W i) ∧
        [(columnSum v W) 0,(columnSum v W) 1,(columnSum v W) 2] = [1,0,11] ∧
        [carry (columnSum v W) 0,carry (columnSum v W) 1,carry (columnSum v W) 2,carry (columnSum v W) 3] = [0,0,0,1] ∧
        [carry (columnSum v W) W,carry (columnSum v W) (W-1),carry (columnSum v W) (W-2),carry (columnSum v W) (W-3)] = [0,0,1,u/4] ∧
        Canonical (orbit 196 (k-5)) z (W-1) ∧
        Admissible (W-1) (columnSum z (W-1)) ∧
        carry (columnSum z (W-1)) (W-1) = 1 ∧
        nextWidth (columnSum z (W-1)) (W-1) = W ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum z (W-1)) (W-1) i = columnSum v W i) ∧
        [(columnSum z (W-1)) 0,(columnSum z (W-1)) 1,(columnSum z (W-1)) 2] = [10,9,1] ∧
        [carry (columnSum z (W-1)) 0,carry (columnSum z (W-1)) 1,carry (columnSum z (W-1)) 2,carry (columnSum z (W-1)) 3] = [0,1,1,0] ∧
        [carry (columnSum z (W-1)) (W-1),carry (columnSum z (W-1)) ((W-1)-1),carry (columnSum z (W-1)) ((W-1)-2),carry (columnSum z (W-1)) ((W-1)-3)] = [1,0,0,h] := by
  have hW5 : 5 ≤ W := by
    by_cases hfour : W = 4
    · have hs := columnSum_symmetric d W 1 (by omega)
      have hi : W-1-1 = 2 := by omega
      rw [hi,h1,h2] at hs
      omega
    · omega
  have huQuarter : u/4 ≤ 1 := by omega
  obtain ⟨r,L,hr,har,hL,hrwidth,hrcols⟩ :=
    actual_predecessor k W d (by omega) hcanon hW5
  obtain ⟨hrng,hr0,hr1,hr2,hrl1,hrl2,hrl3,hrh1,hrh2,hrh3⟩ :=
    incoming_sixteen_nine_small (columnSum r L) L u har hL hu
      ((hrcols 0 (by omega)).trans h0)
      ((hrcols 1 (by omega)).trans h1)
      ((hrcols 2 (by omega)).trans h2)
  have hLW : W = L := by
    simpa only [nextWidth,if_pos hrng] using hrwidth.symm
  subst hLW
  obtain ⟨s,N,hs,has,hN,hswidth,hscols⟩ :=
    actual_predecessor (k-1) W r (by omega) hr hW5
  obtain ⟨hsng,hs0,hs1,hs2,hsl1,hsl2,hsl3,hsh1,hsh2,hsh3⟩ :=
    incoming_eight_four (columnSum s N) N u has hN hu
      ((hscols 0 (by omega)).trans hr0)
      ((hscols 1 (by omega)).trans hr1)
      ((hscols 2 (by omega)).trans hr2)
  have hNW : W = N := by
    simpa only [nextWidth,if_pos hsng] using hswidth.symm
  subst hNW
  have htime2 : (k-1)-1 = k-2 := by omega
  rw [htime2] at hs
  obtain ⟨t,P,ht,hat,hP,htwidth,htcols⟩ :=
    actual_predecessor (k-2) W s (by omega) hs hW5
  obtain ⟨htng,ht0,ht1,ht2,htl1,htl2,htl3,hth1,hth2,hth3⟩ :=
    incoming_four_two (columnSum t P) P (u/4) hat hP huQuarter
      ((htcols 0 (by omega)).trans hs0)
      ((htcols 1 (by omega)).trans hs1)
      ((htcols 2 (by omega)).trans hs2)
  have hPW : W = P := by
    simpa only [nextWidth,if_pos htng] using htwidth.symm
  subst hPW
  have htime3 : (k-2)-1 = k-3 := by omega
  rw [htime3] at ht
  obtain ⟨v,Q,hv,hav,hQ,hvwidth,hvcols⟩ :=
    actual_predecessor (k-3) W t (by omega) ht hW5
  obtain ⟨hvng,hv0,hv1,hv2,hvl1,hvl2,hvl3,hvh1,hvh2,hvh3⟩ :=
    incoming_two_one (columnSum v Q) Q (u/4) hav hQ huQuarter
      ((hvcols 0 (by omega)).trans ht0)
      ((hvcols 1 (by omega)).trans ht1)
      ((hvcols 2 (by omega)).trans ht2)
  have hQW : W = Q := by
    simpa only [nextWidth,if_pos hvng] using hvwidth.symm
  subst hQW
  have htime4 : (k-3)-1 = k-4 := by omega
  rw [htime4] at hv
  obtain ⟨z,R,hz,haz,hR,hzwidth,hzcols⟩ :=
    actual_predecessor (k-4) W v (by omega) hv hW5
  obtain ⟨hzg,hz0,hz1,hz2,hzl1,hzl2,hzl3,hzh1,hzh2⟩ :=
    incoming_one_zero_eleven (columnSum z R) R haz hR
      ((hzcols 0 (by omega)).trans hv0)
      ((hzcols 1 (by omega)).trans hv1)
      ((hzcols 2 (by omega)).trans hv2)
  have hRplus : R+1 = W := by
    simpa only [nextWidth,if_neg (by omega : carry (columnSum z R) R ≠ 0)] using hzwidth
  have hR6 : 6 ≤ R := by
    by_cases hfour : R = 4
    · have hsym := haz.2.2.2.1 1 (by omega)
      have hi : R-1-1 = 2 := by omega
      rw [hi,hz1,hz2] at hsym
      omega
    · by_cases hfive : R = 5
      · have heven := haz.2.2.2.2 2 (by omega) (by omega)
        rw [hz2] at heven
        omega
      · omega
  have hW7 : 7 ≤ W := by omega
  have hRW : R = W-1 := by omega
  subst hRW
  have htime5 : (k-4)-1 = k-5 := by omega
  rw [htime5] at hz
  have hh : carry (columnSum z (W-1)) ((W-1)-3) ≤ 1 :=
    carry_bounded (columnSum z (W-1)) (W-1) haz.2.2.1
      ((W-1)-3) (Nat.sub_le (W-1) 3)
  have hrl0 : carry (columnSum r W) 0 = 0 := rfl
  have hrp : [(columnSum r W) 0,(columnSum r W) 1,(columnSum r W) 2] = [8,4,10+u/2] := by
    simp only [hr0,hr1,hr2]
  have hrl : [carry (columnSum r W) 0,carry (columnSum r W) 1,carry (columnSum r W) 2,carry (columnSum r W) 3] = [0,0,0,1] := by
    simp only [hrl0,hrl1,hrl2,hrl3]
  have hrh : [carry (columnSum r W) W,carry (columnSum r W) (W-1),carry (columnSum r W) (W-2),carry (columnSum r W) (W-3)] = [0,0,1,u%2] := by
    simp only [hrng,hrh1,hrh2,hrh3]
  have hsl0 : carry (columnSum s W) 0 = 0 := rfl
  have hsp : [(columnSum s W) 0,(columnSum s W) 1,(columnSum s W) 2] = [4,2,5+u/4] := by
    simp only [hs0,hs1,hs2]
  have hsl : [carry (columnSum s W) 0,carry (columnSum s W) 1,carry (columnSum s W) 2,carry (columnSum s W) 3] = [0,0,0,0] := by
    simp only [hsl0,hsl1,hsl2,hsl3]
  have hsh : [carry (columnSum s W) W,carry (columnSum s W) (W-1),carry (columnSum s W) (W-2),carry (columnSum s W) (W-3)] = [0,0,0,(u/2)%2] := by
    simp only [hsng,hsh1,hsh2,hsh3]
  have htl0 : carry (columnSum t W) 0 = 0 := rfl
  have htp : [(columnSum t W) 0,(columnSum t W) 1,(columnSum t W) 2] = [2,1,2+u/4] := by
    simp only [ht0,ht1,ht2]
  have htl : [carry (columnSum t W) 0,carry (columnSum t W) 1,carry (columnSum t W) 2,carry (columnSum t W) 3] = [0,0,0,0] := by
    simp only [htl0,htl1,htl2,htl3]
  have hth : [carry (columnSum t W) W,carry (columnSum t W) (W-1),carry (columnSum t W) (W-2),carry (columnSum t W) (W-3)] = [0,0,0,1-u/4] := by
    simp only [htng,hth1,hth2,hth3]
  have hvl0 : carry (columnSum v W) 0 = 0 := rfl
  have hvp : [(columnSum v W) 0,(columnSum v W) 1,(columnSum v W) 2] = [1,0,11] := by
    simp only [hv0,hv1,hv2]
  have hvl : [carry (columnSum v W) 0,carry (columnSum v W) 1,carry (columnSum v W) 2,carry (columnSum v W) 3] = [0,0,0,1] := by
    simp only [hvl0,hvl1,hvl2,hvl3]
  have hvh : [carry (columnSum v W) W,carry (columnSum v W) (W-1),carry (columnSum v W) (W-2),carry (columnSum v W) (W-3)] = [0,0,1,u/4] := by
    simp only [hvng,hvh1,hvh2,hvh3]
  have hzl0 : carry (columnSum z (W-1)) 0 = 0 := rfl
  have hzp : [(columnSum z (W-1)) 0,(columnSum z (W-1)) 1,(columnSum z (W-1)) 2] = [10,9,1] := by
    simp only [hz0,hz1,hz2]
  have hzl : [carry (columnSum z (W-1)) 0,carry (columnSum z (W-1)) 1,carry (columnSum z (W-1)) 2,carry (columnSum z (W-1)) 3] = [0,1,1,0] := by
    simp only [hzl0,hzl1,hzl2,hzl3]
  have hzh : [carry (columnSum z (W-1)) (W-1),carry (columnSum z (W-1)) ((W-1)-1),carry (columnSum z (W-1)) ((W-1)-2),carry (columnSum z (W-1)) ((W-1)-3)] = [1,0,0,carry (columnSum z (W-1)) ((W-1)-3)] := by
    simp only [hzg,hzh1,hzh2]
  exact ⟨hW7,r,s,t,v,z,carry (columnSum z (W-1)) ((W-1)-3),hh,
    hr,har,hrng,hrwidth,hrcols,hrp,hrl,hrh,
    hs,has,hsng,hswidth,hscols,hsp,hsl,hsh,
    ht,hat,htng,htwidth,htcols,htp,htl,hth,
    hv,hav,hvng,hvwidth,hvcols,hvp,hvl,hvh,
    hz,haz,hzg,hzwidth,hzcols,hzp,hzl,hzh⟩

#print axioms P196.Actual196NongrowthAdjacency.SixteenNineSmallFivePredecessorProfile.actual196_sixteen_nine_small_five_predecessor_profile

end P196.Actual196NongrowthAdjacency.SixteenNineSmallFivePredecessorProfile
