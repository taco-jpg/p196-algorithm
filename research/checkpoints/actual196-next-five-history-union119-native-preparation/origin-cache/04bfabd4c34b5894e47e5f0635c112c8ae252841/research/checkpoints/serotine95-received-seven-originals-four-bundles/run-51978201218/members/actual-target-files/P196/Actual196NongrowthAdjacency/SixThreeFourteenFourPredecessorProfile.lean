import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.SixThreeFourteenFourPredecessorProfile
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

private theorem ng_0_0_three (x a h : Nat)
    (hc : NgCell x 0 0 3 a h) : x = 1 ∧ a = 0 ∧ h = 1 := by
  rcases hc with ⟨hx, ha, hh, hl, hu, he⟩
  omega

private theorem growing_head_three (x a h : Nat)
    (hg : GrowingHead x a h 3) : x = 12 ∧ a = 1 := by
  rcases hg with ⟨hx, ha, hh, he, hu⟩
  omega

private theorem ng_six
    (x a h : Nat)
    (hn : NgCell x (0) (0) (6) a h) :
    x = 3 ∧ a = 0 ∧ h = 0 := by
  rcases hn with ⟨_hx,_ha,_hh,_hl,_hu,_he⟩
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem growing_head_six (x a h : Nat)
    (hg : GrowingHead x a h 6) : x = 15 ∧ a = 1 := by
  rcases hg with ⟨_hx,_ha,_hh,_he,_hu⟩
  refine ⟨?_,?_⟩ <;> omega

private theorem growing_second_floor
    (x lo h u : Nat) (_hh : h ≤ 1) (hu : u = 12 ∨ u = 15) :
    u-10 ≤ (x+lo)%10 + (u+h)%10 := by
  have _hbase : 10 ≤ u ∧ u ≤ 18 := by
    rcases hu with rfl | rfl <;> decide
  have hdelay : (u+h)%10 = u-10+h := by omega
  rw [hdelay]
  omega

private theorem ng_0_0_10
    (x a b : Nat) (h : NgCell x 0 0 10 a b) :
    x = 5 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem growing_head_ten (x a b : Nat) (h : GrowingHead x a b 10) :
    x = 9 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _he, _ht⟩
  omega

private theorem ng_eighteen_second
    (x a b : Nat) (h : NgCell x 0 0 18 a b) :
    x = 9 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  omega

private theorem growing_head_small
    (x a b y : Nat) (hy0 : 1 ≤ y) (hy9 : y ≤ 9)
    (h : GrowingHead x a b y) :
    x = y+9 ∧ a = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _he, _ht⟩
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


private theorem ng_zero_one_fourteen
    (x a h : Nat) (hn : NgCell x 0 1 14 a h) :
    x = 17 ∧ a = 1 ∧ h = 0 := by
  rcases hn with ⟨_hx,_ha,_hh,_hl,_hu,_he⟩
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_zero_one_one
    (x a h : Nat) (hn : NgCell x 0 1 1 a h) :
    x = 10 ∧ a = 1 ∧ h = 1 := by
  rcases hn with ⟨_hx,_ha,_hh,_hl,_hu,_he⟩
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_one_one_seventeen
    (x a h : Nat) (hn : NgCell x 1 1 17 a h) :
    x = 18 ∧ a = 1 ∧ h = 0 := by
  rcases hn with ⟨_hx,_ha,_hh,_hl,_hu,_he⟩
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem growing_ten_second
    (x a h j : Nat)
    (_hx : x ≤ 18) (_ha : a ≤ 1) (hh : h ≤ 1) (_hj : j ≤ 1)
    (_hl : a = (x+1)/10) (_hb : h = (x+j)/10)
    (_he : (x+1)%10 + (10+h)%10 = 10) :
    x = 18 ∧ a = 1 ∧ h = 1 := by
  have hhcase : h = 0 ∨ h = 1 := by omega
  rcases hhcase with rfl | rfl
  · simp only [Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at _he
    omega
  · simp only [Nat.reduceAdd,Nat.reduceMod] at _he
    refine ⟨?_,?_,rfl⟩ <;> omega

private theorem growing_eighteen_third
    (x a h j : Nat)
    (_hx : x ≤ 18) (_ha : a ≤ 1) (hh : h ≤ 1) (_hj : j ≤ 1)
    (_hl : a = (x+1)/10) (_hb : h = (x+j)/10)
    (_he : (x+1)%10 + (18+h)%10 = 18) :
    x = 18 ∧ a = 1 ∧ h = 1 := by
  have hhcase : h = 0 ∨ h = 1 := by omega
  rcases hhcase with rfl | rfl
  · simp only [Nat.reduceAdd,Nat.reduceMod] at _he
    omega
  · simp only [Nat.reduceAdd,Nat.reduceMod] at _he
    refine ⟨?_,?_,rfl⟩ <;> omega

private theorem incoming_six_three_fourteen
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 6)
    (h1 : nextColumns p L 1 = 3)
    (h2 : nextColumns p L 2 = 14) :
    carry p L = 0 ∧ p 0 = 3 ∧ p 1 = 1 ∧ p 2 = 17 ∧
      carry p 1 = 0 ∧ carry p 2 = 0 ∧ carry p 3 = 1 ∧
      carry p (L-1) = 0 ∧ carry p (L-2) = 1 ∧ carry p (L-3) = 0 := by
  have hng : carry p L = 0 := by
    by_cases hn : carry p L = 0
    · exact hn
    have hbit := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    obtain ⟨hp0,hl1⟩ := growing_head_six _ _ _ (growing_head p L _ ha hg h0)
    have hh1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
    have he1 := growing_emission p L 1 ha (by omega) (by omega) hg
    change nextColumns p L 1 = (p 1 + carry p 1)%10 +
      (p 0 + carry p (L-1))%10 at he1
    rw [h1,hp0,hl1] at he1
    have hfloor := growing_second_floor (p 1) 1
      (carry p (L-1)) 15 hh1 (Or.inr rfl)
    omega
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by
    simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_six _ _ _
    (ng_cell p L 0 0 0 6 ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1,hl2,hh2⟩ := ng_0_0_three _ _ _
    (ng_cell p L 1 0 0 3 ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2,hl3,hh3⟩ := ng_zero_one_fourteen _ _ _
    (ng_cell p L 2 0 1 14 ha (by omega) hng hl2 hh2 h2)
  exact ⟨hng,hp0,hp1,hp2,hl1,hl2,hl3,hh1,hh2,hh3⟩

private theorem incoming_three_one_seventeen
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 3)
    (h1 : nextColumns p L 1 = 1)
    (h2 : nextColumns p L 2 = 17) :
    carry p L = 0 ∧ p 0 = 1 ∧ p 1 = 10 ∧ p 2 = 18 ∧
      carry p 1 = 0 ∧ carry p 2 = 1 ∧ carry p 3 = 1 ∧
      carry p (L-1) = 1 ∧ carry p (L-2) = 1 ∧ carry p (L-3) = 0 := by
  have hng : carry p L = 0 := by
    by_cases hn : carry p L = 0
    · exact hn
    have hbit := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    obtain ⟨hp0,hl1⟩ := growing_head_three _ _ _ (growing_head p L _ ha hg h0)
    have hh1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
    have he1 := growing_emission p L 1 ha (by omega) (by omega) hg
    change nextColumns p L 1 = (p 1 + carry p 1)%10 +
      (p 0 + carry p (L-1))%10 at he1
    rw [h1,hp0,hl1] at he1
    have hfloor := growing_second_floor (p 1) 1
      (carry p (L-1)) 12 hh1 (Or.inl rfl)
    omega
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by
    simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_0_0_three _ _ _
    (ng_cell p L 0 0 0 3 ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_one_one _ _ _
    (ng_cell p L 1 0 1 1 ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2,hl3,hh3⟩ := ng_one_one_seventeen _ _ _
    (ng_cell p L 2 1 1 17 ha (by omega) hng hl2 hh2 h2)
  exact ⟨hng,hp0,hp1,hp2,hl1,hl2,hl3,hh1,hh2,hh3⟩

private theorem incoming_one_ten_eighteen
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 1)
    (h1 : nextColumns p L 1 = 10)
    (h2 : nextColumns p L 2 = 18) :
    carry p L = 1 ∧ p 0 = 10 ∧ p 1 = 18 ∧ p 2 = 18 ∧
      carry p 1 = 1 ∧ carry p 2 = 1 ∧ carry p 3 = 1 ∧
      carry p (L-1) = 1 ∧ carry p (L-2) = 1 := by
  have hg : carry p L = 1 := by
    have hbit := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hn : carry p L ≠ 0 := by
      intro hz
      exact nongrowing_impossible p L ha hz h0
    omega
  obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 1 (by decide) (by decide)
    (growing_head p L _ ha hg h0)
  change p 0 = 10 at hp0
  have hlow1 : carry p 2 = (p 1+1)/10 := by
    simpa only [hl1] using
      (folded_carry_transition p L 1 (by omega) ha.2.2.2.1).1
  have hhigh1 : carry p (L-1) = (p 1+carry p (L-2))/10 :=
    high_transition p L 1 ha (by omega)
  have he1 := growing_emission p L 1 ha (by omega) (by omega) hg
  change nextColumns p L 1 = (p 1+carry p 1)%10 +
    (p 0+carry p (L-1))%10 at he1
  rw [h1,hp0,hl1] at he1
  obtain ⟨hp1,hl2,hh1⟩ := growing_ten_second
    (p 1) (carry p 2) (carry p (L-1)) (carry p (L-2))
    (ha.2.2.1 1 (by omega))
    (carry_bounded p L ha.2.2.1 2 (by omega))
    (carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1))
    (carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2))
    hlow1 hhigh1 he1.symm
  have hlow2 : carry p 3 = (p 2+1)/10 := by
    simpa only [hl2] using
      (folded_carry_transition p L 2 (by omega) ha.2.2.2.1).1
  have hhigh2 : carry p (L-2) = (p 2+carry p (L-3))/10 :=
    high_transition p L 2 ha (by omega)
  have he2 := growing_emission p L 2 ha (by omega) (by omega) hg
  change nextColumns p L 2 = (p 2+carry p 2)%10 +
    (p 1+carry p (L-2))%10 at he2
  rw [h2,hp1,hl2] at he2
  obtain ⟨hp2,hl3,hh2⟩ := growing_eighteen_third
    (p 2) (carry p 3) (carry p (L-2)) (carry p (L-3))
    (ha.2.2.1 2 (by omega))
    (carry_bounded p L ha.2.2.1 3 (by omega))
    (carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2))
    (carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3))
    hlow2 hhigh2 he2.symm
  exact ⟨hg,hp0,hp1,hp2,hl1,hl2,hl3,hh1,hh2⟩

private theorem incoming_ten_eighteen_eighteen
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 10)
    (h1 : nextColumns p L 1 = 18)
    (h2 : nextColumns p L 2 = 18) :
    carry p L = 0 ∧ p 0 = 5 ∧ p 1 = 9 ∧ p 2 = 9 ∧
      carry p 1 = 0 ∧ carry p 2 = 0 ∧ carry p 3 = 0 ∧
      carry p (L-1) = 0 ∧ carry p (L-2) = 0 ∧ carry p (L-3) = 0 := by
  have hng : carry p L = 0 := by
    by_cases hn : carry p L = 0
    · exact hn
    have hbit := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    obtain ⟨hp0,hl1,hh1⟩ := growing_head_ten _ _ _ (growing_head p L _ ha hg h0)
    have he1 := growing_emission p L 1 ha (by omega) (by omega) hg
    change nextColumns p L 1 = (p 1+carry p 1)%10 +
      (p 0+carry p (L-1))%10 at he1
    rw [h1,hp0,hl1,hh1] at he1
    simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at he1
    omega
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by
    simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_0_0_10 _ _ _
    (ng_cell p L 0 0 0 10 ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1,hl2,hh2⟩ := ng_eighteen_second _ _ _
    (ng_cell p L 1 0 0 18 ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2,hl3,hh3⟩ := ng_eighteen_second _ _ _
    (ng_cell p L 2 0 0 18 ha (by omega) hng hl2 hh2 h2)
  exact ⟨hng,hp0,hp1,hp2,hl1,hl2,hl3,hh1,hh2,hh3⟩

theorem actual196_six_three_fourteen_four_predecessor_profile
    (k W : Nat) (d : Nat → Nat)
    (hk : 4 ≤ k) (hcanon : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)
    (h0 : columnSum d W 0 = 6)
    (h1 : columnSum d W 1 = 3)
    (h2 : columnSum d W 2 = 14) :
    7 ≤ W ∧ ∃ r s u v : Nat → Nat, ∃ h : Nat, h ≤ 1 ∧
        Canonical (orbit 196 (k-1)) r W ∧
        Admissible W (columnSum r W) ∧
        carry (columnSum r W) W = 0 ∧
        nextWidth (columnSum r W) W = W ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum r W) W i = columnSum d W i) ∧
        [(columnSum r W) 0,(columnSum r W) 1,(columnSum r W) 2] = [3,1,17] ∧
        [carry (columnSum r W) 0,carry (columnSum r W) 1,carry (columnSum r W) 2,carry (columnSum r W) 3] = [0,0,0,1] ∧
        [carry (columnSum r W) W,carry (columnSum r W) (W-1),carry (columnSum r W) (W-2),carry (columnSum r W) (W-3)] = [0,0,1,0] ∧
        Canonical (orbit 196 (k-2)) s W ∧
        Admissible W (columnSum s W) ∧
        carry (columnSum s W) W = 0 ∧
        nextWidth (columnSum s W) W = W ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum s W) W i = columnSum r W i) ∧
        [(columnSum s W) 0,(columnSum s W) 1,(columnSum s W) 2] = [1,10,18] ∧
        [carry (columnSum s W) 0,carry (columnSum s W) 1,carry (columnSum s W) 2,carry (columnSum s W) 3] = [0,0,1,1] ∧
        [carry (columnSum s W) W,carry (columnSum s W) (W-1),carry (columnSum s W) (W-2),carry (columnSum s W) (W-3)] = [0,1,1,0] ∧
        Canonical (orbit 196 (k-3)) u (W-1) ∧
        Admissible (W-1) (columnSum u (W-1)) ∧
        carry (columnSum u (W-1)) (W-1) = 1 ∧
        nextWidth (columnSum u (W-1)) (W-1) = W ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum u (W-1)) (W-1) i = columnSum s W i) ∧
        [(columnSum u (W-1)) 0,(columnSum u (W-1)) 1,(columnSum u (W-1)) 2] = [10,18,18] ∧
        [carry (columnSum u (W-1)) 0,carry (columnSum u (W-1)) 1,carry (columnSum u (W-1)) 2,carry (columnSum u (W-1)) 3] = [0,1,1,1] ∧
        [carry (columnSum u (W-1)) (W-1),carry (columnSum u (W-1)) ((W-1)-1),carry (columnSum u (W-1)) ((W-1)-2),carry (columnSum u (W-1)) ((W-1)-3)] = [1,1,1,h] ∧
        Canonical (orbit 196 (k-4)) v (W-1) ∧
        Admissible (W-1) (columnSum v (W-1)) ∧
        carry (columnSum v (W-1)) (W-1) = 0 ∧
        nextWidth (columnSum v (W-1)) (W-1) = (W-1) ∧
        (∀ i : Nat, i < (W-1) →
          nextColumns (columnSum v (W-1)) (W-1) i = columnSum u (W-1) i) ∧
        [(columnSum v (W-1)) 0,(columnSum v (W-1)) 1,(columnSum v (W-1)) 2] = [5,9,9] ∧
        [carry (columnSum v (W-1)) 0,carry (columnSum v (W-1)) 1,carry (columnSum v (W-1)) 2,carry (columnSum v (W-1)) 3] = [0,0,0,0] ∧
        [carry (columnSum v (W-1)) (W-1),carry (columnSum v (W-1)) ((W-1)-1),carry (columnSum v (W-1)) ((W-1)-2),carry (columnSum v (W-1)) ((W-1)-3)] = [0,0,0,0] := by
  have hW5 : 5 ≤ W := by
    by_cases hfour : W = 4
    · have hs := columnSum_symmetric d W 1 (by omega)
      have hi : W-1-1 = 2 := by omega
      rw [hi,h1,h2] at hs
      omega
    · omega
  obtain ⟨r,L,hr,har,hL,hrwidth,hrcols⟩ :=
    actual_predecessor k W d (by omega) hcanon hW5
  obtain ⟨hrng,hr0,hr1,hr2,hrl1,hrl2,hrl3,hrh1,hrh2,hrh3⟩ :=
    incoming_six_three_fourteen (columnSum r L) L har hL
      ((hrcols 0 (by omega)).trans h0)
      ((hrcols 1 (by omega)).trans h1)
      ((hrcols 2 (by omega)).trans h2)
  have hLW : L = W := by
    simpa only [nextWidth,if_pos hrng] using hrwidth
  subst L
  have hW6 : 6 ≤ W := by
    by_cases hfive : W = 5
    · have heven := har.2.2.2.2 2 (by omega) (by omega)
      rw [hr2] at heven
      omega
    · omega
  have hW7 : 7 ≤ W := by
    by_cases hsix : W = 6
    · have hi : W-3 = 3 := by omega
      rw [hi] at hrh3
      omega
    · omega
  obtain ⟨s,N,hs,has,hN,hswidth,hscols⟩ :=
    actual_predecessor (k-1) W r (by omega) hr hW5
  obtain ⟨hsng,hs0,hs1,hs2,hsl1,hsl2,hsl3,hsh1,hsh2,hsh3⟩ :=
    incoming_three_one_seventeen (columnSum s N) N has hN
      ((hscols 0 (by omega)).trans hr0)
      ((hscols 1 (by omega)).trans hr1)
      ((hscols 2 (by omega)).trans hr2)
  have hNW : N = W := by
    simpa only [nextWidth,if_pos hsng] using hswidth
  subst N
  have htime2 : (k-1)-1 = k-2 := by omega
  rw [htime2] at hs
  obtain ⟨u,P,hu,hau,hP,huwidth,hucols⟩ :=
    actual_predecessor (k-2) W s (by omega) hs hW5
  obtain ⟨hug,hu0,hu1,hu2,hul1,hul2,hul3,huh1,huh2⟩ :=
    incoming_one_ten_eighteen (columnSum u P) P hau hP
      ((hucols 0 (by omega)).trans hs0)
      ((hucols 1 (by omega)).trans hs1)
      ((hucols 2 (by omega)).trans hs2)
  have hPplus : P+1 = W := by
    simpa only [nextWidth,if_neg (by omega : carry (columnSum u P) P ≠ 0)] using huwidth
  have hPW : P = W-1 := by omega
  subst P
  have htime3 : (k-2)-1 = k-3 := by omega
  rw [htime3] at hu
  obtain ⟨v,Q,hv,hav,hQ,hvwidth,hvcols⟩ :=
    actual_predecessor (k-3) (W-1) u (by omega) hu (by omega)
  obtain ⟨hvng,hv0,hv1,hv2,hvl1,hvl2,hvl3,hvh1,hvh2,hvh3⟩ :=
    incoming_ten_eighteen_eighteen (columnSum v Q) Q hav hQ
      ((hvcols 0 (by omega)).trans hu0)
      ((hvcols 1 (by omega)).trans hu1)
      ((hvcols 2 (by omega)).trans hu2)
  have hQW : Q = W-1 := by
    simpa only [nextWidth,if_pos hvng] using hvwidth
  subst Q
  have htime4 : (k-3)-1 = k-4 := by omega
  rw [htime4] at hv
  have hh : carry (columnSum u (W-1)) ((W-1)-3) ≤ 1 :=
    carry_bounded (columnSum u (W-1)) (W-1) hau.2.2.1
      ((W-1)-3) (Nat.sub_le (W-1) 3)
  have hrl0 : carry (columnSum r W) 0 = 0 := rfl
  have hrp : [(columnSum r W) 0,(columnSum r W) 1,(columnSum r W) 2] = [3,1,17] := by
    simp only [hr0,hr1,hr2]
  have hrl : [carry (columnSum r W) 0,carry (columnSum r W) 1,carry (columnSum r W) 2,carry (columnSum r W) 3] = [0,0,0,1] := by
    simp only [hrl0,hrl1,hrl2,hrl3]
  have hrh : [carry (columnSum r W) W,carry (columnSum r W) (W-1),carry (columnSum r W) (W-2),carry (columnSum r W) (W-3)] = [0,0,1,0] := by
    simp only [hrng,hrh1,hrh2,hrh3]
  have hsl0 : carry (columnSum s W) 0 = 0 := rfl
  have hsp : [(columnSum s W) 0,(columnSum s W) 1,(columnSum s W) 2] = [1,10,18] := by
    simp only [hs0,hs1,hs2]
  have hsl : [carry (columnSum s W) 0,carry (columnSum s W) 1,carry (columnSum s W) 2,carry (columnSum s W) 3] = [0,0,1,1] := by
    simp only [hsl0,hsl1,hsl2,hsl3]
  have hsh : [carry (columnSum s W) W,carry (columnSum s W) (W-1),carry (columnSum s W) (W-2),carry (columnSum s W) (W-3)] = [0,1,1,0] := by
    simp only [hsng,hsh1,hsh2,hsh3]
  have hul0 : carry (columnSum u (W-1)) 0 = 0 := rfl
  have hup : [(columnSum u (W-1)) 0,(columnSum u (W-1)) 1,(columnSum u (W-1)) 2] = [10,18,18] := by
    simp only [hu0,hu1,hu2]
  have hul : [carry (columnSum u (W-1)) 0,carry (columnSum u (W-1)) 1,carry (columnSum u (W-1)) 2,carry (columnSum u (W-1)) 3] = [0,1,1,1] := by
    simp only [hul0,hul1,hul2,hul3]
  have huh : [carry (columnSum u (W-1)) (W-1),carry (columnSum u (W-1)) ((W-1)-1),carry (columnSum u (W-1)) ((W-1)-2),carry (columnSum u (W-1)) ((W-1)-3)] = [1,1,1,carry (columnSum u (W-1)) ((W-1)-3)] := by
    simp only [hug,huh1,huh2]
  have hvl0 : carry (columnSum v (W-1)) 0 = 0 := rfl
  have hvp : [(columnSum v (W-1)) 0,(columnSum v (W-1)) 1,(columnSum v (W-1)) 2] = [5,9,9] := by
    simp only [hv0,hv1,hv2]
  have hvl : [carry (columnSum v (W-1)) 0,carry (columnSum v (W-1)) 1,carry (columnSum v (W-1)) 2,carry (columnSum v (W-1)) 3] = [0,0,0,0] := by
    simp only [hvl0,hvl1,hvl2,hvl3]
  have hvh : [carry (columnSum v (W-1)) (W-1),carry (columnSum v (W-1)) ((W-1)-1),carry (columnSum v (W-1)) ((W-1)-2),carry (columnSum v (W-1)) ((W-1)-3)] = [0,0,0,0] := by
    simp only [hvng,hvh1,hvh2,hvh3]
  exact ⟨hW7,r,s,u,v,carry (columnSum u (W-1)) ((W-1)-3),hh,
    hr,har,hrng,hrwidth,hrcols,hrp,hrl,hrh,
    hs,has,hsng,hswidth,hscols,hsp,hsl,hsh,
    hu,hau,hug,huwidth,hucols,hup,hul,huh,
    hv,hav,hvng,hvwidth,hvcols,hvp,hvl,hvh⟩

#print axioms P196.Actual196NongrowthAdjacency.SixThreeFourteenFourPredecessorProfile.actual196_six_three_fourteen_four_predecessor_profile

end P196.Actual196NongrowthAdjacency.SixThreeFourteenFourPredecessorProfile
