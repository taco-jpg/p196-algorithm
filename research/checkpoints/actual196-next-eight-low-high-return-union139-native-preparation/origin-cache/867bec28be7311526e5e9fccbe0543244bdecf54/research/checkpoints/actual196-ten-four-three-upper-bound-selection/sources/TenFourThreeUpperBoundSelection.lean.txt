import P196.Actual196NongrowthAdjacency.TwoTenFifteenFourLowSecondSelection

/-!
SOURCE_ONLY_UNCOMPILED. Physical incoming [10,4,3] has fourth column at most17.
The full actual fourth4 history is preserved and strengthened by a=0 -> b=1.
Twelve utility declarations reuse accepted Task42 literally; the growth
exclusion is literal source-reviewed efe9 reuse. No global P196 result.
-/

namespace P196.Actual196NongrowthAdjacency.TenFourThreeUpperBoundSelection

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

private theorem ng_zero_zero
    (x y a b : Nat) (hn : NgCell x 0 0 y a b) :
    x = y/2 ∧ a = 0 ∧ b = y%2 := by
  rcases hn with ⟨_hx,_ha,_hb,_hl,_hu,_he⟩
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem growing_ten_four_second_scalar
    (x a : Nat) (_hx : x ≤ 18) (_ha : a ≤ 1)
    (_ht : 1 = (x+a)/10) (_he : 4 = x%10) :
    x = 14 := by omega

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

private theorem ng_zero_one_emission_le_seventeen
    (x y a b : Nat) (h : NgCell x 0 1 y a b) : y ≤ 17 := by
  rcases h with ⟨hx,ha,hb,hl,hh,he⟩
  have haCases : a = 0 ∨ a = 1 := by omega
  rcases haCases with ha0 | ha1
  all_goals omega

/-- Any admissible incoming [10,4,3] row has fourth column at most17. -/
theorem admissible_ten_four_three_fourth_le_seventeen
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 10) (h1 : nextColumns p L 1 = 4)
    (h2 : nextColumns p L 2 = 3) :
    nextColumns p L 3 ≤ 17 := by
  have hng := ten_four_three_forces_nongrowing p L ha hL h0 h1 h2
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨_hp0,hl1,hh1⟩ := ng_zero_zero _ 10 _ _
    (ng_cell p L 0 0 0 10 ha (by omega) hng rfl hh0 h0)
  have hh1' : carry p (L-1) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1
  obtain ⟨_hp1,hl2,hh2⟩ := ng_zero_zero _ 4 _ _
    (ng_cell p L 1 0 0 4 ha (by omega) hng hl1 hh1' h1)
  have hh2' : carry p (L-2) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh2
  obtain ⟨_hp2,hl3,hh3⟩ := ng_zero_zero _ 3 _ _
    (ng_cell p L 2 0 0 3 ha (by omega) hng hl2 hh2' h2)
  have hh3' : carry p (L-3) = 1 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh3
  have hc3 := ng_cell p L 3 0 1 (nextColumns p L 3)
    ha (by omega) hng hl3 hh3' rfl
  change NgCell (p 3) 0 1 (nextColumns p L 3)
    (carry p 4) (carry p (L-4)) at hc3
  exact ng_zero_one_emission_le_seventeen _ _ _ _ hc3

/-- Transport the physical upper bound through the SAME actual predecessor. -/
theorem actual196_ten_four_three_fourth_le_seventeen
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 4)
    (h2 : columnSum d W 2 = 3) :
    columnSum d W 3 ≤ 17 := by
  obtain ⟨p,L,hp,ha,hL,hnext,hjoin⟩ := actual_predecessor
    k W d (actual_positive_clock k W d hcanon hW) hcanon hW
  have hbound := admissible_ten_four_three_fourth_le_seventeen
    (columnSum p L) L ha hL
    ((hjoin 0 (by omega)).trans h0) ((hjoin 1 (by omega)).trans h1)
    ((hjoin 2 (by omega)).trans h2)
  rw [hjoin 3 (by omega)] at hbound
  exact hbound

private theorem low_second_middle_bit
    (a b : Nat) (hb : b ≤ 1)
    (hcut : a = 0 → b = 0 → False) :
    a = 0 → b = 1 := by
  intro ha0
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases hbCases with hb0 | hb1
  · exact False.elim (hcut ha0 hb0)
  · exact hb1

/-- Retain the entire SAME-history frontier and sharpen a=0 to b=c=1. -/
theorem actual196_two_ten_fifteen_four_low_second_full_selection
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 2) (h1 : columnSum d W 1 = 10)
    (h2 : columnSum d W 2 = 15) (h3 : columnSum d W 3 = 4) :
    10 ≤ k ∧ 8 ≤ W ∧
      ∃ p q : Nat → Nat, ∃ L a b c t : Nat,
        Canonical (orbit 196 (k-1)) p W ∧ Admissible W (columnSum p W) ∧
        k-1 < k ∧ carry (columnSum p W) W = 0 ∧
        nextWidth (columnSum p W) W = W ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum p W) W i = columnSum d W i) ∧
        [columnSum p W 0,columnSum p W 1,columnSum p W 2,columnSum p W 3] =
          [1,5,7,12] ∧
        [carry (columnSum p W) 0,carry (columnSum p W) 1,carry (columnSum p W) 2,
         carry (columnSum p W) 3,carry (columnSum p W) 4] = [0,0,0,0,1] ∧
        [carry (columnSum p W) W,carry (columnSum p W) (W-1),
         carry (columnSum p W) (W-2),carry (columnSum p W) (W-3),
         carry (columnSum p W) (W-4)] = [0,0,0,1,0] ∧
        Canonical (orbit 196 ((k-1)-1)) q L ∧ Admissible L (columnSum q L) ∧
        (k-1)-1 < k-1 ∧ 7 ≤ L ∧ L+1 = W ∧
        nextWidth (columnSum q L) L = W ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum q L) L i = columnSum p W i) ∧
        a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ t ≤ 1 ∧ carry (columnSum q L) L = 1 ∧
        [columnSum q L 0,columnSum q L 1,columnSum q L 2,columnSum q L 3] =
          [10,4+9*a,3+9*b,9+9*c] ∧
        [carry (columnSum q L) 0,carry (columnSum q L) 1,carry (columnSum q L) 2,
         carry (columnSum q L) 3,carry (columnSum q L) 4] = [0,1,a,b,c] ∧
        [carry (columnSum q L) L,carry (columnSum q L) (L-1),
         carry (columnSum q L) (L-2),carry (columnSum q L) (L-3),
         carry (columnSum q L) (L-4)] = [1,a,b,c,t] ∧
        b ≤ c ∧ t ≤ c ∧ (L = 7 → c = 1 ∧ t = b) ∧ (L = 8 → c = t) ∧ (a = 0 → c = 1) ∧ (a = 0 → b = 1) := by
  obtain ⟨hk10,hW8,p,q,L,a,b,c,t,hcanP,haP,hstrictP,hngP,hnextP,hjoinP,
    hpreP,hlowP,hhighP,hcanQ,haQ,hstrictQ,hL7,hplus,hnextQ,hjoinQ,
    hab,hbb,hcb,htb,hgQ,hpreQ,hlowQ,hhighQ,hbc,htc,h7,h8,hselectc⟩ :=
    TwoTenFifteenFourLowSecondSelection.actual196_two_ten_fifteen_four_low_second_selection
      k W d hcanon hW h0 h1 h2 h3
  have hcut : a = 0 → b = 0 → False := by
    intro ha0 hb0
    have hc1 := hselectc ha0
    have hq := hpreQ
    simp only [ha0,hb0,hc1,Nat.mul_zero,Nat.mul_one,Nat.add_zero,
      Nat.reduceAdd,List.cons.injEq,and_true] at hq
    have hbound := actual196_ten_four_three_fourth_le_seventeen
      ((k-1)-1) L q hcanQ (Nat.le_trans (by decide : 5 ≤ 7) hL7)
      hq.1 hq.2.1 hq.2.2.1
    have hbad : 18 ≤ 17 := by simpa only [hq.2.2.2] using hbound
    exact (by decide : ¬ (18 ≤ 17)) hbad
  have hselectb := low_second_middle_bit a b hbb hcut
  exact ⟨hk10,hW8,p,q,L,a,b,c,t,hcanP,haP,hstrictP,hngP,hnextP,hjoinP,
    hpreP,hlowP,hhighP,hcanQ,haQ,hstrictQ,hL7,hplus,hnextQ,hjoinQ,
    hab,hbb,hcb,htb,hgQ,hpreQ,hlowQ,hhighQ,hbc,htc,h7,h8,hselectc,hselectb⟩

end P196.Actual196NongrowthAdjacency.TenFourThreeUpperBoundSelection

#print axioms P196.Actual196NongrowthAdjacency.TenFourThreeUpperBoundSelection.admissible_ten_four_three_fourth_le_seventeen
#print axioms P196.Actual196NongrowthAdjacency.TenFourThreeUpperBoundSelection.actual196_ten_four_three_fourth_le_seventeen
#print axioms P196.Actual196NongrowthAdjacency.TenFourThreeUpperBoundSelection.actual196_two_ten_fifteen_four_low_second_full_selection
