import P196.Foundations.LychrelDigitSums
import P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal

namespace P196.Actual196NongrowthAdjacency.FourteenFourThreeSelectedPredecessor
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

private theorem ng_fourteen
    (x a b : Nat) (h : NgCell x 0 0 14 a b) :
    x = 7 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_fourteen_four_second
    (x l h a : Nat) (ha : a ≤ 1)
    (hn : NgCell x 0 0 (4+9*a) l h) :
    x = 2+4*a ∧ l = 0 ∧ h = a := by
  rcases hn with ⟨_hx,_hl,_hh,_hlo,_hhi,_he⟩
  have hacase : a = 0 ∨ a = 1 := by omega
  rcases hacase with rfl | rfl
  all_goals
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_0_0_seven (x a h : Nat)
    (hc : NgCell x 0 0 7 a h) : x = 3 ∧ a = 0 ∧ h = 1 := by
  rcases hc with ⟨hx, ha, hh, hl, hu, he⟩
  omega

private theorem ng_seven_two_second
    (x l h a : Nat) (ha : a ≤ 1)
    (hn : NgCell x 0 1 (2+4*a) l h) :
    x = 11+2*a ∧ l = 1 ∧ h = 0 := by
  rcases hn with ⟨_hx,_hl,_hh,_hlo,_hhi,_he⟩
  have hacase : a = 0 ∨ a = 1 := by omega
  rcases hacase with rfl | rfl
  all_goals
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_three_eleven_second
    (x l h a : Nat) (ha : a ≤ 1)
    (hn : NgCell x 0 1 (11+2*a) l h) :
    x = 15+a ∧ l = 1 ∧ h = 1 := by
  rcases hn with ⟨_hx,_hl,_hh,_hlo,_hhi,_he⟩
  have hacase : a = 0 ∨ a = 1 := by omega
  rcases hacase with rfl | rfl
  all_goals
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem growing_three_eleven_second
    (x l h j : Nat)
    (_hx : x ≤ 18) (_hl : l ≤ 1) (hh : h ≤ 1) (_hj : j ≤ 1)
    (_hlo : l = (x+1)/10) (_hback : h = (x+j)/10)
    (_hout : (x+1)%10 + (12+h)%10 = 11) :
    x = 8+9*h ∧ l = h := by
  have hhcase : h = 0 ∨ h = 1 := by omega
  rcases hhcase with rfl | rfl
  all_goals
    simp only [Nat.reduceAdd,Nat.reduceMod] at _hout
    refine ⟨?_,?_⟩ <;> omega

private theorem delayed_eight_seventeen_floor
    (a h : Nat) (ha : a ≤ 1) (hh : h ≤ 1) :
    7 ≤ (8+9*a+h)%10 := by
  have hacase : a = 0 ∨ a = 1 := by omega
  have hhcase : h = 0 ∨ h = 1 := by omega
  rcases hacase with rfl | rfl <;> rcases hhcase with rfl | rfl <;> decide

private theorem growing_seven_two_second
    (x l h j a : Nat)
    (_hx : x ≤ 18) (_hl : l ≤ 1) (hh : h ≤ 1) (_hj : j ≤ 1) (ha : a ≤ 1)
    (_hlo : l = (x+1)/10) (_hback : h = (x+j)/10)
    (_hout : (x+1)%10 + (16+h)%10 = 2+4*a) :
    a = 1 ∧ x = 9 ∧ l = 1 ∧ h = 0 ∧ j = 0 := by
  have hacase : a = 0 ∨ a = 1 := by omega
  have hhcase : h = 0 ∨ h = 1 := by omega
  rcases hacase with rfl | rfl <;> rcases hhcase with rfl | rfl
  all_goals
    simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at _hout
    refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

private theorem ng_fourteen_three_third
    (x l h a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1)
    (hn : NgCell x 0 a (3+9*b) l h) :
    x = 1+10*a+5*b ∧ l = a ∧ h = 1-b := by
  rcases hn with ⟨_hx,_hl,_hh,_hlo,_hhi,_he⟩
  have hacase : a = 0 ∨ a = 1 := by omega
  have hbcase : b = 0 ∨ b = 1 := by omega
  rcases hacase with rfl | rfl <;> rcases hbcase with rfl | rfl
  all_goals
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_seven_one_five_third
    (x l h b : Nat) (hb : b ≤ 1)
    (hn : NgCell x 1 0 (1+5*b) l h) :
    x = 2*b ∧ l = 0 ∧ h = b := by
  rcases hn with ⟨_hx,_hl,_hh,_hlo,_hhi,_he⟩
  have hbcase : b = 0 ∨ b = 1 := by omega
  rcases hbcase with rfl | rfl
  all_goals
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem incoming_fourteen_four_three
    (p : Nat → Nat) (L a b : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hab : a ≤ 1) (hbb : b ≤ 1)
    (h0 : nextColumns p L 0 = 14)
    (h1 : nextColumns p L 1 = 4+9*a)
    (h2 : nextColumns p L 2 = 3+9*b) :
    carry p L = 0 ∧ p 0 = 7 ∧ p 1 = 2+4*a ∧ p 2 = 1+10*a+5*b ∧
      carry p 1 = 0 ∧ carry p 2 = 0 ∧ carry p 3 = a ∧
      carry p (L-1) = 0 ∧ carry p (L-2) = a ∧ carry p (L-3) = 1-b := by
  have hng : carry p L = 0 := by
    by_cases hn : carry p L = 0
    · exact hn
    have hbit := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    have hcap := growing_outer_at_most_ten p L ha hg
    rw [h0] at hcap
    omega
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by
    simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_fourteen _ _ _
    (ng_cell p L 0 0 0 14 ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1,hl2,hh2⟩ := ng_fourteen_four_second _ _ _ a hab
    (ng_cell p L 1 0 0 (4+9*a) ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2,hl3,hh3⟩ := ng_fourteen_three_third _ _ _ a b hab hbb
    (ng_cell p L 2 0 a (3+9*b) ha (by omega) hng hl2 hh2 h2)
  exact ⟨hng,hp0,hp1,hp2,hl1,hl2,hl3,hh1,hh2,hh3⟩

private theorem nongrowing_seven_two_one_five_profile
    (p : Nat → Nat) (L b : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hbb : b ≤ 1) (hng : carry p L = 0)
    (h0 : nextColumns p L 0 = 7)
    (h1 : nextColumns p L 1 = 2)
    (h2 : nextColumns p L 2 = 1+5*b) :
    p 0 = 3 ∧ p 1 = 11 ∧ p 2 = 2*b ∧
      carry p 1 = 0 ∧ carry p 2 = 1 ∧ carry p 3 = 0 ∧
      carry p (L-1) = 1 ∧ carry p (L-2) = 0 ∧ carry p (L-3) = b := by
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by
    simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_0_0_seven _ _ _
    (ng_cell p L 0 0 0 7 ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1,hl2,hh2⟩ := ng_seven_two_second _ _ _ 0 (by decide)
    (ng_cell p L 1 0 1 2 ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2,hl3,hh3⟩ := ng_seven_one_five_third _ _ _ b hbb
    (ng_cell p L 2 1 0 (1+5*b) ha (by omega) hng hl2 hh2 h2)
  exact ⟨hp0,hp1,hp2,hl1,hl2,hl3,hh1,hh2,hh3⟩

private theorem growing_seven_two_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 7)
    (h1 : nextColumns p L 1 = 2) : False := by
  obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 7 (by decide) (by decide)
    (growing_head p L _ ha hg h0)
  change p 0 = 16 at hp0
  have ht1 : carry p 2 = (p 1+1)/10 := by
    simpa only [hl1] using
      (folded_carry_transition p L 1 (by omega) ha.2.2.2.1).1
  have hb1 : carry p (L-1) = (p 1+carry p (L-2))/10 :=
    high_transition p L 1 ha (by omega)
  have he1 := growing_emission p L 1 ha (by omega) (by omega) hg
  change nextColumns p L 1 = (p 1+carry p 1)%10 +
    (p 0+carry p (L-1))%10 at he1
  rw [h1,hp0,hl1] at he1
  have hbad := growing_seven_two_second
    (p 1) (carry p 2) (carry p (L-1)) (carry p (L-2)) 0
    (ha.2.2.1 1 (by omega))
    (carry_bounded p L ha.2.2.1 2 (by omega))
    (carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1))
    (carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2))
    (by decide) ht1 hb1 he1.symm
  have hzero : (0 : Nat) = 1 := hbad.1
  omega

theorem actual196_three_eleven_low_third_impossible
    (k W : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 3)
    (h1 : columnSum d W 1 = 11)
    (h2 : columnSum d W 2 ≤ 6) : False := by
  obtain ⟨u,L,hu,hau,hL,_hwidth,hcols⟩ :=
    actual_predecessor k W d hk hcanon hW
  have hout0 := (hcols 0 (by omega)).trans h0
  have hout1 := (hcols 1 (by omega)).trans h1
  have hout2 : nextColumns (columnSum u L) L 2 ≤ 6 := by
    rw [hcols 2 (by omega)]
    exact h2
  by_cases hng : carry (columnSum u L) L = 0
  · have hl0 : carry (columnSum u L) 0 = 0 := rfl
    have hh0 : carry (columnSum u L) (L-0) = 0 := by
      simpa only [Nat.sub_zero] using hng
    obtain ⟨hp0,hl1,hh1⟩ := ng_0_0_three _ _ _
      (ng_cell (columnSum u L) L 0 0 0 3 hau (by omega) hng hl0 hh0 hout0)
    obtain ⟨hp1,_hl2,_hh2⟩ := ng_three_eleven_second _ _ _ 0 (by decide)
      (ng_cell (columnSum u L) L 1 0 1 11
        hau (by omega) hng hl1 hh1 hout1)
    have hglobal :=
      P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal.actual196_outer_one_tail
        (k-1) u L hu hp0
    have hcap := hglobal.1
    rw [hp1] at hcap
    omega
  · have hbit := carry_bounded (columnSum u L) L hau.2.2.1 L (Nat.le_refl L)
    have hg : carry (columnSum u L) L = 1 := by omega
    obtain ⟨hp0,hl1⟩ := growing_head_three _ _ _
      (growing_head (columnSum u L) L 3 hau hg hout0)
    have hh1b := carry_bounded (columnSum u L) L hau.2.2.1 (L-1) (Nat.sub_le L 1)
    have hh2b := carry_bounded (columnSum u L) L hau.2.2.1 (L-2) (Nat.sub_le L 2)
    have hl2b := carry_bounded (columnSum u L) L hau.2.2.1 2 (by omega)
    have ht1 : carry (columnSum u L) 2 = (columnSum u L 1+1)/10 := by
      simpa only [hl1] using
        (folded_carry_transition (columnSum u L) L 1 (by omega) hau.2.2.2.1).1
    have hb1 : carry (columnSum u L) (L-1) =
        (columnSum u L 1+carry (columnSum u L) (L-2))/10 :=
      high_transition (columnSum u L) L 1 hau (by omega)
    have he1 := growing_emission (columnSum u L) L 1 hau (by omega) (by omega) hg
    change nextColumns (columnSum u L) L 1 =
      (columnSum u L 1+carry (columnSum u L) 1)%10 +
      (columnSum u L 0+carry (columnSum u L) (L-1))%10 at he1
    rw [hout1,hp0,hl1] at he1
    obtain ⟨hp1,_hl2⟩ := growing_three_eleven_second
      (columnSum u L 1) (carry (columnSum u L) 2)
      (carry (columnSum u L) (L-1)) (carry (columnSum u L) (L-2))
      (hau.2.2.1 1 (by omega)) hl2b hh1b hh2b ht1 hb1 he1.symm
    have he2 := growing_emission (columnSum u L) L 2 hau (by omega) (by omega) hg
    change nextColumns (columnSum u L) L 2 =
      (columnSum u L 2+carry (columnSum u L) 2)%10 +
      (columnSum u L 1+carry (columnSum u L) (L-2))%10 at he2
    rw [hp1] at he2
    have hfloor := delayed_eight_seventeen_floor
      (carry (columnSum u L) (L-1)) (carry (columnSum u L) (L-2)) hh1b hh2b
    omega

theorem actual196_fourteen_four_three_selected_predecessor
    (k W a b : Nat) (d : Nat → Nat)
    (hk : 3 ≤ k) (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (hab : a ≤ 1) (hbb : b ≤ 1)
    (h0 : columnSum d W 0 = 14)
    (h1 : columnSum d W 1 = 4+9*a)
    (h2 : columnSum d W 2 = 3+9*b) :
    a = 1 ∧ ∃ r : Nat → Nat,
      Canonical (orbit 196 (k-1)) r W ∧
      Admissible W (columnSum r W) ∧
      carry (columnSum r W) W = 0 ∧
      nextWidth (columnSum r W) W = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum r W) W i = columnSum d W i) ∧
      [columnSum r W 0,columnSum r W 1,columnSum r W 2] = [7,6,11+5*b] ∧
      [carry (columnSum r W) 0,carry (columnSum r W) 1,
       carry (columnSum r W) 2,carry (columnSum r W) 3] = [0,0,0,1] ∧
      [carry (columnSum r W) W,carry (columnSum r W) (W-1),
       carry (columnSum r W) (W-2),carry (columnSum r W) (W-3)] = [0,0,1,1-b] := by
  obtain ⟨r,L,hr,har,hL,hrwidth,hrcols⟩ :=
    actual_predecessor k W d (by omega) hcanon hW
  obtain ⟨hrng,hr0,hr1,hr2,hrl1,hrl2,hrl3,hrh1,hrh2,hrh3⟩ :=
    incoming_fourteen_four_three (columnSum r L) L a b har hL hab hbb
      ((hrcols 0 (by omega)).trans h0)
      ((hrcols 1 (by omega)).trans h1)
      ((hrcols 2 (by omega)).trans h2)
  have hWL : W = L := by
    simpa only [nextWidth,if_pos hrng] using hrwidth.symm
  subst hWL
  have ha1 : a = 1 := by
    by_cases hz : a = 0
    · have hr10 : columnSum r W 1 = 2 := by
        simpa only [hz,Nat.mul_zero,Nat.add_zero] using hr1
      have hr20 : columnSum r W 2 = 1+5*b := by
        simpa only [hz,Nat.mul_zero,Nat.add_zero] using hr2
      obtain ⟨s,N,hs,has,hN,hswidth,hscols⟩ :=
        actual_predecessor (k-1) W r (by omega) hr hW
      have htime2 : (k-1)-1 = k-2 := by omega
      rw [htime2] at hs
      by_cases hsng : carry (columnSum s N) N = 0
      · obtain ⟨hs0,hs1,hs2,_hsl1,_hsl2,_hsl3,_hsh1,_hsh2,_hsh3⟩ :=
          nongrowing_seven_two_one_five_profile (columnSum s N) N b has hN hbb hsng
            ((hscols 0 (by omega)).trans hr0)
            ((hscols 1 (by omega)).trans hr10)
            ((hscols 2 (by omega)).trans hr20)
        have hWN : W = N := by
          simpa only [nextWidth,if_pos hsng] using hswidth.symm
        subst hWN
        have hs2low : columnSum s W 2 ≤ 6 := by
          rw [hs2]
          omega
        exact False.elim (actual196_three_eleven_low_third_impossible
          (k-2) W s (by omega) hs hW hs0 hs1 hs2low)
      · have hbit := carry_bounded (columnSum s N) N has.2.2.1 N (Nat.le_refl N)
        have hsg : carry (columnSum s N) N = 1 := by omega
        exact False.elim (growing_seven_two_impossible (columnSum s N) N has hN hsg
          ((hscols 0 (by omega)).trans hr0)
          ((hscols 1 (by omega)).trans hr10))
    · omega
  have hrl0 : carry (columnSum r W) 0 = 0 := rfl
  have hrp : [columnSum r W 0,columnSum r W 1,columnSum r W 2] =
      [7,6,11+5*b] := by
    simp only [hr0,hr1,hr2,ha1,Nat.mul_one,Nat.reduceAdd]
  have hrl : [carry (columnSum r W) 0,carry (columnSum r W) 1,
      carry (columnSum r W) 2,carry (columnSum r W) 3] = [0,0,0,1] := by
    simp only [hrl0,hrl1,hrl2,hrl3,ha1]
  have hrh : [carry (columnSum r W) W,carry (columnSum r W) (W-1),
      carry (columnSum r W) (W-2),carry (columnSum r W) (W-3)] =
      [0,0,1,1-b] := by
    simp only [hrng,hrh1,hrh2,hrh3,ha1]
  exact ⟨ha1,r,hr,har,hrng,hrwidth,hrcols,hrp,hrl,hrh⟩

#print axioms P196.Actual196NongrowthAdjacency.FourteenFourThreeSelectedPredecessor.actual196_three_eleven_low_third_impossible
#print axioms P196.Actual196NongrowthAdjacency.FourteenFourThreeSelectedPredecessor.actual196_fourteen_four_three_selected_predecessor

end P196.Actual196NongrowthAdjacency.FourteenFourThreeSelectedPredecessor
