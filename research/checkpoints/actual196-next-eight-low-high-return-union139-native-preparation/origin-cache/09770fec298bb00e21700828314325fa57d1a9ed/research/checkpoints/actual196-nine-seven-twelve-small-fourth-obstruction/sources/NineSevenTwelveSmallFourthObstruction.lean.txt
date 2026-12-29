import P196.Actual196NongrowthAdjacency.FourThirteenElevenOneIncoming

/-!
SOURCE_ONLY_UNCOMPILED. The actual small-fourth family [9,7,12,1+5*w]
descends through three SAME nongrowing predecessors to [1,3,8,17],
contradicting the new incoming fourth bound16. The existing actual
[13,18] obstruction is called directly; its native gate remains separate.
No occurrence or global P196 closure is asserted.
-/

namespace P196.Actual196NongrowthAdjacency.NineSevenTwelveSmallFourthObstruction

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

private theorem nine_seven_forces_nongrowing
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 9) (h1 : nextColumns p L 1 = 7) :
    carry p L = 0 := by
  by_cases hn : carry p L = 0
  · exact hn
  · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 9 (by decide) (by decide)
      (growing_head p L 9 ha hg h0)
    have hh1b := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
    have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
    simp only [Nat.reduceSub,hp0,hl1,Nat.reduceAdd,h1] at he1
    have hright : 8 ≤ (18+carry p (L-1))%10 := by omega
    omega

private theorem seven_second_scalar
    (x a b : Nat) (h : NgCell x 0 1 7 a b) :
    x = 13 ∧ a = 1 ∧ b = 1 := by
  rcases h with ⟨hx,ha,hb,hl,hh,he⟩
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem growing_four_thirteen_prefix
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 2 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 4) (h1 : nextColumns p L 1 = 13) :
    p 0 = 13 ∧ p 1 = 18 := by
  obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 4 (by decide) (by decide)
    (growing_head p L 4 ha hg h0)
  change p 0 = 13 at hp0
  let u := carry p (L-1)
  let v := carry p (L-2)
  have hub : u ≤ 1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hvb : v ≤ 1 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hx := ha.2.2.1 1 (by omega)
  have hback := high_transition p L 1 ha (by omega)
  change u = (p 1+v)/10 at hback
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1+carry p 1)%10+(p 0+u)%10 at he1
  rw [h1,hp0,hl1] at he1
  have hu1 : u = 1 := by
    by_cases hu0 : u = 0
    · rw [hu0] at he1
      have hmod := Nat.mod_lt (p 1+1) (by decide : 0 < 10)
      omega
    · omega
  rw [hu1] at he1 hback
  have hp1 : p 1 = 18 := by omega
  exact ⟨hp0,hp1⟩

private theorem growing_two_six_second_scalar
    (x a b : Nat) (_hx : x ≤ 18) (_ha : a ≤ 1) (_hb : b ≤ 1)
    (_ht : a = (x+b)/10)
    (_he : 6 = (x+1)%10+(11+a)%10) :
    x = 4+9*a := by
  have haCases : a = 0 ∨ a = 1 := by omega
  rcases haCases with rfl | rfl <;> omega

private theorem growing_one_three_second_scalar
    (x a b : Nat) (_hx : x ≤ 18) (_ha : a ≤ 1) (_hb : b ≤ 1)
    (_ht : a = (x+b)/10)
    (_he : 3 = (x+1)%10+(10+a)%10) :
    x = 2+9*a := by
  have haCases : a = 0 ∨ a = 1 := by omega
  rcases haCases with rfl | rfl <;> omega

private theorem ng_nine_second
    (x l h : Nat) (hn : NgCell x 0 1 15 l h) :
    x = 17 ∧ l = 1 ∧ h = 1 := by
  rcases hn with ⟨_hx,_hl,_hh,_hlq,_hhq,_he⟩
  have hl01 : l = 0 ∨ l = 1 := by omega
  rcases hl01 with rfl | rfl <;> refine ⟨?_,?_,?_⟩ <;> omega

private theorem two_six_seventeen_forces_nongrowing
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 3 ≤ L)
    (h0 : nextColumns p L 0 = 2) (h1 : nextColumns p L 1 = 6)
    (h2 : nextColumns p L 2 = 17) :
    carry p L = 0 := by
  by_cases hng : carry p L = 0
  · exact hng
  · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 2 (by decide) (by decide)
      (growing_head p L 2 ha hg h0)
    change p 0 = 11 at hp0
    let a := carry p (L-1)
    let b := carry p (L-2)
    have hab : a ≤ 1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
    have hbb : b ≤ 1 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
    have hx1 := ha.2.2.1 1 (by omega)
    have hback := high_transition p L 1 ha (by omega)
    change a = (p 1+b)/10 at hback
    have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
    change nextColumns p L 1 =
      (p 1+carry p 1)%10+(p 0+a)%10 at he1
    rw [h1,hp0,hl1] at he1
    have hp1 := growing_two_six_second_scalar (p 1) a b hx1 hab hbb hback he1
    have hl2 : carry p 2 = a := by
      change (p 1+carry p 1)/10 = a
      rw [hp1,hl1]
      omega
    have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
    change nextColumns p L 2 =
      (p 2+carry p 2)%10+(p 1+b)%10 at he2
    rw [h2,hp1,hl2] at he2
    have hleft := Nat.mod_lt (p 2+a) (by decide : 0 < 10)
    have hright : (4+9*a+b)%10 ≤ 5 := by
      have haCases : a = 0 ∨ a = 1 := by omega
      rcases haCases with ha0 | ha1
      · rw [ha0]
        omega
      · rw [ha1]
        omega
    omega

private theorem ng_one_one_twelve
    (x l h : Nat) (hn : NgCell x 1 1 12 l h) :
    x = 15 ∧ l = 1 ∧ h = 1 := by
  rcases hn with ⟨_hx,_hl,_hh,_hlq,_hhq,_he⟩
  have hl01 : l = 0 ∨ l = 1 := by omega
  rcases hl01 with rfl | rfl <;> refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_one_one_one_plus_five
    (x w l h : Nat) (hw : w ≤ 1)
    (hn : NgCell x 1 1 (1+5*w) l h) :
    x = 10+2*w ∧ l = 1 ∧ h = w := by
  have hw01 : w = 0 ∨ w = 1 := by omega
  rcases hn with ⟨_hx,_hl,_hh,_hlq,_hhq,_he⟩
  have hl01 : l = 0 ∨ l = 1 := by omega
  rcases hw01 with rfl | rfl <;>
    rcases hl01 with rfl | rfl <;> refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_one_one_ten_plus_two
    (x w l h : Nat) (hw : w ≤ 1)
    (hn : NgCell x 1 1 (10+2*w) l h) :
    x = 14+w ∧ l = 1 ∧ h = 1 := by
  have hw01 : w = 0 ∨ w = 1 := by omega
  rcases hn with ⟨_hx,_hl,_hh,_hlq,_hhq,_he⟩
  have hl01 : l = 0 ∨ l = 1 := by omega
  rcases hw01 with rfl | rfl <;>
    rcases hl01 with rfl | rfl <;> refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_zero_one_fourteen_plus
    (x w l h : Nat) (hw : w ≤ 1)
    (hn : NgCell x 0 1 (14+w) l h) :
    x = 17 ∧ l = 1 ∧ h = w := by
  have hw01 : w = 0 ∨ w = 1 := by omega
  rcases hn with ⟨_hx,_hl,_hh,_hlq,_hhq,_he⟩
  have hl01 : l = 0 ∨ l = 1 := by omega
  rcases hw01 with rfl | rfl <;>
    rcases hl01 with rfl | rfl <;> refine ⟨?_,?_,?_⟩ <;> omega

private theorem growing_one_three_eight_third
    (x a b c : Nat) (_hx : x ≤ 18)
    (ha : a ≤ 1) (hb : b ≤ 1) (_hc : c ≤ 1)
    (_hq : b = (x+c)/10)
    (_he : 8 = (x+a)%10+(2+9*a+b)%10) :
    x = 6+9*b ∧ (x+a)/10 = b := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases ha01 with rfl | rfl <;>
    rcases hb01 with rfl | rfl <;> constructor <;> omega

private theorem nine_seven_twelve_profile
    (p : Nat → Nat) (L w : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hw : w ≤ 1)
    (h0 : nextColumns p L 0 = 9) (h1 : nextColumns p L 1 = 7)
    (h2 : nextColumns p L 2 = 12) (h3 : nextColumns p L 3 = 1+5*w) :
    carry p L = 0 ∧ p 0 = 4 ∧ p 1 = 13 ∧ p 2 = 15 ∧ p 3 = 10+2*w ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,0,1,1,1] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] =
        [0,1,1,1,w] := by
  have hng := nine_seven_forces_nongrowing p L ha hL h0 h1
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 9 _ _
    (ng_cell p L 0 0 0 9 ha (by omega) hng rfl
      (by simpa only [Nat.sub_zero] using hng) h0)
  change p 0 = 4 at hp0
  change carry p 1 = 0 at hl1
  change carry p (L-1) = 1 at hh1
  obtain ⟨hp1,hl2,hh2⟩ := seven_second_scalar _ _ _
    (ng_cell p L 1 0 1 7 ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2,hl3,hh3⟩ := ng_one_one_twelve _ _ _
    (ng_cell p L 2 1 1 12 ha (by omega) hng hl2 hh2 h2)
  obtain ⟨hp3,hl4,hh4⟩ := ng_one_one_one_plus_five _ w _ _ hw
    (ng_cell p L 3 1 1 (1+5*w) ha (by omega) hng hl3 hh3 h3)
  refine ⟨hng,hp0,hp1,hp2,hp3,?_,?_⟩
  · simp only [show carry p 0 = 0 from rfl,hl1,hl2,hl3,hl4,Nat.reduceAdd]
  · simp only [hng,hh1,hh2,hh3,hh4,Nat.reduceAdd]

private theorem nongrowing_four_thirteen_fifteen_profile
    (p : Nat → Nat) (L w : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hw : w ≤ 1) (hng : carry p L = 0)
    (h0 : nextColumns p L 0 = 4) (h1 : nextColumns p L 1 = 13)
    (h2 : nextColumns p L 2 = 15) (h3 : nextColumns p L 3 = 10+2*w) :
    p 0 = 2 ∧ p 1 = 6 ∧ p 2 = 17 ∧ p 3 = 14+w ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,0,0,1,1] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] =
        [0,0,1,1,1] := by
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 4 _ _
    (ng_cell p L 0 0 0 4 ha (by omega) hng rfl
      (by simpa only [Nat.sub_zero] using hng) h0)
  change p 0 = 2 at hp0
  change carry p 1 = 0 at hl1
  change carry p (L-1) = 0 at hh1
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_zero _ 13 _ _
    (ng_cell p L 1 0 0 13 ha (by omega) hng hl1 hh1 h1)
  change p 1 = 6 at hp1
  change carry p 2 = 0 at hl2
  change carry p (L-2) = 1 at hh2
  obtain ⟨hp2,hl3,hh3⟩ := ng_nine_second _ _ _
    (ng_cell p L 2 0 1 15 ha (by omega) hng hl2 hh2 h2)
  obtain ⟨hp3,hl4,hh4⟩ := ng_one_one_ten_plus_two _ w _ _ hw
    (ng_cell p L 3 1 1 (10+2*w) ha (by omega) hng hl3 hh3 h3)
  refine ⟨hp0,hp1,hp2,hp3,?_,?_⟩
  · simp only [show carry p 0 = 0 from rfl,hl1,hl2,hl3,hl4,Nat.reduceAdd]
  · simp only [hng,hh1,hh2,hh3,hh4,Nat.reduceAdd]

private theorem two_six_seventeen_profile
    (p : Nat → Nat) (L w : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hw : w ≤ 1)
    (h0 : nextColumns p L 0 = 2) (h1 : nextColumns p L 1 = 6)
    (h2 : nextColumns p L 2 = 17) (h3 : nextColumns p L 3 = 14+w) :
    carry p L = 0 ∧ p 0 = 1 ∧ p 1 = 3 ∧ p 2 = 8 ∧ p 3 = 17 ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,0,0,0,1] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] =
        [0,0,0,1,w] := by
  have hng := two_six_seventeen_forces_nongrowing p L ha (by omega) h0 h1 h2
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 2 _ _
    (ng_cell p L 0 0 0 2 ha (by omega) hng rfl
      (by simpa only [Nat.sub_zero] using hng) h0)
  change p 0 = 1 at hp0
  change carry p 1 = 0 at hl1
  change carry p (L-1) = 0 at hh1
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_zero _ 6 _ _
    (ng_cell p L 1 0 0 6 ha (by omega) hng hl1 hh1 h1)
  change p 1 = 3 at hp1
  change carry p 2 = 0 at hl2
  change carry p (L-2) = 0 at hh2
  obtain ⟨hp2,hl3,hh3⟩ := ng_zero_zero _ 17 _ _
    (ng_cell p L 2 0 0 17 ha (by omega) hng hl2 hh2 h2)
  change p 2 = 8 at hp2
  change carry p 3 = 0 at hl3
  change carry p (L-3) = 1 at hh3
  obtain ⟨hp3,hl4,hh4⟩ := ng_zero_one_fourteen_plus _ w _ _ hw
    (ng_cell p L 3 0 1 (14+w) ha (by omega) hng hl3 hh3 h3)
  refine ⟨hng,hp0,hp1,hp2,hp3,?_,?_⟩
  · simp only [show carry p 0 = 0 from rfl,hl1,hl2,hl3,hl4,Nat.reduceAdd]
  · simp only [hng,hh1,hh2,hh3,hh4,Nat.reduceAdd]

theorem admissible_one_three_eight_fourth_le_sixteen
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 1) (h1 : nextColumns p L 1 = 3)
    (h2 : nextColumns p L 2 = 8) : nextColumns p L 3 ≤ 16 := by
  have hcarry := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
  have hg : carry p L = 1 := by
    by_cases hng : carry p L = 0
    · have hmin := DecimalPrefixObstruction.no_overflow_outer_ge_two p L ha hng
      omega
    · omega
  obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 1 (by decide) (by decide)
    (growing_head p L 1 ha hg h0)
  change p 0 = 10 at hp0
  let a := carry p (L-1)
  let b := carry p (L-2)
  let c := carry p (L-3)
  have haBit : a ≤ 1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hbBit : b ≤ 1 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hcBit : c ≤ 1 := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have hx1 := ha.2.2.1 1 (by omega)
  have hx2 := ha.2.2.1 2 (by omega)
  have hq1 := high_transition p L 1 ha (by omega)
  change a = (p 1+b)/10 at hq1
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1+carry p 1)%10+(p 0+a)%10 at he1
  rw [h1,hp0,hl1] at he1
  have hp1 := growing_one_three_second_scalar (p 1) a b hx1 haBit hbBit hq1 he1
  have hl2 : carry p 2 = a := by
    change (p 1+carry p 1)/10 = a
    rw [hp1,hl1]
    omega
  have hq2 := high_transition p L 2 ha (by omega)
  change b = (p 2+c)/10 at hq2
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 =
    (p 2+carry p 2)%10+(p 1+b)%10 at he2
  rw [h2,hp1,hl2] at he2
  obtain ⟨hp2,hquot2⟩ :=
    growing_one_three_eight_third (p 2) a b c hx2 haBit hbBit hcBit hq2 he2
  have hl3 : carry p 3 = b := by
    change (p 2+carry p 2)/10 = b
    simpa only [hl2] using hquot2
  have he3 := growing_emission p L 3 ha (by decide) (by omega) hg
  change nextColumns p L 3 =
    (p 3+carry p 3)%10+(p 2+c)%10 at he3
  rw [hp2,hl3] at he3
  have hleft := Nat.mod_lt (p 3+b) (by decide : 0 < 10)
  have hright : (6+9*b+c)%10 ≤ 7 := by
    have hb01 : b = 0 ∨ b = 1 := by omega
    rcases hb01 with hb0 | hb1
    · rw [hb0]
      omega
    · rw [hb1]
      omega
  omega

theorem actual196_one_three_eight_fourth_le_sixteen
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 1) (h1 : columnSum d W 1 = 3)
    (h2 : columnSum d W 2 = 8) : columnSum d W 3 ≤ 16 := by
  have hk := actual_positive_clock k W d hcanon hW
  have _hpclock : k-1 < k := by omega
  obtain ⟨p,L,_hp,hpa,hL,_hpnext,hpjoin⟩ :=
    actual_predecessor k W d hk hcanon hW
  have hbound := admissible_one_three_eight_fourth_le_sixteen
    (columnSum p L) L hpa hL
    ((hpjoin 0 (by omega)).trans h0) ((hpjoin 1 (by omega)).trans h1)
    ((hpjoin 2 (by omega)).trans h2)
  rw [hpjoin 3 (by omega)] at hbound
  exact hbound

private theorem actual_two_six_seventeen_small_impossible
    (k W : Nat) (d : Nat → Nat) (w : Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W) (hw : w ≤ 1)
    (h0 : columnSum d W 0 = 2) (h1 : columnSum d W 1 = 6)
    (h2 : columnSum d W 2 = 17) (h3 : columnSum d W 3 = 14+w) : False := by
  have hk := actual_positive_clock k W d hcanon hW
  have _hpclock : k-1 < k := by omega
  obtain ⟨p,L,hp,hpa,hL,hpnext,hpjoin⟩ :=
    actual_predecessor k W d hk hcanon hW
  obtain ⟨hpng,hp0,hp1,hp2,hp3,_hplow,_hphigh⟩ :=
    two_six_seventeen_profile (columnSum p L) L w hpa hL hw
      ((hpjoin 0 (by omega)).trans h0) ((hpjoin 1 (by omega)).trans h1)
      ((hpjoin 2 (by omega)).trans h2) ((hpjoin 3 (by omega)).trans h3)
  have hLW : L = W := by
    simpa only [nextWidth,if_pos hpng] using hpnext
  subst L
  have hbound := actual196_one_three_eight_fourth_le_sixteen
    (k-1) W p hp hW hp0 hp1 hp2
  omega

private theorem actual_four_thirteen_fifteen_small_impossible
    (k W : Nat) (d : Nat → Nat) (w : Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W) (hw : w ≤ 1)
    (h0 : columnSum d W 0 = 4) (h1 : columnSum d W 1 = 13)
    (h2 : columnSum d W 2 = 15) (h3 : columnSum d W 3 = 10+2*w) : False := by
  have hk := actual_positive_clock k W d hcanon hW
  have _hpclock : k-1 < k := by omega
  obtain ⟨p,L,hp,hpa,hL,hpnext,hpjoin⟩ :=
    actual_predecessor k W d hk hcanon hW
  have ho0 := (hpjoin 0 (by omega)).trans h0
  have ho1 := (hpjoin 1 (by omega)).trans h1
  have hpng : carry (columnSum p L) L = 0 := by
    by_cases hng : carry (columnSum p L) L = 0
    · exact hng
    · have hb := carry_bounded (columnSum p L) L hpa.2.2.1 L (Nat.le_refl L)
      have hg : carry (columnSum p L) L = 1 := by omega
      obtain ⟨hp0,hp1⟩ := growing_four_thirteen_prefix
        (columnSum p L) L hpa (by omega) hg ho0 ho1
      exact False.elim (FourThirteenElevenOneIncoming.actual196_thirteen_eighteen_impossible
        (k-1) L p hp hL hp0 hp1)
  obtain ⟨hp0,hp1,hp2,hp3,_hplow,_hphigh⟩ :=
    nongrowing_four_thirteen_fifteen_profile
      (columnSum p L) L w hpa hL hw hpng ho0 ho1
      ((hpjoin 2 (by omega)).trans h2) ((hpjoin 3 (by omega)).trans h3)
  have hLW : L = W := by
    simpa only [nextWidth,if_pos hpng] using hpnext
  subst L
  exact actual_two_six_seventeen_small_impossible
    (k-1) W p w hp hW hw hp0 hp1 hp2 hp3

theorem actual196_nine_seven_twelve_small_fourth_impossible
    (k W : Nat) (d : Nat → Nat) (w : Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W) (hw : w ≤ 1)
    (h0 : columnSum d W 0 = 9) (h1 : columnSum d W 1 = 7)
    (h2 : columnSum d W 2 = 12) (h3 : columnSum d W 3 = 1+5*w) : False := by
  have hk := actual_positive_clock k W d hcanon hW
  have _hpclock : k-1 < k := by omega
  obtain ⟨p,L,hp,hpa,hL,hpnext,hpjoin⟩ :=
    actual_predecessor k W d hk hcanon hW
  obtain ⟨hpng,hp0,hp1,hp2,hp3,_hplow,_hphigh⟩ :=
    nine_seven_twelve_profile (columnSum p L) L w hpa hL hw
      ((hpjoin 0 (by omega)).trans h0) ((hpjoin 1 (by omega)).trans h1)
      ((hpjoin 2 (by omega)).trans h2) ((hpjoin 3 (by omega)).trans h3)
  have hLW : L = W := by
    simpa only [nextWidth,if_pos hpng] using hpnext
  subst L
  exact actual_four_thirteen_fifteen_small_impossible
    (k-1) W p w hp hW hw hp0 hp1 hp2 hp3

end P196.Actual196NongrowthAdjacency.NineSevenTwelveSmallFourthObstruction

#print axioms P196.Actual196NongrowthAdjacency.NineSevenTwelveSmallFourthObstruction.admissible_one_three_eight_fourth_le_sixteen
#print axioms P196.Actual196NongrowthAdjacency.NineSevenTwelveSmallFourthObstruction.actual196_one_three_eight_fourth_le_sixteen
#print axioms P196.Actual196NongrowthAdjacency.NineSevenTwelveSmallFourthObstruction.actual196_nine_seven_twelve_small_fourth_impossible
