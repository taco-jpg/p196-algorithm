import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED. Complete SAME two-step incoming alternatives for
[9,15,1+9*a,8+9*b]. Both initial growth modes are retained; the second
predecessor is nongrowing in both modes. No occurrence or global closure
is asserted. All fixed-width overlaps use the retained physical carries.
-/

namespace P196.Actual196NongrowthAdjacency.NineFifteenOneTenIncoming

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

private theorem four_seventeen_forces_nongrowing
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 4) (h1 : nextColumns p L 1 = 17) :
    carry p L = 0 := by
  by_cases hng : carry p L = 0
  · exact hng
  · apply False.elim
    have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 4 (by decide) (by decide)
      (growing_head p L 4 ha hg h0)
    change p 0 = 13 at hp0
    have hbackBound := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
    have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
    change nextColumns p L 1 =
      (p 1+carry p 1)%10+(p 0+carry p (L-1))%10 at he1
    rw [h1,hp0,hl1] at he1
    have hmod : (p 1+1)%10 < 10 := Nat.mod_lt _ (by decide)
    have hright : (13+carry p (L-1))%10 ≤ 4 := by omega
    omega

private theorem eighteen_forces_nongrowing
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p)
    (h0 : nextColumns p L 0 = 18) : carry p L = 0 := by
  by_cases hng : carry p L = 0
  · exact hng
  · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    have hhead := growing_head p L 18 ha hg h0
    rcases hhead with ⟨_hx,_hl,_hh,_he,_ht⟩
    have hlow : carry p 1 = p 0 / 10 := rfl
    omega

private theorem ng_nine_second
    (x l h : Nat) (hn : NgCell x 0 1 15 l h) :
    x = 17 ∧ l = 1 ∧ h = 1 := by
  rcases hn with ⟨_hx,_hl,_hh,_hlq,_hhq,_he⟩
  have hl01 : l = 0 ∨ l = 1 := by omega
  rcases hl01 with rfl | rfl <;> refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_nine_third
    (x a l h : Nat) (ha : a ≤ 1)
    (hn : NgCell x 1 1 (1+9*a) l h) :
    x = 10+4*a ∧ l = 1 ∧ h = a := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  rcases hn with ⟨_hx,_hl,_hh,_hlq,_hhq,_he⟩
  have hl01 : l = 0 ∨ l = 1 := by omega
  rcases ha01 with rfl | rfl <;>
    rcases hl01 with rfl | rfl <;> refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_nine_fourth
    (x a b l h : Nat) (ha : a ≤ 1) (hb : b ≤ 1)
    (hn : NgCell x 1 a (8+9*b) l h) :
    x = 3+10*a+5*b ∧ l = a ∧ h = 1-b := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases hn with ⟨_hx,_hl,_hh,_hlq,_hhq,_he⟩
  have hl01 : l = 0 ∨ l = 1 := by omega
  rcases ha01 with rfl | rfl <;>
    rcases hb01 with rfl | rfl <;>
    rcases hl01 with rfl | rfl <;> refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_four_third
    (x a l h : Nat) (ha : a ≤ 1)
    (hn : NgCell x 0 1 (10+4*a) l h) :
    x = 15+2*a ∧ l = 1 ∧ h = 0 := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  rcases hn with ⟨_hx,_hl,_hh,_hlq,_hhq,_he⟩
  have hl01 : l = 0 ∨ l = 1 := by omega
  rcases ha01 with rfl | rfl <;>
    rcases hl01 with rfl | rfl <;> refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_four_fourth
    (x a b l h : Nat) (ha : a ≤ 1) (hb : b ≤ 1)
    (hn : NgCell x 1 0 (3+10*a+5*b) l h) :
    x = 1+5*a+2*b ∧ l = 0 ∧ h = b := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases hn with ⟨_hx,_hl,_hh,_hlq,_hhq,_he⟩
  have hl01 : l = 0 ∨ l = 1 := by omega
  rcases ha01 with rfl | rfl <;>
    rcases hb01 with rfl | rfl <;>
    rcases hl01 with rfl | rfl <;> refine ⟨?_,?_,?_⟩ <;> omega

private theorem growing_nine_second
    (x u v : Nat) (_hx : x ≤ 18) (hu : u ≤ 1) (hv : v ≤ 1)
    (_hq : u = (x+v)/10) (_he : 15 = (x+1)%10+(18+u)%10) :
    x = 6+9*u ∧ (x+1)/10 = u := by
  have hu01 : u = 0 ∨ u = 1 := by omega
  have hv01 : v = 0 ∨ v = 1 := by omega
  rcases hu01 with rfl | rfl <;>
    rcases hv01 with rfl | rfl <;> constructor <;> omega

private theorem growing_nine_third
    (x a u v w : Nat) (ha : a ≤ 1) (_hx : x ≤ 18)
    (hu : u ≤ 1) (hv : v ≤ 1) (hw : w ≤ 1)
    (_hq : v = (x+w)/10)
    (_he : 1+9*a = (x+u)%10+(6+9*u+v)%10) :
    a = 1 ∧ x = 4+9*v ∧ (x+u)/10 = v := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hu01 : u = 0 ∨ u = 1 := by omega
  have hv01 : v = 0 ∨ v = 1 := by omega
  have hw01 : w = 0 ∨ w = 1 := by omega
  rcases ha01 with rfl | rfl <;>
    rcases hu01 with rfl | rfl <;>
    rcases hv01 with rfl | rfl <;>
    rcases hw01 with rfl | rfl <;> refine ⟨?_,?_,?_⟩ <;> omega

private theorem growing_nine_fourth
    (x b v w t : Nat) (hb : b ≤ 1) (_hx : x ≤ 18)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : t ≤ 1)
    (_hq : w = (x+t)/10)
    (_he : 8+9*b = (x+v)%10+(4+9*v+w)%10) :
    b = 0 ∧ x = 4+9*w ∧ (x+v)/10 = w := by
  have hb01 : b = 0 ∨ b = 1 := by omega
  have hv01 : v = 0 ∨ v = 1 := by omega
  have hw01 : w = 0 ∨ w = 1 := by omega
  have ht01 : t = 0 ∨ t = 1 := by omega
  rcases hb01 with rfl | rfl <;>
    rcases hv01 with rfl | rfl <;>
    rcases hw01 with rfl | rfl <;>
    rcases ht01 with rfl | rfl <;> refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_eighteen_second
    (x u l h : Nat) (hu : u ≤ 1)
    (hn : NgCell x 0 0 (6+9*u) l h) :
    x = 3+4*u ∧ l = 0 ∧ h = u := by
  obtain ⟨hx,hl,hh⟩ := ng_zero_zero x (6+9*u) l h hn
  have hu01 : u = 0 ∨ u = 1 := by omega
  rcases hu01 with rfl | rfl <;> refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_eighteen_third
    (x u v l h : Nat) (hu : u ≤ 1) (hv : v ≤ 1)
    (hn : NgCell x 0 u (4+9*v) l h) :
    x = 2+10*u+4*v ∧ l = u ∧ h = v := by
  have hu01 : u = 0 ∨ u = 1 := by omega
  have hv01 : v = 0 ∨ v = 1 := by omega
  rcases hn with ⟨_hx,_hl,_hh,_hlq,_hhq,_he⟩
  have hl01 : l = 0 ∨ l = 1 := by omega
  rcases hu01 with rfl | rfl <;>
    rcases hv01 with rfl | rfl <;>
    rcases hl01 with rfl | rfl <;> refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_eighteen_fourth
    (x u v w l h : Nat) (hu : u ≤ 1) (hv : v ≤ 1) (hw : w ≤ 1)
    (hn : NgCell x u v (4+9*w) l h) :
    x = 2+10*v-u+(4+u)*w ∧ l = v ∧ h+2*u*w = u+w := by
  have hu01 : u = 0 ∨ u = 1 := by omega
  have hv01 : v = 0 ∨ v = 1 := by omega
  have hw01 : w = 0 ∨ w = 1 := by omega
  rcases hn with ⟨_hx,_hl,_hh,_hlq,_hhq,_he⟩
  have hl01 : l = 0 ∨ l = 1 := by omega
  rcases hu01 with rfl | rfl <;>
    rcases hv01 with rfl | rfl <;>
    rcases hw01 with rfl | rfl <;>
    rcases hl01 with rfl | rfl <;> refine ⟨?_,?_,?_⟩ <;> omega

private theorem incoming_nine_family_nongrowing
    (p : Nat → Nat) (L a b : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (haBit : a ≤ 1) (hbBit : b ≤ 1) (hng : carry p L = 0)
    (h0 : nextColumns p L 0 = 9) (h1 : nextColumns p L 1 = 15)
    (h2 : nextColumns p L 2 = 1+9*a) (h3 : nextColumns p L 3 = 8+9*b) :
    p 0 = 4 ∧ p 1 = 17 ∧ p 2 = 10+4*a ∧ p 3 = 3+10*a+5*b ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,0,1,1,a] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] =
        [0,1,1,a,1-b] ∧ (L = 8 → a+b = 1) := by
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 9 _ _
    (ng_cell p L 0 0 0 9 ha (by omega) hng rfl hh0 h0)
  have hp0' : p 0 = 4 := by simpa only [Nat.reduceDiv] using hp0
  have hh1' : carry p (L-1) = 1 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1
  obtain ⟨hp1,hl2,hh2⟩ := ng_nine_second _ _ _
    (ng_cell p L 1 0 1 15 ha (by omega) hng hl1 hh1' h1)
  obtain ⟨hp2,hl3,hh3⟩ := ng_nine_third _ a _ _ haBit
    (ng_cell p L 2 1 1 (1+9*a) ha (by omega) hng hl2 hh2 h2)
  obtain ⟨hp3,hl4,hh4⟩ := ng_nine_fourth _ a b _ _ haBit hbBit
    (ng_cell p L 3 1 a (8+9*b) ha (by omega) hng hl3 hh3 h3)
  refine ⟨hp0',hp1,hp2,hp3,?_,?_,?_⟩
  · simp only [show carry p 0 = 0 from rfl,hl1,hl2,hl3,hl4,Nat.reduceAdd]
  · simp only [hng,hh1',hh2,hh3,hh4,Nat.reduceAdd]
  · intro h8
    have hi : L-4 = 4 := by omega
    have hh4' : carry p 4 = 1-b := by simpa only [hi] using hh4
    change carry p 4 = a at hl4
    omega

private theorem incoming_four_seventeen_ten_fourteen
    (p : Nat → Nat) (L a b : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (haBit : a ≤ 1) (hbBit : b ≤ 1)
    (h0 : nextColumns p L 0 = 4) (h1 : nextColumns p L 1 = 17)
    (h2 : nextColumns p L 2 = 10+4*a)
    (h3 : nextColumns p L 3 = 3+10*a+5*b) :
    carry p L = 0 ∧
      p 0 = 2 ∧ p 1 = 8 ∧ p 2 = 15+2*a ∧ p 3 = 1+5*a+2*b ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,0,0,1,0] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] =
        [0,0,1,0,b] ∧ (L = 8 → b = 0) := by
  have hng := four_seventeen_forces_nongrowing p L ha hL h0 h1
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 4 _ _
    (ng_cell p L 0 0 0 4 ha (by omega) hng rfl hh0 h0)
  have hp0' : p 0 = 2 := by simpa only [Nat.reduceDiv] using hp0
  have hh1' : carry p (L-1) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_zero _ 17 _ _
    (ng_cell p L 1 0 0 17 ha (by omega) hng hl1 hh1' h1)
  have hp1' : p 1 = 8 := by simpa only [Nat.reduceDiv] using hp1
  have hh2' : carry p (L-2) = 1 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh2
  obtain ⟨hp2,hl3,hh3⟩ := ng_four_third _ a _ _ haBit
    (ng_cell p L 2 0 1 (10+4*a) ha (by omega) hng hl2 hh2' h2)
  obtain ⟨hp3,hl4,hh4⟩ := ng_four_fourth _ a b _ _ haBit hbBit
    (ng_cell p L 3 1 0 (3+10*a+5*b) ha (by omega) hng hl3 hh3 h3)
  refine ⟨hng,hp0',hp1',hp2,hp3,?_,?_,?_⟩
  · simp only [show carry p 0 = 0 from rfl,hl1,hl2,hl3,hl4,Nat.reduceAdd]
  · simp only [hng,hh1',hh2',hh3,hh4,Nat.reduceAdd]
  · intro h8
    have hi : L-4 = 4 := by omega
    have hh4' : carry p 4 = b := by simpa only [hi] using hh4
    change carry p 4 = 0 at hl4
    exact hh4'.symm.trans hl4

private theorem incoming_eighteen_family_nongrowing
    (p : Nat → Nat) (L u v w : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hu : u ≤ 1) (hv : v ≤ 1) (hw : w ≤ 1)
    (h0 : nextColumns p L 0 = 18) (h1 : nextColumns p L 1 = 6+9*u)
    (h2 : nextColumns p L 2 = 4+9*v) (h3 : nextColumns p L 3 = 4+9*w) :
    ∃ e : Nat, e ≤ 1 ∧ e = carry p (L-4) ∧ e+2*u*w = u+w ∧ carry p L = 0 ∧
      p 0 = 9 ∧ p 1 = 3+4*u ∧ p 2 = 2+10*u+4*v ∧
      p 3 = 2+10*v-u+(4+u)*w ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,0,0,u,v] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] =
        [0,0,u,v,e] ∧ (L = 8 → e = v) := by
  have hng := eighteen_forces_nongrowing p L ha h0
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 18 _ _
    (ng_cell p L 0 0 0 18 ha (by omega) hng rfl hh0 h0)
  have hp0' : p 0 = 9 := by simpa only [Nat.reduceDiv] using hp0
  have hh1' : carry p (L-1) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1
  obtain ⟨hp1,hl2,hh2⟩ := ng_eighteen_second _ u _ _ hu
    (ng_cell p L 1 0 0 (6+9*u) ha (by omega) hng hl1 hh1' h1)
  obtain ⟨hp2,hl3,hh3⟩ := ng_eighteen_third _ u v _ _ hu hv
    (ng_cell p L 2 0 u (4+9*v) ha (by omega) hng hl2 hh2 h2)
  obtain ⟨hp3,hl4,hh4⟩ := ng_eighteen_fourth _ u v w _ _ hu hv hw
    (ng_cell p L 3 u v (4+9*w) ha (by omega) hng hl3 hh3 h3)
  refine ⟨carry p (L-4),carry_bounded p L ha.2.2.1 (L-4) (Nat.sub_le L 4),
    rfl,hh4,hng,hp0',hp1,hp2,hp3,?_,?_,?_⟩
  · simp only [show carry p 0 = 0 from rfl,hl1,hl2,hl3,hl4,Nat.reduceAdd]
  · simp only [hng,hh1',hh2,hh3,Nat.reduceAdd]
  · intro h8
    have hi : L-4 = 4 := by omega
    simpa only [hi] using hl4

private theorem incoming_nine_family_growing
    (p : Nat → Nat) (L a b : Nat) (ha : Admissible L p) (hL : 7 ≤ L)
    (haBit : a ≤ 1) (hbBit : b ≤ 1) (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 9) (h1 : nextColumns p L 1 = 15)
    (h2 : nextColumns p L 2 = 1+9*a) (h3 : nextColumns p L 3 = 8+9*b) :
    a = 1 ∧ b = 0 ∧ ∃ u v w t : Nat,
      u ≤ 1 ∧ v ≤ 1 ∧ w ≤ 1 ∧ t ≤ 1 ∧
      u = carry p (L-1) ∧ v = carry p (L-2) ∧
      w = carry p (L-3) ∧ t = carry p (L-4) ∧
      p 0 = 18 ∧ p 1 = 6+9*u ∧ p 2 = 4+9*v ∧ p 3 = 4+9*w ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,1,u,v,w] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] =
        [1,u,v,w,t] ∧ (L = 7 → w = 0 ∧ t = v) ∧ (L = 8 → t = w) := by
  obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 9 (by decide) (by decide)
    (growing_head p L 9 ha hg h0)
  change p 0 = 18 at hp0
  let u := carry p (L-1)
  let v := carry p (L-2)
  let w := carry p (L-3)
  let t := carry p (L-4)
  have hu : u ≤ 1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hv : v ≤ 1 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hw : w ≤ 1 := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have ht : t ≤ 1 := carry_bounded p L ha.2.2.1 (L-4) (Nat.sub_le L 4)
  have hx1 := ha.2.2.1 1 (by omega)
  have hx2 := ha.2.2.1 2 (by omega)
  have hx3 := ha.2.2.1 3 (by omega)
  have hq1 := high_transition p L 1 ha (by omega)
  change u = (p 1+v)/10 at hq1
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1+carry p 1)%10+(p 0+u)%10 at he1
  rw [h1,hp0,hl1] at he1
  obtain ⟨hp1,hquot1⟩ := growing_nine_second (p 1) u v hx1 hu hv hq1 he1
  have hl2 : carry p 2 = u := by
    change (p 1+carry p 1)/10 = u
    simpa only [hl1] using hquot1
  have hq2 := high_transition p L 2 ha (by omega)
  change v = (p 2+w)/10 at hq2
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 =
    (p 2+carry p 2)%10+(p 1+v)%10 at he2
  rw [h2,hp1,hl2] at he2
  obtain ⟨ha1,hp2,hquot2⟩ :=
    growing_nine_third (p 2) a u v w haBit hx2 hu hv hw hq2 he2
  have hl3 : carry p 3 = v := by
    change (p 2+carry p 2)/10 = v
    simpa only [hl2] using hquot2
  have hq3 := high_transition p L 3 ha (by omega)
  change w = (p 3+t)/10 at hq3
  have he3 := growing_emission p L 3 ha (by decide) (by omega) hg
  change nextColumns p L 3 =
    (p 3+carry p 3)%10+(p 2+w)%10 at he3
  rw [h3,hp2,hl3] at he3
  obtain ⟨hb0,hp3,hquot3⟩ :=
    growing_nine_fourth (p 3) b v w t hbBit hx3 hv hw ht hq3 he3
  have hl4 : carry p 4 = w := by
    change (p 3+carry p 3)/10 = w
    simpa only [hl3] using hquot3
  refine ⟨ha1,hb0,u,v,w,t,hu,hv,hw,ht,rfl,rfl,rfl,rfl,
    hp0,hp1,hp2,hp3,?_,?_,?_,?_⟩
  · simp only [show carry p 0 = 0 from rfl,hl1,hl2,hl3,hl4]
  · simp only [hg,u,v,w,t]
  · intro h7
    have hc := ha.2.2.2.2 3 (by omega) (by omega)
    rw [hp3] at hc
    have hw0 : w = 0 := by omega
    have hi : L-4 = 3 := by omega
    have htv : t = v := by
      change carry p (L-4) = v
      simpa only [hi] using hl3
    exact ⟨hw0,htv⟩
  · intro h8
    change carry p (L-4) = w
    have hi : L-4 = 4 := by omega
    simpa only [hi] using hl4

theorem actual196_nine_fifteen_one_ten_incoming
    (k W : Nat) (d : Nat → Nat) (a b : Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 8 ≤ W)
    (haBit : a ≤ 1) (hbBit : b ≤ 1)
    (h0 : columnSum d W 0 = 9) (h1 : columnSum d W 1 = 15)
    (h2 : columnSum d W 2 = 1+9*a) (h3 : columnSum d W 3 = 8+9*b) :
    k-1 < k ∧ (k-1)-1 < k-1 ∧ ∃ p q : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) p L ∧
      Admissible L (columnSum p L) ∧ 7 ≤ L ∧ L ≤ W ∧
      nextWidth (columnSum p L) L = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum p L) L i = columnSum d W i) ∧
      Canonical (orbit 196 ((k-1)-1)) q L ∧
      Admissible L (columnSum q L) ∧
      carry (columnSum q L) L = 0 ∧ nextWidth (columnSum q L) L = L ∧
      (∀ i : Nat, i < L →
        nextColumns (columnSum q L) L i = columnSum p L i) ∧
      ((carry (columnSum p L) L = 0 ∧ L = W ∧
        [columnSum p L 0,columnSum p L 1,columnSum p L 2,columnSum p L 3] =
          [4,17,10+4*a,3+10*a+5*b] ∧
        [carry (columnSum p L) 0,carry (columnSum p L) 1,
         carry (columnSum p L) 2,carry (columnSum p L) 3,
         carry (columnSum p L) 4] = [0,0,1,1,a] ∧
        [carry (columnSum p L) L,carry (columnSum p L) (L-1),
         carry (columnSum p L) (L-2),carry (columnSum p L) (L-3),
         carry (columnSum p L) (L-4)] = [0,1,1,a,1-b] ∧
        [columnSum q L 0,columnSum q L 1,columnSum q L 2,columnSum q L 3] =
          [2,8,15+2*a,1+5*a+2*b] ∧
        [carry (columnSum q L) 0,carry (columnSum q L) 1,
         carry (columnSum q L) 2,carry (columnSum q L) 3,
         carry (columnSum q L) 4] = [0,0,0,1,0] ∧
        [carry (columnSum q L) L,carry (columnSum q L) (L-1),
         carry (columnSum q L) (L-2),carry (columnSum q L) (L-3),
         carry (columnSum q L) (L-4)] = [0,0,1,0,b] ∧
        (L = 8 → a = 1 ∧ b = 0)) ∨
       (carry (columnSum p L) L = 1 ∧ L+1 = W ∧ L < W ∧ a = 1 ∧ b = 0 ∧
        ∃ u v w t e : Nat,
          u ≤ 1 ∧ v ≤ 1 ∧ w ≤ 1 ∧ t ≤ 1 ∧ e ≤ 1 ∧
          u = carry (columnSum p L) (L-1) ∧
          v = carry (columnSum p L) (L-2) ∧
          w = carry (columnSum p L) (L-3) ∧
          t = carry (columnSum p L) (L-4) ∧
          e = carry (columnSum q L) (L-4) ∧ e+2*u*w = u+w ∧
          [columnSum p L 0,columnSum p L 1,columnSum p L 2,columnSum p L 3] =
            [18,6+9*u,4+9*v,4+9*w] ∧
          [carry (columnSum p L) 0,carry (columnSum p L) 1,
           carry (columnSum p L) 2,carry (columnSum p L) 3,
           carry (columnSum p L) 4] = [0,1,u,v,w] ∧
          [carry (columnSum p L) L,carry (columnSum p L) (L-1),
           carry (columnSum p L) (L-2),carry (columnSum p L) (L-3),
           carry (columnSum p L) (L-4)] = [1,u,v,w,t] ∧
          [columnSum q L 0,columnSum q L 1,columnSum q L 2,columnSum q L 3] =
            [9,3+4*u,2+10*u+4*v,2+10*v-u+(4+u)*w] ∧
          [carry (columnSum q L) 0,carry (columnSum q L) 1,
           carry (columnSum q L) 2,carry (columnSum q L) 3,
           carry (columnSum q L) 4] = [0,0,0,u,v] ∧
          [carry (columnSum q L) L,carry (columnSum q L) (L-1),
           carry (columnSum q L) (L-2),carry (columnSum q L) (L-3),
           carry (columnSum q L) (L-4)] = [0,0,u,v,e] ∧
          (L = 7 → u = 0 ∧ w = 0 ∧ t = v) ∧
          (L = 8 → t = w ∧ e = v))) := by
  have hW5 : 5 ≤ W := by omega
  have hkpos := actual_positive_clock k W d hcanon hW5
  have hklt : k-1 < k := by omega
  obtain ⟨p,L,hp,hpa,hL,hpnext,hpjoin⟩ :=
    actual_predecessor k W d hkpos hcanon hW5
  have hLrel : L = W ∨ L+1 = W := by
    unfold nextWidth at hpnext
    split at hpnext <;> omega
  have hL7 : 7 ≤ L := by omega
  have hLle : L ≤ W := by omega
  have hL5 : 5 ≤ L := by omega
  have hk1pos := actual_positive_clock (k-1) L p hp hL5
  have hk1lt : (k-1)-1 < k-1 := by omega
  obtain ⟨q,M,hq,hqa,hM,hqnext,hqjoin⟩ :=
    actual_predecessor (k-1) L p hk1pos hp hL5
  by_cases hpng : carry (columnSum p L) L = 0
  · obtain ⟨hp0,hp1,hp2,hp3,hplow,hphigh,hp8⟩ :=
      incoming_nine_family_nongrowing (columnSum p L) L a b hpa hL
        haBit hbBit hpng
        ((hpjoin 0 (by omega)).trans h0) ((hpjoin 1 (by omega)).trans h1)
        ((hpjoin 2 (by omega)).trans h2) ((hpjoin 3 (by omega)).trans h3)
    have hLW : L = W := by
      simpa only [nextWidth,if_pos hpng] using hpnext
    obtain ⟨hqng,hq0,hq1,hq2,hq3,hqlow,hqhigh,hq8⟩ :=
      incoming_four_seventeen_ten_fourteen (columnSum q M) M a b hqa hM
        haBit hbBit
        ((hqjoin 0 (by omega)).trans hp0) ((hqjoin 1 (by omega)).trans hp1)
        ((hqjoin 2 (by omega)).trans hp2) ((hqjoin 3 (by omega)).trans hp3)
    have hML : M = L := by
      simpa only [nextWidth,if_pos hqng] using hqnext
    subst M
    refine ⟨hklt,hk1lt,p,q,L,hp,hpa,hL7,hLle,hpnext,hpjoin,
      hq,hqa,hqng,hqnext,hqjoin,Or.inl ?_⟩
    refine ⟨hpng,hLW,?_,hplow,hphigh,?_,hqlow,hqhigh,?_⟩
    · simp only [hp0,hp1,hp2,hp3]
    · simp only [hq0,hq1,hq2,hq3]
    · intro h8
      have hab := hp8 h8
      have hb0 := hq8 h8
      exact ⟨by omega,hb0⟩
  · have hcarry := carry_bounded (columnSum p L) L hpa.2.2.1 L (Nat.le_refl L)
    have hpg : carry (columnSum p L) L = 1 := by omega
    have hwidth : L+1 = W := by
      simpa only [nextWidth,if_neg hpng] using hpnext
    have hLlt : L < W := by omega
    obtain ⟨ha1,hb0,u,v,w,t,hu,hv,hw,ht,hue,hve,hwe,hte,
      hp0,hp1,hp2,hp3,hplow,hphigh,hp7,hp8⟩ :=
      incoming_nine_family_growing (columnSum p L) L a b hpa hL7
        haBit hbBit hpg
        ((hpjoin 0 (by omega)).trans h0) ((hpjoin 1 (by omega)).trans h1)
        ((hpjoin 2 (by omega)).trans h2) ((hpjoin 3 (by omega)).trans h3)
    obtain ⟨e,he,hee,heport,hqng,hq0,hq1,hq2,hq3,hqlow,hqhigh,hq8⟩ :=
      incoming_eighteen_family_nongrowing (columnSum q M) M u v w hqa hM hu hv hw
        ((hqjoin 0 (by omega)).trans hp0) ((hqjoin 1 (by omega)).trans hp1)
        ((hqjoin 2 (by omega)).trans hp2) ((hqjoin 3 (by omega)).trans hp3)
    have hML : M = L := by
      simpa only [nextWidth,if_pos hqng] using hqnext
    subst M
    refine ⟨hklt,hk1lt,p,q,L,hp,hpa,hL7,hLle,hpnext,hpjoin,
      hq,hqa,hqng,hqnext,hqjoin,Or.inr ?_⟩
    refine ⟨hpg,hwidth,hLlt,ha1,hb0,u,v,w,t,e,hu,hv,hw,ht,he,
      hue,hve,hwe,hte,hee,heport,?_,hplow,hphigh,?_,hqlow,hqhigh,?_,?_⟩
    · simp only [hp0,hp1,hp2,hp3]
    · simp only [hq0,hq1,hq2,hq3]
    · intro h7
      obtain ⟨hw0,htv⟩ := hp7 h7
      have hc := hqa.2.2.2.2 3 (by omega) (by omega)
      rw [hq3,hw0] at hc
      have hv01 : v = 0 ∨ v = 1 := by omega
      have hu0 : u = 0 := by
        rcases hv01 with hv0 | hv1
        · rw [hv0] at hc
          omega
        · rw [hv1] at hc
          omega
      exact ⟨hu0,hw0,htv⟩
    · intro h8
      exact ⟨hp8 h8,hq8 h8⟩

end P196.Actual196NongrowthAdjacency.NineFifteenOneTenIncoming

#print axioms P196.Actual196NongrowthAdjacency.NineFifteenOneTenIncoming.actual196_nine_fifteen_one_ten_incoming
