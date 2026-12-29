import P196.Foundations.LychrelDigitSums
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction
import P196.Actual196NongrowthAdjacency.NongrowingReturnObstructions

/-!
SOURCE_ONLY_UNCOMPILED. The corrected fourth4/18 routes from the failed
universal cut, with both third4/9 and terminal fourth4/9 wraps retained
until the actual fourth-column lower bound applies.
Twelve utilities and three valid private donor proofs are reused literally.
The failed unique-third and universal-impossibility claims are not imported.
-/

namespace P196.Actual196NongrowthAdjacency.FiveTwoNineReturnFrontier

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
  apply False.elim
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
  apply False.elim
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

private theorem ng_one_zero_nine_wrap
    (x a b : Nat) (h : NgCell x 1 0 9 a b) :
    x = 4+5*a ∧ b = 0 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  exact ⟨by omega,by omega⟩

private theorem ng_five_two_nine_fourth_scalar
    (x v s a b : Nat) (_hv : v ≤ 1) (_hs : s ≤ 1)
    (h : NgCell x s 0 (4+14*v) a b) :
    x = 2+7*v-s ∧ a = 0 ∧ b = s := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  exact ⟨by omega,by omega,by omega⟩

private theorem ng_zero_one_four_scalar
    (x a b : Nat) (h : NgCell x 0 1 4 a b) :
    x = 12 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx,_ha,_hb,hl,_hh,_he⟩
  have hx : x = 12 := by omega
  have ha1 : a = 1 := by
    simpa only [hx,Nat.add_zero,Nat.reduceDiv] using hl
  have hb0 : b = 0 := by omega
  exact ⟨hx,ha1,hb0⟩

private theorem ng_two_eleven_four_fourth_scalar
    (x v a b : Nat) (_hv : v ≤ 1)
    (h : NgCell x 1 0 (2+7*v) a b) :
    x = 4*v+5*a ∧ b = 1-v ∧ a ≤ v := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  exact ⟨by omega,by omega,by omega⟩

private theorem incoming_five_two_nine_four_plus_fourteen_profile
    (p : Nat → Nat) (L v : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (hv : v ≤ 1)
    (h0 : nextColumns p L 0 = 5) (h1 : nextColumns p L 1 = 2)
    (h2 : nextColumns p L 2 = 9) (h3 : nextColumns p L 3 = 4+14*v) :
    carry p L = 0 ∧ ∃ s : Nat, s ≤ 1 ∧
      [p 0,p 1,p 2,p 3] = [2,11,4+5*s,2+7*v-s] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,0,1,s,0] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] =
        [0,1,0,0,s] := by
  have hng := five_two_forces_nongrowing p L ha _hL h0 h1
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 5 _ _
    (ng_cell p L 0 0 0 5 ha (by omega) hng rfl
      (by simpa only [Nat.sub_zero] using hng) h0)
  change p 0 = 2 at hp0
  change carry p 1 = 0 at hl1
  change carry p (L-1) = 1 at hh1
  have hc1 := ng_cell p L 1 0 1 2 ha (by omega) hng hl1 hh1 h1
  change NgCell (p 1) 0 1 2 (carry p 2) (carry p (L-2)) at hc1
  rcases hc1 with ⟨hx1,hl2b,hh2b,hl2q,hh2q,hem1⟩
  have hp1 : p 1 = 11 := by omega
  have hl2 : carry p 2 = 1 := by
    simpa only [hp1,Nat.add_zero,Nat.reduceDiv] using hl2q
  have hh2 : carry p (L-2) = 0 := by omega
  have hc2 := ng_cell p L 2 1 0 9 ha (by omega) hng hl2 hh2 h2
  change NgCell (p 2) 1 0 9 (carry p 3) (carry p (L-3)) at hc2
  obtain ⟨hp2,hh3⟩ := ng_one_zero_nine_wrap _ _ _ hc2
  have hs : carry p 3 ≤ 1 := carry_bounded p L ha.2.2.1 3 (by omega)
  have hc3 := ng_cell p L 3 (carry p 3) 0 (4+14*v)
    ha (by omega) hng rfl hh3 h3
  change NgCell (p 3) (carry p 3) 0 (4+14*v)
    (carry p 4) (carry p (L-4)) at hc3
  obtain ⟨hp3,hl4,hh4⟩ :=
    ng_five_two_nine_fourth_scalar (p 3) v (carry p 3)
      (carry p 4) (carry p (L-4)) hv hs hc3
  refine ⟨hng,carry p 3,hs,?_,?_,?_⟩
  · simp only [hp0,hp1,hp2,hp3]
  · simp only [show carry p 0 = 0 from rfl,hl1,hl2,hl4]
  · simp only [hng,hh1,hh2,hh3,hh4]

private theorem incoming_two_eleven_four_two_plus_seven_profile
    (p : Nat → Nat) (L v : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (hv : v ≤ 1)
    (h0 : nextColumns p L 0 = 2) (h1 : nextColumns p L 1 = 11)
    (h2 : nextColumns p L 2 = 4) (h3 : nextColumns p L 3 = 2+7*v) :
    carry p L = 0 ∧ ∃ a : Nat, a ≤ 1 ∧ a ≤ v ∧
      [p 0,p 1,p 2,p 3] = [1,5,12,4*v+5*a] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,0,0,1,a] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] =
        [0,0,1,0,1-v] := by
  have hng := two_eleven_small_third_forces_nongrowing p L 4 ha _hL
    (by decide) h0 h1 h2
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 2 _ _
    (ng_cell p L 0 0 0 2 ha (by omega) hng rfl
      (by simpa only [Nat.sub_zero] using hng) h0)
  change p 0 = 1 at hp0
  change carry p 1 = 0 at hl1
  change carry p (L-1) = 0 at hh1
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_zero _ 11 _ _
    (ng_cell p L 1 0 0 11 ha (by omega) hng hl1 hh1 h1)
  change p 1 = 5 at hp1
  change carry p 2 = 0 at hl2
  change carry p (L-2) = 1 at hh2
  obtain ⟨hp2,hl3,hh3⟩ := ng_zero_one_four_scalar _ _ _
    (ng_cell p L 2 0 1 4 ha (by omega) hng hl2 hh2 h2)
  change carry p 3 = 1 at hl3
  change carry p (L-3) = 0 at hh3
  have hc3 := ng_cell p L 3 1 0 (2+7*v) ha (by omega) hng hl3 hh3 h3
  change NgCell (p 3) 1 0 (2+7*v) (carry p 4) (carry p (L-4)) at hc3
  obtain ⟨hp3,hh4,hav⟩ :=
    ng_two_eleven_four_fourth_scalar (p 3) v (carry p 4) (carry p (L-4)) hv hc3
  have hab : carry p 4 ≤ 1 := carry_bounded p L ha.2.2.1 4 (by omega)
  refine ⟨hng,carry p 4,hab,hav,?_,?_,?_⟩
  · simp only [hp0,hp1,hp2,hp3]
  · simp only [show carry p 0 = 0 from rfl,hl1,hl2,hl3]
  · simp only [hng,hh1,hh2,hh3,hh4]

/-- Both corrected fourth4/18 routes from the SAME actual five-two-nine row.
The s=1 port is [2,11,9,1+7*v]; the s=0 port continues only at v=1. -/
theorem actual196_five_two_nine_return_frontier
    (k W v : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W) (hv : v ≤ 1)
    (h0 : columnSum d W 0 = 5) (h1 : columnSum d W 1 = 2)
    (h2 : columnSum d W 2 = 9) (h3 : columnSum d W 3 = 4+14*v) :
    0 < k ∧ (k-1) < k ∧ ∃ p : Nat → Nat, ∃ s : Nat,
      s ≤ 1 ∧ Canonical (orbit 196 (k-1)) p W ∧
      Admissible W (columnSum p W) ∧
      carry (columnSum p W) W = 0 ∧
      nextWidth (columnSum p W) W = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum p W) W i = columnSum d W i) ∧
      [columnSum p W 0,columnSum p W 1,columnSum p W 2,columnSum p W 3] =
        [2,11,4+5*s,2+7*v-s] ∧
      [carry (columnSum p W) 0,carry (columnSum p W) 1,carry (columnSum p W) 2,
       carry (columnSum p W) 3,carry (columnSum p W) 4] = [0,0,1,s,0] ∧
      [carry (columnSum p W) W,carry (columnSum p W) (W-1),
       carry (columnSum p W) (W-2),carry (columnSum p W) (W-3),
       carry (columnSum p W) (W-4)] = [0,1,0,0,s] ∧
      ((s = 1 ∧
        [columnSum p W 0,columnSum p W 1,columnSum p W 2,columnSum p W 3] =
          [2,11,9,1+7*v]) ∨
       (s = 0 ∧ v = 1 ∧ ((k-1)-1) < (k-1) ∧ ∃ q : Nat → Nat,
        Canonical (orbit 196 ((k-1)-1)) q W ∧
        Admissible W (columnSum q W) ∧
        carry (columnSum q W) W = 0 ∧
        nextWidth (columnSum q W) W = W ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum q W) W i = columnSum p W i) ∧
        [columnSum q W 0,columnSum q W 1,columnSum q W 2,columnSum q W 3] =
          [1,5,12,9] ∧
        [carry (columnSum q W) 0,carry (columnSum q W) 1,carry (columnSum q W) 2,
         carry (columnSum q W) 3,carry (columnSum q W) 4] = [0,0,0,1,1] ∧
        [carry (columnSum q W) W,carry (columnSum q W) (W-1),
         carry (columnSum q W) (W-2),carry (columnSum q W) (W-3),
         carry (columnSum q W) (W-4)] = [0,0,1,0,0])) := by
  have hk := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hcanP,haP,hL,hnextP,hjoinP⟩ :=
    actual_predecessor k W d hk hcanon hW
  obtain ⟨hngP,s,hs,hpreP,hlowP,hhighP⟩ :=
    incoming_five_two_nine_four_plus_fourteen_profile (columnSum p L) L v haP hL hv
      ((hjoinP 0 (by omega)).trans h0) ((hjoinP 1 (by omega)).trans h1)
      ((hjoinP 2 (by omega)).trans h2) ((hjoinP 3 (by omega)).trans h3)
  have hLW : L = W := by simpa only [nextWidth,if_pos hngP] using hnextP
  subst L
  refine ⟨hk,by omega,p,s,hs,hcanP,haP,hngP,hnextP,hjoinP,hpreP,hlowP,hhighP,?_⟩
  by_cases hs1 : s = 1
  · left
    refine ⟨hs1,?_⟩
    have hthird : 4+5*s = 9 := by omega
    have hfourth : 2+7*v-s = 1+7*v := by omega
    simpa only [hthird,hfourth] using hpreP
  · have hs0 : s = 0 := by omega
    have hvals := hpreP
    simp only [List.cons.injEq,and_true] at hvals
    obtain ⟨hp0,hp1,hp2,hp3⟩ := hvals
    have hp2four : columnSum p W 2 = 4 := by
      simpa only [hs0,Nat.mul_zero,Nat.add_zero] using hp2
    have hp3' : columnSum p W 3 = 2+7*v := by
      simpa only [hs0,Nat.sub_zero] using hp3
    have hkP := actual_positive_clock (k-1) W p hcanP hW
    obtain ⟨q,J,hcanQ,haQ,hJ,hnextQ,hjoinQ⟩ :=
      actual_predecessor (k-1) W p hkP hcanP hW
    obtain ⟨hngQ,a,ha,hav,hpreQ,hlowQ,hhighQ⟩ :=
      incoming_two_eleven_four_two_plus_seven_profile (columnSum q J) J v haQ hJ hv
        ((hjoinQ 0 (by omega)).trans hp0) ((hjoinQ 1 (by omega)).trans hp1)
        ((hjoinQ 2 (by omega)).trans hp2four) ((hjoinQ 3 (by omega)).trans hp3')
    have hJW : J = W := by simpa only [nextWidth,if_pos hngQ] using hnextQ
    subst J
    have hqvals := hpreQ
    simp only [List.cons.injEq,and_true] at hqvals
    obtain ⟨hq0,hq1,hq2,hq3⟩ := hqvals
    have hbound := NongrowingReturnObstructions.actual196_one_five_twelve_fourth_ge_seven
      ((k-1)-1) W q hcanQ hW hq0 hq1 hq2
    have hv1 : v = 1 := by omega
    have ha1 : a = 1 := by omega
    right
    refine ⟨hs0,hv1,by omega,q,hcanQ,haQ,hngQ,hnextQ,hjoinQ,?_,?_,?_⟩
    · simpa only [hv1,ha1,Nat.mul_one,Nat.reduceAdd] using hpreQ
    · simpa only [ha1] using hlowQ
    · simpa only [hv1,Nat.sub_self] using hhighQ

end P196.Actual196NongrowthAdjacency.FiveTwoNineReturnFrontier

#print axioms P196.Actual196NongrowthAdjacency.FiveTwoNineReturnFrontier.actual196_five_two_nine_return_frontier
