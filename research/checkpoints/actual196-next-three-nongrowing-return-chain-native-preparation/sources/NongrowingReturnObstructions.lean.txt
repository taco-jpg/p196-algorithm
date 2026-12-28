import P196.Foundations.LychrelDigitSums
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
SOURCE_ONLY_UNCOMPILED. Incoming [1,5,12] has fourth column at least7,
and incoming [11,18] is impossible. The actual [2,11,9] reduction
uses its SAME canonical growing predecessor to exclude that width arm.
Its nongrowing source third retains BOTH9 and14, correlated with
the low third carry. The fourth cell remains fully expanded.
This module does not assert a closed return family or an orbit occurrence.
-/
namespace P196.Actual196NongrowthAdjacency.NongrowingReturnObstructions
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

private theorem one_five_second_scalar
    (x a b : Nat) (_hx : x ≤ 18) (_ha : a ≤ 1) (_hb : b ≤ 1)
    (_ht : a = (x+b)/10)
    (_he : 5 = (x+1)%10 + (10+a)%10) :
    x = 4+9*a := by omega

private theorem one_five_twelve_third_scalar
    (x a b c : Nat) (_hx : x ≤ 18)
    (_ha : a ≤ 1) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (_hback : b = (x+c)/10)
    (_hemit : 12 = (x+a)%10+(4+9*a+b)%10) :
    x = 8+9*b := by omega

private theorem two_eleven_growing_second_scalar
    (x a b : Nat) (_hx : x ≤ 18) (_ha : a ≤ 1) (_hb : b ≤ 1)
    (_hback : a = (x+b)/10)
    (_hemit : 11 = (x+1)%10+(11+a)%10) :
    x = 18 ∧ a = 1 := by
  have haCases : a = 0 ∨ a = 1 := by omega
  rcases haCases with rfl | rfl
  all_goals constructor <;> omega

private theorem two_eleven_nine_third_scalar
    (x a b : Nat) (hn : NgCell x 0 1 9 a b) :
    x = 9+5*a ∧ b = 1 := by
  rcases hn with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  constructor <;> omega

theorem admissible_one_five_twelve_fourth_ge_seven
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 1) (h1 : nextColumns p L 1 = 5)
    (h2 : nextColumns p L 2 = 12) :
    7 ≤ nextColumns p L 3 := by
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
  have hab : a ≤ 1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hbb : b ≤ 1 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hcb : c ≤ 1 := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have hx1 := ha.2.2.1 1 (by omega)
  have hx2 := ha.2.2.1 2 (by omega)
  have hback1 := high_transition p L 1 ha (by omega)
  change a = (p 1+b)/10 at hback1
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 = (p 1+carry p 1)%10+(p 0+a)%10 at he1
  rw [h1,hp0,hl1] at he1
  have hp1 := one_five_second_scalar (p 1) a b hx1 hab hbb hback1 he1
  have hl2 : carry p 2 = a := by
    change (p 1+carry p 1)/10 = a
    rw [hp1,hl1]
    omega
  have hback2 := high_transition p L 2 ha (by omega)
  change b = (p 2+c)/10 at hback2
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 = (p 2+carry p 2)%10+(p 1+b)%10 at he2
  rw [h2,hp1,hl2] at he2
  have hp2 := one_five_twelve_third_scalar (p 2) a b c hx2 hab hbb hcb hback2 he2
  have hl3 : carry p 3 = b := by
    change (p 2+carry p 2)/10 = b
    rw [hp2,hl2]
    omega
  have he3 := growing_emission p L 3 ha (by decide) (by omega) hg
  change nextColumns p L 3 = (p 3+carry p 3)%10+(p 2+c)%10 at he3
  rw [hp2,hl3] at he3
  have hright : 7 ≤ (8+9*b+c)%10 := by omega
  omega

theorem no_admissible_into_eleven_eighteen
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 2 ≤ L)
    (h0 : nextColumns p L 0 = 11) (h1 : nextColumns p L 1 = 18) :
    False := by
  by_cases hng : carry p L = 0
  · obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 11 _ _
      (ng_cell p L 0 0 0 11 ha (by omega) hng rfl
        (by simpa only [Nat.sub_zero] using hng) h0)
    change carry p 1 = 0 at hl1
    change carry p (L-1) = 1 at hh1
    have hc1 := ng_cell p L 1 0 1 18 ha (by omega) hng hl1 hh1 h1
    rcases hc1 with ⟨_hx1,_hl2,_hh2,_ht1,_hu1,_he1⟩
    omega
  · have hbnd := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    have hh := growing_head p L 11 ha hg h0
    rcases hh with ⟨hx0,hl1b,hh1b,he0,ht0⟩
    have hp0 : p 0 = 10 := by omega
    have hl1 : carry p 1 = 0 := by omega
    have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
    change nextColumns p L 1 =
      (p 1+carry p 1)%10+(p 0+carry p (L-1))%10 at he1
    rw [h1,hp0,hl1] at he1
    have hmod := Nat.mod_lt (p 1+0) (by decide : 0 < 10)
    have hright : (10+carry p (L-1))%10 ≤ 1 := by omega
    omega

theorem actual196_one_five_twelve_fourth_ge_seven
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 1) (h1 : columnSum d W 1 = 5)
    (h2 : columnSum d W 2 = 12) :
    7 ≤ columnSum d W 3 := by
  have hk : 0 < k := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hcanP,haP,hL4,hnextP,hjoinP⟩ :=
    actual_predecessor k W d hk hcanon hW
  have hbound := admissible_one_five_twelve_fourth_ge_seven (columnSum p L) L haP hL4
    ((hjoinP 0 (by omega)).trans h0) ((hjoinP 1 (by omega)).trans h1)
    ((hjoinP 2 (by omega)).trans h2)
  simpa only [hjoinP 3 (by omega)] using hbound

theorem actual196_eleven_eighteen_impossible
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 11) (h1 : columnSum d W 1 = 18) :
    False := by
  have hk : 0 < k := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hcanP,haP,hL4,hnextP,hjoinP⟩ :=
    actual_predecessor k W d hk hcanon hW
  exact no_admissible_into_eleven_eighteen (columnSum p L) L haP (by omega)
    ((hjoinP 0 (by omega)).trans h0) ((hjoinP 1 (by omega)).trans h1)

private theorem two_eleven_nine_width_six
    (p : Nat → Nat) (W : Nat) (ha : Admissible W p)
    (hW : 5 ≤ W) (h2 : p 2 = 9) : 6 ≤ W := by
  by_cases hsmall : 6 ≤ W
  · exact hsmall
  apply False.elim
  have hW5 : W = 5 := by omega
  have hcentral := ha.2.2.2.2 2 (by omega) (by omega)
  rw [h2] at hcentral
  omega

private theorem nongrowing_two_eleven_nine_profile
    (p : Nat → Nat) (W : Nat) (ha : Admissible W p) (_hW : 4 ≤ W)
    (hng : carry p W = 0)
    (h0 : nextColumns p W 0 = 2) (h1 : nextColumns p W 1 = 11)
    (h2 : nextColumns p W 2 = 9) :
    ∃ s x a b : Nat,
      s ≤ 1 ∧ x ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1 ∧
      [p 0,p 1,p 2,p 3] = [1,5,9+5*s,x] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,0,0,s,a] ∧
      [carry p W,carry p (W-1),carry p (W-2),
       carry p (W-3),carry p (W-4)] = [0,0,1,1,b] ∧
      a = (x+s)/10 ∧ 1 = (x+b)/10 ∧
      nextColumns p W 3+10*(a+1) = 2*x+s+b := by
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 2 _ _
    (ng_cell p W 0 0 0 2 ha (by omega) hng rfl
      (by simpa only [Nat.sub_zero] using hng) h0)
  change p 0 = 1 at hp0
  change carry p 1 = 0 at hl1
  change carry p (W-1) = 0 at hh1
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_zero _ 11 _ _
    (ng_cell p W 1 0 0 11 ha (by omega) hng hl1 hh1 h1)
  change p 1 = 5 at hp1
  change carry p 2 = 0 at hl2
  change carry p (W-2) = 1 at hh2
  obtain ⟨hp2,hh3⟩ := two_eleven_nine_third_scalar _ _ _
    (ng_cell p W 2 0 1 9 ha (by omega) hng hl2 hh2 h2)
  change p 2 = 9+5*carry p 3 at hp2
  change carry p (W-3) = 1 at hh3
  have hs : carry p 3 ≤ 1 := carry_bounded p W ha.2.2.1 3 (by omega)
  have hc3 := ng_cell p W 3 (carry p 3) 1 (nextColumns p W 3)
    ha (by omega) hng rfl hh3 rfl
  change NgCell (p 3) (carry p 3) 1 (nextColumns p W 3)
    (carry p 4) (carry p (W-4)) at hc3
  rcases hc3 with ⟨hx,hab,hbb,haq,hbq,he⟩
  refine ⟨carry p 3,p 3,carry p 4,carry p (W-4),hs,hx,hab,hbb,?_,?_,?_,haq,hbq,he⟩
  · simp only [hp0,hp1,hp2]
  · simp only [show carry p 0 = 0 from rfl,hl1,hl2]
  · simp only [hng,hh1,hh2,hh3]

theorem actual196_two_eleven_nine_incoming
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 2) (h1 : columnSum d W 1 = 11)
    (h2 : columnSum d W 2 = 9) :
    6 ≤ W ∧ 0 < k ∧ (k-1) < k ∧
      ∃ p : Nat → Nat, ∃ s x a b : Nat,
        Canonical (orbit 196 (k-1)) p W ∧
        Admissible W (columnSum p W) ∧
        carry (columnSum p W) W = 0 ∧
        nextWidth (columnSum p W) W = W ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum p W) W i = columnSum d W i) ∧
        s ≤ 1 ∧ x ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1 ∧
        [columnSum p W 0,columnSum p W 1,columnSum p W 2,columnSum p W 3] =
          [1,5,9+5*s,x] ∧
        [carry (columnSum p W) 0,carry (columnSum p W) 1,carry (columnSum p W) 2,
         carry (columnSum p W) 3,carry (columnSum p W) 4] = [0,0,0,s,a] ∧
        [carry (columnSum p W) W,carry (columnSum p W) (W-1),
         carry (columnSum p W) (W-2),carry (columnSum p W) (W-3),
         carry (columnSum p W) (W-4)] = [0,0,1,1,b] ∧
        a = (x+s)/10 ∧ 1 = (x+b)/10 ∧
        columnSum d W 3+10*(a+1) = 2*x+s+b := by
  have haD : Admissible W (columnSum d W) :=
    NormalizationBridge.canonical_admissible (orbit 196 k) d W hcanon
  have hW6 := two_eleven_nine_width_six (columnSum d W) W haD hW h2
  have hk : 0 < k := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hcanP,haP,hL4,hnextP,hjoinP⟩ :=
    actual_predecessor k W d hk hcanon hW
  have hng : carry (columnSum p L) L = 0 := by
    by_cases hn : carry (columnSum p L) L = 0
    · exact hn
    apply False.elim
    have hbnd := carry_bounded (columnSum p L) L haP.2.2.1 L (Nat.le_refl L)
    have hg : carry (columnSum p L) L = 1 := by omega
    have hLW : L+1 = W := by
      simpa only [nextWidth,if_neg hn] using hnextP
    have hL5 : 5 ≤ L := by omega
    obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 2 (by decide) (by decide)
      (growing_head (columnSum p L) L 2 haP hg ((hjoinP 0 (by omega)).trans h0))
    have hab := carry_bounded (columnSum p L) L haP.2.2.1 (L-1) (Nat.sub_le L 1)
    have hbb := carry_bounded (columnSum p L) L haP.2.2.1 (L-2) (Nat.sub_le L 2)
    have hx1 := haP.2.2.1 1 (by omega)
    have hback1 := high_transition (columnSum p L) L 1 haP (by omega)
    have he1 := growing_emission (columnSum p L) L 1 haP (by decide) (by omega) hg
    change nextColumns (columnSum p L) L 1 =
      (columnSum p L 1+carry (columnSum p L) 1)%10+
      (columnSum p L 0+carry (columnSum p L) (L-1))%10 at he1
    have hn1 := (hjoinP 1 (by omega)).trans h1
    rw [hn1,hp0,hl1] at he1
    obtain ⟨hp1,hh1⟩ := two_eleven_growing_second_scalar (columnSum p L 1)
      (carry (columnSum p L) (L-1)) (carry (columnSum p L) (L-2))
      hx1 hab hbb hback1 he1
    exact actual196_eleven_eighteen_impossible (k-1) L p hcanP hL5 hp0 hp1
  have hLW : L = W := by
    simpa only [nextWidth,if_pos hng] using hnextP
  subst L
  obtain ⟨s,x,a,b,hs,hx,hab,hbb,hpre,hlow,hhigh,haq,hbq,he⟩ :=
    nongrowing_two_eleven_nine_profile (columnSum p W) W haP hL4 hng
      ((hjoinP 0 (by omega)).trans h0) ((hjoinP 1 (by omega)).trans h1)
      ((hjoinP 2 (by omega)).trans h2)
  refine ⟨hW6,hk,by omega,p,s,x,a,b,hcanP,haP,hng,hnextP,hjoinP,
    hs,hx,hab,hbb,hpre,hlow,hhigh,haq,hbq,?_⟩
  simpa only [hjoinP 3 (by omega)] using he

end P196.Actual196NongrowthAdjacency.NongrowingReturnObstructions

#print axioms P196.Actual196NongrowthAdjacency.NongrowingReturnObstructions.admissible_one_five_twelve_fourth_ge_seven
#print axioms P196.Actual196NongrowthAdjacency.NongrowingReturnObstructions.no_admissible_into_eleven_eighteen
#print axioms P196.Actual196NongrowthAdjacency.NongrowingReturnObstructions.actual196_one_five_twelve_fourth_ge_seven
#print axioms P196.Actual196NongrowthAdjacency.NongrowingReturnObstructions.actual196_eleven_eighteen_impossible
#print axioms P196.Actual196NongrowthAdjacency.NongrowingReturnObstructions.actual196_two_eleven_nine_incoming
