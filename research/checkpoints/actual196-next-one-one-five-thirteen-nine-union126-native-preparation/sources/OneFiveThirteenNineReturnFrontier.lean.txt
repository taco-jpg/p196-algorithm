import P196.Foundations.LychrelDigitSums
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction
import P196.Actual196NongrowthAdjacency.FiveTwoNineReturnFrontier

/-!
SOURCE_ONLY_UNCOMPILED. The retained actual [1,5,13,9] branch is
studied through its SAME history toward an earlier actual [2,11,9,1] port.
The proposed source preserves the growing bits until the actual cuts apply.
Copied private declarations retain their exact recorded donor provenance.
No local profile is asserted to occur in the orbit.
-/

namespace P196.Actual196NongrowthAdjacency.OneFiveThirteenNineReturnFrontier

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

private theorem ng_one_zero_nine_wrap
    (x a b : Nat) (h : NgCell x 1 0 9 a b) :
    x = 4+5*a ∧ b = 0 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  exact ⟨by omega,by omega⟩

private theorem ng_zero_one_four_scalar
    (x a b : Nat) (h : NgCell x 0 1 4 a b) :
    x = 12 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx,_ha,_hb,hl,_hh,_he⟩
  have hx : x = 12 := by omega
  have ha1 : a = 1 := by
    simpa only [hx,Nat.add_zero,Nat.reduceDiv] using hl
  have hb0 : b = 0 := by omega
  exact ⟨hx,ha1,hb0⟩

private theorem one_five_second_scalar
    (x a b : Nat) (_hx : x ≤ 18) (_ha : a ≤ 1) (_hb : b ≤ 1)
    (_ht : a = (x+b)/10)
    (_he : 5 = (x+1)%10 + (10+a)%10) :
    x = 4+9*a := by omega

private theorem one_five_thirteen_third_scalar
    (x a b c : Nat) (_hx : x ≤ 18)
    (_ha : a ≤ 1) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (_hback : b = (x+c)/10)
    (_hemit : 13 = (x+a)%10+(4+9*a+b)%10) :
    x = 9+9*b ∧ a ≤ b ∧ c ≤ b := by
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem ten_four_growing_second_scalar
    (x a b : Nat) (_hx : x ≤ 18) (_ha : a ≤ 1) (_hb : b ≤ 1)
    (_hback : 1 = (x+b)/10) (_hemit : 4+9*a = x%10) :
    a = 0 ∧ x = 14 := by
  constructor <;> omega

private theorem ten_four_eighteen_forces_nongrowing
    (p : Nat → Nat) (L a : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (hab : a ≤ 1)
    (h0 : nextColumns p L 0 = 10) (h1 : nextColumns p L 1 = 4+9*a)
    (h2 : nextColumns p L 2 = 18) : carry p L = 0 := by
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
    have hx1 := ha.2.2.1 1 (by omega)
    have hback1 := high_transition p L 1 ha (by omega)
    change carry p (L-1) = (p 1+b)/10 at hback1
    rw [hh1] at hback1
    have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
    change nextColumns p L 1 = (p 1+carry p 1)%10+(p 0+carry p (L-1))%10 at he1
    simp only [h1,hp0,hl1,hh1,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at he1
    obtain ⟨ha0,hp1⟩ := ten_four_growing_second_scalar (p 1) a b hx1 hab hb hback1 he1
    have hl2 : carry p 2 = 1 := by
      change (p 1+carry p 1)/10 = 1
      omega
    have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
    change nextColumns p L 2 = (p 2+carry p 2)%10+(p 1+b)%10 at he2
    rw [h2,hp1,hl2] at he2
    have hleft := Nat.mod_lt (p 2+1) (by decide : 0 < 10)
    have hright : (14+b)%10 ≤ 5 := by omega
    omega

private theorem incoming_ten_four_eighteen_nine_profile
    (p : Nat → Nat) (L a : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (hab : a ≤ 1)
    (h0 : nextColumns p L 0 = 10) (h1 : nextColumns p L 1 = 4+9*a)
    (h2 : nextColumns p L 2 = 18) (h3 : nextColumns p L 3 = 9) :
    a = 0 ∧ carry p L = 0 ∧
      [p 0,p 1,p 2,p 3] = [5,2,9,4] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,0,0,0,0] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] = [0,0,0,0,1] := by
  have hng := ten_four_eighteen_forces_nongrowing p L a ha _hL hab h0 h1 h2
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 10 _ _
    (ng_cell p L 0 0 0 10 ha (by omega) hng rfl
      (by simpa only [Nat.sub_zero] using hng) h0)
  change p 0 = 5 at hp0
  change carry p 1 = 0 at hl1
  change carry p (L-1) = 0 at hh1
  obtain ⟨hp1div,hl2,hh2mod⟩ := ng_zero_zero _ (4+9*a) _ _
    (ng_cell p L 1 0 0 (4+9*a) ha (by omega) hng hl1 hh1 h1)
  change carry p 2 = 0 at hl2
  have hp1 : p 1 = 2+4*a := by omega
  have hh2 : carry p (L-2) = a := by
    have haCases : a = 0 ∨ a = 1 := by omega
    rcases haCases with ha0 | ha1
    · simpa only [ha0,Nat.reduceMul,Nat.reduceAdd,Nat.reduceMod] using hh2mod
    · simpa only [ha1,Nat.reduceMul,Nat.reduceAdd,Nat.reduceMod] using hh2mod
  have hn2 := ng_cell p L 2 0 a 18 ha (by omega) hng hl2 hh2 h2
  change NgCell (p 2) 0 a 18 (carry p 3) (carry p (L-3)) at hn2
  rcases hn2 with ⟨hx2,hl3b,hh3b,he2,ht2,hv2⟩
  have ha0 : a = 0 := by omega
  have hp1' : p 1 = 2 := by omega
  have hp2 : p 2 = 9 := by omega
  have hl3 : carry p 3 = 0 := by omega
  have hh3 : carry p (L-3) = 0 := by omega
  obtain ⟨hp3,hl4,hh4⟩ := ng_zero_zero _ 9 _ _
    (ng_cell p L 3 0 0 9 ha (by omega) hng hl3 hh3 h3)
  change p 3 = 4 at hp3
  change carry p 4 = 0 at hl4
  change carry p (L-4) = 1 at hh4
  refine ⟨ha0,hng,?_,?_,?_⟩
  · simp only [hp0,hp1',hp2,hp3]
  · simp only [show carry p 0 = 0 from rfl,hl1,hl2,hl3,hl4]
  · simp only [hng,hh1,hh2,ha0,hh3,hh4]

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

private theorem ng_one_zero_four
    (x a b : Nat) (h : NgCell x 1 0 4 a b) :
    x = 1 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx,_ha,_hb,hl,hh,he⟩
  have hx : x = 1 := by omega
  have ha : a = 0 := by
    simpa only [hx,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv] using hl
  have hb : b = 1 := by omega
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

private theorem ng_zero_one_one
    (x a b : Nat) (h : NgCell x 0 1 1 a b) :
    x = 10 ∧ a = 1 ∧ b = 1 := by
  rcases h with ⟨_hx,_ha,_hb,hl,hh,he⟩
  have hx : x = 10 := by omega
  have ha : a = 1 := by
    simpa only [hx,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv] using hl
  have hb : b = 1 := by omega
  exact ⟨hx,ha,hb⟩

/-- Incoming [1,5,10] has fourth column at most sixteen. -/
theorem admissible_one_five_ten_fourth_le_sixteen
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 1) (h1 : nextColumns p L 1 = 5)
    (h2 : nextColumns p L 2 = 10) :
    nextColumns p L 3 ≤ 16 := by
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
  have hp2 := one_five_ten_third_scalar (p 2) a b c hx2 hab hbb hcb hback2 he2
  have he3 := growing_emission p L 3 ha (by decide) (by omega) hg
  change nextColumns p L 3 = (p 3+carry p 3)%10+(p 2+c)%10 at he3
  rw [hp2] at he3
  have hleft := Nat.mod_lt (p 3+carry p 3) (by decide : 0 < 10)
  have hright : (6+9*b+c)%10 ≤ 7 := by
    have hb01 : b = 0 ∨ b = 1 := by omega
    rcases hb01 with hb0 | hb1
    · rw [hb0]
      omega
    · rw [hb1]
      omega
  omega

/-- The same bound applies to every actual [1,5,10] row of width at least five. -/
theorem actual196_one_five_ten_fourth_le_sixteen
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 1) (h1 : columnSum d W 1 = 5)
    (h2 : columnSum d W 2 = 10) :
    columnSum d W 3 ≤ 16 := by
  have hk := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hcanP,haP,hL,hnextP,hjoinP⟩ :=
    actual_predecessor k W d hk hcanon hW
  have hbound := admissible_one_five_ten_fourth_le_sixteen (columnSum p L) L haP hL
    ((hjoinP 0 (by omega)).trans h0) ((hjoinP 1 (by omega)).trans h1)
    ((hjoinP 2 (by omega)).trans h2)
  simpa only [hjoinP 3 (by omega)] using hbound

private theorem incoming_ten_four_thirteen_eighteen_prefix
    (p : Nat → Nat) (L a : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (hab : a ≤ 1)
    (h0 : nextColumns p L 0 = 10) (h1 : nextColumns p L 1 = 4+9*a)
    (h2 : nextColumns p L 2 = 18) :
    a = 0 ∧ carry p L = 0 ∧
      [p 0,p 1,p 2] = [5,2,9] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3] = [0,0,0,0] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] = [0,0,0,0] := by
  have hng := ten_four_eighteen_forces_nongrowing p L a ha _hL hab h0 h1 h2
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 10 _ _
    (ng_cell p L 0 0 0 10 ha (by omega) hng rfl
      (by simpa only [Nat.sub_zero] using hng) h0)
  change p 0 = 5 at hp0
  change carry p 1 = 0 at hl1
  change carry p (L-1) = 0 at hh1
  obtain ⟨hp1div,hl2,hh2mod⟩ := ng_zero_zero _ (4+9*a) _ _
    (ng_cell p L 1 0 0 (4+9*a) ha (by omega) hng hl1 hh1 h1)
  change carry p 2 = 0 at hl2
  have hp1 : p 1 = 2+4*a := by omega
  have hh2 : carry p (L-2) = a := by
    have haCases : a = 0 ∨ a = 1 := by omega
    rcases haCases with ha0 | ha1
    · simpa only [ha0,Nat.reduceMul,Nat.reduceAdd,Nat.reduceMod] using hh2mod
    · simpa only [ha1,Nat.reduceMul,Nat.reduceAdd,Nat.reduceMod] using hh2mod
  have hn2 := ng_cell p L 2 0 a 18 ha (by omega) hng hl2 hh2 h2
  change NgCell (p 2) 0 a 18 (carry p 3) (carry p (L-3)) at hn2
  rcases hn2 with ⟨hx2,hl3b,hh3b,hl3eq,hh2eq,he2⟩
  have ha0 : a = 0 := by
    by_cases hn : a = 0
    · exact hn
    · apply False.elim
      have ha1 : a = 1 := by omega
      have hl301 : carry p 3 = 0 ∨ carry p 3 = 1 := by omega
      rcases hl301 with hl30 | hl31 <;> omega
  have hp1' : p 1 = 2 := by omega
  have hp2 : p 2 = 9 := by omega
  have hl3 : carry p 3 = 0 := by
    simpa only [hp2,Nat.add_zero,Nat.reduceDiv] using hl3eq
  have hh3 : carry p (L-3) = 0 := by omega
  refine ⟨ha0,hng,?_,?_,?_⟩
  · simp only [hp0,hp1',hp2]
  · simp only [show carry p 0 = 0 from rfl,hl1,hl2,hl3]
  · simp only [hng,hh1,hh2,ha0,hh3]

/-- The exterior [10,13,18] has no physical incoming width branch. -/
theorem no_admissible_into_ten_thirteen_eighteen
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 10) (h1 : nextColumns p L 1 = 13)
    (h2 : nextColumns p L 2 = 18) :
    False := by
  have h1' : nextColumns p L 1 = 4+9*1 := by
    simpa only [Nat.mul_one,Nat.reduceAdd] using h1
  obtain ⟨ha0,hng,hpre,hlow,hhigh⟩ :=
    incoming_ten_four_thirteen_eighteen_prefix p L 1 ha _hL (by decide) h0 h1' h2
  omega

/-- The physical three-column cut is transported through the actual predecessor. -/
theorem actual196_ten_thirteen_eighteen_impossible
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 13)
    (h2 : columnSum d W 2 = 18) :
    False := by
  have hk := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hcanP,haP,hL,hnextP,hjoinP⟩ :=
    actual_predecessor k W d hk hcanon hW
  exact no_admissible_into_ten_thirteen_eighteen (columnSum p L) L haP hL
    ((hjoinP 0 (by omega)).trans h0) ((hjoinP 1 (by omega)).trans h1)
    ((hjoinP 2 (by omega)).trans h2)

private theorem growing_ten_four_nine_third_scalar
    (x a b : Nat) (_hx : x ≤ 18) (_ha : a ≤ 1) (_hb : b ≤ 1)
    (_ht : a = (x+b)/10)
    (_he : 9 = (x+1)%10+(14+a)%10) :
    x = 4+9*a := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  rcases ha01 with rfl | rfl <;> omega

private theorem ten_four_nine_zero_forces_nongrowing
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 10) (h1 : nextColumns p L 1 = 4)
    (h2 : nextColumns p L 2 = 9) (h3 : nextColumns p L 3 = 0) :
    carry p L = 0 := by
  by_cases hn : carry p L = 0
  · exact hn
  · apply False.elim
    have hbound := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    have hhead := growing_head p L 10 ha hg h0
    rcases hhead with ⟨hx0,hl1b,hh1b,he0,ht0⟩
    have hp0 : p 0 = 9 := by omega
    have hl1 : carry p 1 = 0 := by omega
    have hh1 : carry p (L-1) = 1 := by omega
    let a := carry p (L-2)
    let b := carry p (L-3)
    have hab : a ≤ 1 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
    have hbb : b ≤ 1 := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
    have hx1 := ha.2.2.1 1 (by omega)
    have hx2 := ha.2.2.1 2 (by omega)
    have hback1 := high_transition p L 1 ha (by omega)
    change carry p (L-1) = (p 1+a)/10 at hback1
    rw [hh1] at hback1
    have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
    change nextColumns p L 1 = (p 1+carry p 1)%10+(p 0+carry p (L-1))%10 at he1
    rw [h1,hp0,hl1,hh1] at he1
    simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at he1
    have hp1 := growing_ten_four_second_scalar (p 1) a hx1 hab hback1 he1
    have hl2 : carry p 2 = 1 := by
      change (p 1+carry p 1)/10 = 1
      rw [hp1,hl1]
    have hback2 := high_transition p L 2 ha (by omega)
    change a = (p 2+b)/10 at hback2
    have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
    change nextColumns p L 2 = (p 2+carry p 2)%10+(p 1+a)%10 at he2
    rw [h2,hp1,hl2] at he2
    have hp2 := growing_ten_four_nine_third_scalar (p 2) a b hx2 hab hbb hback2 he2
    have hl3 : carry p 3 = a := by
      change (p 2+carry p 2)/10 = a
      rw [hp2,hl2]
      omega
    have he3 := growing_emission p L 3 ha (by decide) (by omega) hg
    change nextColumns p L 3 = (p 3+carry p 3)%10+(p 2+b)%10 at he3
    rw [h3,hp2,hl3] at he3
    have hright : 3 ≤ (4+9*a+b)%10 := by
      rcases (show a = 0 ∨ a = 1 by omega) with ha0 | ha1
      · rw [ha0]
        omega
      · rw [ha1]
        omega
    omega

private theorem ng_zero_one_ten
    (x a b : Nat) (h : NgCell x 0 1 10 a b) :
    x = 15 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx,_ha,_hb,hl,hh,he⟩
  have hx : x = 15 := by omega
  have ha : a = 1 := by
    simpa only [hx,Nat.add_zero,Nat.reduceDiv] using hl
  have hb : b = 0 := by omega
  exact ⟨hx,ha,hb⟩

private theorem ng_one_one_fifteen
    (x a b : Nat) (h : NgCell x 1 1 15 a b) :
    x = 17 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx,_ha,_hb,hl,hh,he⟩
  have hx : x = 17 := by omega
  have ha : a = 1 := by
    simpa only [hx,Nat.reduceAdd,Nat.reduceDiv] using hl
  have hb : b = 0 := by omega
  exact ⟨hx,ha,hb⟩

private theorem ng_one_zero_zero_impossible
    (x a b : Nat) (h : NgCell x 1 0 0 a b) : False := by
  rcases h with ⟨_hx,ha,_hb,hl,hh,he⟩
  have ha01 : a = 0 ∨ a = 1 := by omega
  rcases ha01 with ha0 | ha1 <;> omega

private theorem incoming_ten_four_nine_zero_profile
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 10) (h1 : nextColumns p L 1 = 4)
    (h2 : nextColumns p L 2 = 9) (h3 : nextColumns p L 3 = 0) :
    carry p L = 0 ∧
      [p 0,p 1,p 2,p 3] = [5,2,4,10] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,0,0,0,1] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] = [0,0,0,1,0] := by
  have hng := ten_four_nine_zero_forces_nongrowing p L ha _hL h0 h1 h2 h3
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 10 _ _
    (ng_cell p L 0 0 0 10 ha (by omega) hng rfl
      (by simpa only [Nat.sub_zero] using hng) h0)
  change p 0 = 5 at hp0
  change carry p 1 = 0 at hl1
  change carry p (L-1) = 0 at hh1
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_zero _ 4 _ _
    (ng_cell p L 1 0 0 4 ha (by omega) hng hl1
      hh1 h1)
  change p 1 = 2 at hp1
  change carry p 2 = 0 at hl2
  change carry p (L-2) = 0 at hh2
  obtain ⟨hp2,hl3,hh3⟩ := ng_zero_zero _ 9 _ _
    (ng_cell p L 2 0 0 9 ha (by omega) hng hl2
      hh2 h2)
  change p 2 = 4 at hp2
  change carry p 3 = 0 at hl3
  change carry p (L-3) = 1 at hh3
  obtain ⟨hp3,hl4,hh4⟩ := ng_zero_one_zero _ _ _
    (ng_cell p L 3 0 1 0 ha (by omega) hng hl3
      hh3 h3)
  change p 3 = 10 at hp3
  change carry p 4 = 1 at hl4
  change carry p (L-4) = 0 at hh4
  refine ⟨hng,?_,?_,?_⟩
  · simp only [hp0,hp1,hp2,hp3]
  · simp only [show carry p 0 = 0 from rfl,hl1,hl2,hl3,hl4]
  · simp only [hng,hh1,hh2,hh3,hh4]

private theorem incoming_five_two_four_ten_profile
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 5) (h1 : nextColumns p L 1 = 2)
    (h2 : nextColumns p L 2 = 4) (h3 : nextColumns p L 3 = 10) :
    carry p L = 0 ∧
      [p 0,p 1,p 2,p 3] = [2,11,1,15] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,0,1,0,1] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] = [0,1,0,1,0] := by
  have hng := five_two_forces_nongrowing p L ha _hL h0 h1
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 5 _ _
    (ng_cell p L 0 0 0 5 ha (by omega) hng rfl
      (by simpa only [Nat.sub_zero] using hng) h0)
  change p 0 = 2 at hp0
  change carry p 1 = 0 at hl1
  change carry p (L-1) = 1 at hh1
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_one_two _ _ _
    (ng_cell p L 1 0 1 2 ha (by omega) hng hl1
      hh1 h1)
  change p 1 = 11 at hp1
  change carry p 2 = 1 at hl2
  change carry p (L-2) = 0 at hh2
  obtain ⟨hp2,hl3,hh3⟩ := ng_one_zero_four _ _ _
    (ng_cell p L 2 1 0 4 ha (by omega) hng hl2
      hh2 h2)
  change p 2 = 1 at hp2
  change carry p 3 = 0 at hl3
  change carry p (L-3) = 1 at hh3
  obtain ⟨hp3,hl4,hh4⟩ := ng_zero_one_ten _ _ _
    (ng_cell p L 3 0 1 10 ha (by omega) hng hl3
      hh3 h3)
  change p 3 = 15 at hp3
  change carry p 4 = 1 at hl4
  change carry p (L-4) = 0 at hh4
  refine ⟨hng,?_,?_,?_⟩
  · simp only [hp0,hp1,hp2,hp3]
  · simp only [show carry p 0 = 0 from rfl,hl1,hl2,hl3,hl4]
  · simp only [hng,hh1,hh2,hh3,hh4]

private theorem incoming_two_eleven_one_fifteen_profile
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 2) (h1 : nextColumns p L 1 = 11)
    (h2 : nextColumns p L 2 = 1) (h3 : nextColumns p L 3 = 15) :
    carry p L = 0 ∧
      [p 0,p 1,p 2,p 3] = [1,5,10,17] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,0,0,1,1] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] = [0,0,1,1,0] := by
  have hng := two_eleven_small_third_forces_nongrowing p L 1 ha _hL (by decide) h0 h1 h2
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 2 _ _
    (ng_cell p L 0 0 0 2 ha (by omega) hng rfl
      (by simpa only [Nat.sub_zero] using hng) h0)
  change p 0 = 1 at hp0
  change carry p 1 = 0 at hl1
  change carry p (L-1) = 0 at hh1
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_zero _ 11 _ _
    (ng_cell p L 1 0 0 11 ha (by omega) hng hl1
      hh1 h1)
  change p 1 = 5 at hp1
  change carry p 2 = 0 at hl2
  change carry p (L-2) = 1 at hh2
  obtain ⟨hp2,hl3,hh3⟩ := ng_zero_one_one _ _ _
    (ng_cell p L 2 0 1 1 ha (by omega) hng hl2
      hh2 h2)
  change p 2 = 10 at hp2
  change carry p 3 = 1 at hl3
  change carry p (L-3) = 1 at hh3
  obtain ⟨hp3,hl4,hh4⟩ := ng_one_one_fifteen _ _ _
    (ng_cell p L 3 1 1 15 ha (by omega) hng hl3
      hh3 h3)
  change p 3 = 17 at hp3
  change carry p 4 = 1 at hl4
  change carry p (L-4) = 0 at hh4
  refine ⟨hng,?_,?_,?_⟩
  · simp only [hp0,hp1,hp2,hp3]
  · simp only [show carry p 0 = 0 from rfl,hl1,hl2,hl3,hl4]
  · simp only [hng,hh1,hh2,hh3,hh4]

private theorem incoming_ten_four_eighteen_zero_profile
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 10) (h1 : nextColumns p L 1 = 4)
    (h2 : nextColumns p L 2 = 18) (h3 : nextColumns p L 3 = 0) :
    carry p L = 0 ∧
      [p 0,p 1,p 2,p 3] = [5,2,9,0] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,0,0,0,0] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] =
        [0,0,0,0,0] := by
  have h1' : nextColumns p L 1 = 4+9*0 := by
    simpa only [Nat.mul_zero,Nat.add_zero] using h1
  obtain ⟨ha0,hng,hpre3,hlow3,hhigh3⟩ :=
    incoming_ten_four_thirteen_eighteen_prefix p L 0 ha _hL (by decide) h0 h1' h2
  have hp := hpre3
  have hl := hlow3
  have hh := hhigh3
  simp only [List.cons.injEq,and_true] at hp hl hh
  obtain ⟨hp3,hl4,hh4⟩ := ng_zero_zero _ 0 _ _
    (ng_cell p L 3 0 0 0 ha (by omega) hng hl.2.2.2 hh.2.2.2 h3)
  change p 3 = 0 at hp3
  change carry p 4 = 0 at hl4
  change carry p (L-4) = 0 at hh4
  refine ⟨hng,?_,?_,?_⟩
  · simp only [hp.1,hp.2.1,hp.2.2,hp3]
  · simp only [hl.1,hl.2.1,hl.2.2.1,hl.2.2.2,hl4]
  · simp only [hh.1,hh.2.1,hh.2.2.1,hh.2.2.2,hh4]

private theorem incoming_five_two_nine_zero_profile
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 5) (h1 : nextColumns p L 1 = 2)
    (h2 : nextColumns p L 2 = 9) (h3 : nextColumns p L 3 = 0) :
    carry p L = 0 ∧
      [p 0,p 1,p 2,p 3] = [2,11,4,0] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,0,1,0,0] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] =
        [0,1,0,0,0] := by
  have hng := five_two_forces_nongrowing p L ha _hL h0 h1
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 5 _ _
    (ng_cell p L 0 0 0 5 ha (by omega) hng rfl
      (by simpa only [Nat.sub_zero] using hng) h0)
  change p 0 = 2 at hp0
  change carry p 1 = 0 at hl1
  change carry p (L-1) = 1 at hh1
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_one_two _ _ _
    (ng_cell p L 1 0 1 2 ha (by omega) hng hl1 hh1 h1)
  change p 1 = 11 at hp1
  change carry p 2 = 1 at hl2
  change carry p (L-2) = 0 at hh2
  let s := carry p 3
  have hs : s ≤ 1 := carry_bounded p L ha.2.2.1 3 (by omega)
  obtain ⟨hp2,hh3⟩ := ng_one_zero_nine_wrap _ _ _
    (ng_cell p L 2 1 0 9 ha (by omega) hng hl2 hh2 h2)
  change p 2 = 4+5*s at hp2
  change carry p (L-3) = 0 at hh3
  have hc3 := ng_cell p L 3 s 0 0 ha (by omega) hng rfl hh3 h3
  change NgCell (p 3) s 0 0 (carry p 4) (carry p (L-4)) at hc3
  have hs0 : s = 0 := by
    by_cases hn : s = 0
    · exact hn
    · apply False.elim
      have hs1 : s = 1 := by omega
      exact ng_one_zero_zero_impossible _ _ _ (by simpa only [hs1] using hc3)
  have hp2' : p 2 = 4 := by omega
  have hl3 : carry p 3 = 0 := hs0
  obtain ⟨hp3,hl4,hh4⟩ := ng_zero_zero _ 0 _ _ (by simpa only [hs0] using hc3)
  change p 3 = 0 at hp3
  change carry p 4 = 0 at hl4
  change carry p (L-4) = 0 at hh4
  refine ⟨hng,?_,?_,?_⟩
  · simp only [hp0,hp1,hp2',hp3]
  · simp only [show carry p 0 = 0 from rfl,hl1,hl2,hl3,hl4]
  · simp only [hng,hh1,hh2,hh3,hh4]

private theorem no_admissible_into_two_eleven_four_zero
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 2) (h1 : nextColumns p L 1 = 11)
    (h2 : nextColumns p L 2 = 4) (h3 : nextColumns p L 3 = 0) :
    False := by
  have hng := two_eleven_small_third_forces_nongrowing p L 4 ha _hL
    (by decide) h0 h1 h2
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 2 _ _
    (ng_cell p L 0 0 0 2 ha (by omega) hng rfl
      (by simpa only [Nat.sub_zero] using hng) h0)
  change carry p 1 = 0 at hl1
  change carry p (L-1) = 0 at hh1
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_zero _ 11 _ _
    (ng_cell p L 1 0 0 11 ha (by omega) hng hl1 hh1 h1)
  change carry p 2 = 0 at hl2
  change carry p (L-2) = 1 at hh2
  obtain ⟨hp2,hl3,hh3⟩ := ng_zero_one_four_scalar _ _ _
    (ng_cell p L 2 0 1 4 ha (by omega) hng hl2 hh2 h2)
  change carry p 3 = 1 at hl3
  change carry p (L-3) = 0 at hh3
  exact ng_one_zero_zero_impossible _ _ _
    (ng_cell p L 3 1 0 0 ha (by omega) hng hl3 hh3 h3)

/-- The SAME three-NG history reaches actual [1,5,10,17], above its incoming bound. -/
theorem actual196_ten_four_nine_zero_impossible
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 4)
    (h2 : columnSum d W 2 = 9) (h3 : columnSum d W 3 = 0) :
    False := by
  have hk := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hcanP,haP,hL,hnextP,hjoinP⟩ :=
    actual_predecessor k W d hk hcanon hW
  obtain ⟨hngP,hpreP,hlowP,hhighP⟩ :=
    incoming_ten_four_nine_zero_profile (columnSum p L) L haP hL
      ((hjoinP 0 (by omega)).trans h0) ((hjoinP 1 (by omega)).trans h1)
      ((hjoinP 2 (by omega)).trans h2) ((hjoinP 3 (by omega)).trans h3)
  have hLW : L = W := by simpa only [nextWidth,if_pos hngP] using hnextP
  subst L
  have hp := hpreP
  simp only [List.cons.injEq,and_true] at hp
  have hkP := actual_positive_clock (k-1) W p hcanP hW
  obtain ⟨q,J,hcanQ,haQ,hJ,hnextQ,hjoinQ⟩ :=
    actual_predecessor (k-1) W p hkP hcanP hW
  obtain ⟨hngQ,hpreQ,hlowQ,hhighQ⟩ :=
    incoming_five_two_four_ten_profile (columnSum q J) J haQ hJ
      ((hjoinQ 0 (by omega)).trans hp.1) ((hjoinQ 1 (by omega)).trans hp.2.1)
      ((hjoinQ 2 (by omega)).trans hp.2.2.1) ((hjoinQ 3 (by omega)).trans hp.2.2.2)
  have hJW : J = W := by simpa only [nextWidth,if_pos hngQ] using hnextQ
  subst J
  have hq := hpreQ
  simp only [List.cons.injEq,and_true] at hq
  have hkQ := actual_positive_clock ((k-1)-1) W q hcanQ hW
  obtain ⟨r,M,hcanR,haR,hM,hnextR,hjoinR⟩ :=
    actual_predecessor ((k-1)-1) W q hkQ hcanQ hW
  obtain ⟨hngR,hpreR,hlowR,hhighR⟩ :=
    incoming_two_eleven_one_fifteen_profile (columnSum r M) M haR hM
      ((hjoinR 0 (by omega)).trans hq.1) ((hjoinR 1 (by omega)).trans hq.2.1)
      ((hjoinR 2 (by omega)).trans hq.2.2.1) ((hjoinR 3 (by omega)).trans hq.2.2.2)
  have hMW : M = W := by simpa only [nextWidth,if_pos hngR] using hnextR
  subst M
  have hr := hpreR
  simp only [List.cons.injEq,and_true] at hr
  have hbound := actual196_one_five_ten_fourth_le_sixteen
    (((k-1)-1)-1) W r hcanR hW hr.1 hr.2.1 hr.2.2.1
  have hr3 := hr.2.2.2
  omega

/-- The fourth-zero eighteen branch retains its actual history before the local contradiction. -/
theorem actual196_ten_four_eighteen_zero_impossible
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 4)
    (h2 : columnSum d W 2 = 18) (h3 : columnSum d W 3 = 0) :
    False := by
  have hk := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hcanP,haP,hL,hnextP,hjoinP⟩ :=
    actual_predecessor k W d hk hcanon hW
  obtain ⟨hngP,hpreP,hlowP,hhighP⟩ :=
    incoming_ten_four_eighteen_zero_profile (columnSum p L) L haP hL
      ((hjoinP 0 (by omega)).trans h0) ((hjoinP 1 (by omega)).trans h1)
      ((hjoinP 2 (by omega)).trans h2) ((hjoinP 3 (by omega)).trans h3)
  have hLW : L = W := by simpa only [nextWidth,if_pos hngP] using hnextP
  subst L
  have hp := hpreP
  simp only [List.cons.injEq,and_true] at hp
  have hkP := actual_positive_clock (k-1) W p hcanP hW
  obtain ⟨q,J,hcanQ,haQ,hJ,hnextQ,hjoinQ⟩ :=
    actual_predecessor (k-1) W p hkP hcanP hW
  obtain ⟨hngQ,hpreQ,hlowQ,hhighQ⟩ :=
    incoming_five_two_nine_zero_profile (columnSum q J) J haQ hJ
      ((hjoinQ 0 (by omega)).trans hp.1) ((hjoinQ 1 (by omega)).trans hp.2.1)
      ((hjoinQ 2 (by omega)).trans hp.2.2.1) ((hjoinQ 3 (by omega)).trans hp.2.2.2)
  have hJW : J = W := by simpa only [nextWidth,if_pos hngQ] using hnextQ
  subst J
  have hq := hpreQ
  simp only [List.cons.injEq,and_true] at hq
  have hkQ := actual_positive_clock ((k-1)-1) W q hcanQ hW
  obtain ⟨r,M,hcanR,haR,hM,hnextR,hjoinR⟩ :=
    actual_predecessor ((k-1)-1) W q hkQ hcanQ hW
  exact no_admissible_into_two_eleven_four_zero (columnSum r M) M haR hM
    ((hjoinR 0 (by omega)).trans hq.1) ((hjoinR 1 (by omega)).trans hq.2.1)
    ((hjoinR 2 (by omega)).trans hq.2.2.1) ((hjoinR 3 (by omega)).trans hq.2.2.2)

private theorem one_five_thirteen_nine_width_eight
    (p : Nat → Nat) (W : Nat) (ha : Admissible W p)
    (hW : 5 ≤ W) (h1 : p 1 = 5) (h2 : p 2 = 13)
    (h3 : p 3 = 9) : 8 ≤ W := by
  by_cases hsmall : 8 ≤ W
  · exact hsmall
  · apply False.elim
    have hcases : W = 5 ∨ W = 6 ∨ W = 7 := by omega
    rcases hcases with h5 | h6 | h7
    · have hsym := ha.2.2.2.1 1 (by omega)
      have hind : W-1-1 = 3 := by omega
      rw [hind,h1,h3] at hsym
      omega
    · have hsym := ha.2.2.2.1 2 (by omega)
      have hind : W-1-2 = 3 := by omega
      rw [hind,h2,h3] at hsym
      omega
    · have hcentral := ha.2.2.2.2 3 (by omega) (by omega)
      rw [h3] at hcentral
      omega

private theorem one_five_thirteen_nine_fourth_scalar
    (x b c t : Nat) (_hx : x ≤ 18)
    (hb : b ≤ 1) (hc : c ≤ 1) (_ht : t ≤ 1) (_hcb : c ≤ b)
    (_hback : c = (x+t)/10)
    (_hemit : 9 = (x+b)%10+(9+9*b+c)%10) :
    x = 9*c ∧ c ≤ t := by
  have hb01 : b = 0 ∨ b = 1 := by omega
  have hc01 : c = 0 ∨ c = 1 := by omega
  rcases hb01 with rfl | rfl <;> rcases hc01 with rfl | rfl <;>
    constructor <;> omega

/-- The actual cuts select the SAME growing predecessor and every retained bit. -/
theorem actual196_one_five_thirteen_nine_incoming
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 1) (h1 : columnSum d W 1 = 5)
    (h2 : columnSum d W 2 = 13) (h3 : columnSum d W 3 = 9) :
    9 ≤ W ∧ 0 < k ∧ (k-1) < k ∧ ∃ p : Nat → Nat,
      Canonical (orbit 196 (k-1)) p (W-1) ∧
      Admissible (W-1) (columnSum p (W-1)) ∧
      carry (columnSum p (W-1)) (W-1) = 1 ∧
      nextWidth (columnSum p (W-1)) (W-1) = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum p (W-1)) (W-1) i = columnSum d W i) ∧
      [columnSum p (W-1) 0,columnSum p (W-1) 1,
       columnSum p (W-1) 2,columnSum p (W-1) 3] = [10,4,18,9] ∧
      [carry (columnSum p (W-1)) 0,carry (columnSum p (W-1)) 1,
       carry (columnSum p (W-1)) 2,carry (columnSum p (W-1)) 3,
       carry (columnSum p (W-1)) 4] = [0,1,0,1,1] ∧
      [carry (columnSum p (W-1)) (W-1),carry (columnSum p (W-1)) ((W-1)-1),
       carry (columnSum p (W-1)) ((W-1)-2),carry (columnSum p (W-1)) ((W-1)-3),
       carry (columnSum p (W-1)) ((W-1)-4)] = [1,0,1,1,1] := by
  have haD : Admissible W (columnSum d W) :=
    NormalizationBridge.canonical_admissible (orbit 196 k) d W hcanon
  have hW8 := one_five_thirteen_nine_width_eight (columnSum d W) W haD hW h1 h2 h3
  have hk := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hcanP,ha,hL,hnext,hjoin⟩ :=
    actual_predecessor k W d hk hcanon hW
  have ho0 : nextColumns (columnSum p L) L 0 = 1 := (hjoin 0 (by omega)).trans h0
  have ho1 : nextColumns (columnSum p L) L 1 = 5 := (hjoin 1 (by omega)).trans h1
  have ho2 : nextColumns (columnSum p L) L 2 = 13 := (hjoin 2 (by omega)).trans h2
  have ho3 : nextColumns (columnSum p L) L 3 = 9 := (hjoin 3 (by omega)).trans h3
  have hbnd := carry_bounded (columnSum p L) L ha.2.2.1 L (Nat.le_refl L)
  have hg : carry (columnSum p L) L = 1 := by
    by_cases hng : carry (columnSum p L) L = 0
    · have hmin := DecimalPrefixObstruction.no_overflow_outer_ge_two
        (columnSum p L) L ha hng
      omega
    · omega
  have hng : carry (columnSum p L) L ≠ 0 := by omega
  have hplus : L+1 = W := by simpa only [nextWidth,if_neg hng] using hnext
  have hLW : L = W-1 := by omega
  subst L
  let q := columnSum p (W-1)
  obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 1 (by decide) (by decide)
    (growing_head q (W-1) 1 ha hg ho0)
  let a := carry q ((W-1)-1)
  let b := carry q ((W-1)-2)
  let c := carry q ((W-1)-3)
  let t := carry q ((W-1)-4)
  have hab : a ≤ 1 := carry_bounded q (W-1) ha.2.2.1 ((W-1)-1) (Nat.sub_le (W-1) 1)
  have hbb : b ≤ 1 := carry_bounded q (W-1) ha.2.2.1 ((W-1)-2) (Nat.sub_le (W-1) 2)
  have hcb : c ≤ 1 := carry_bounded q (W-1) ha.2.2.1 ((W-1)-3) (Nat.sub_le (W-1) 3)
  have htb : t ≤ 1 := carry_bounded q (W-1) ha.2.2.1 ((W-1)-4) (Nat.sub_le (W-1) 4)
  have hx1 := ha.2.2.1 1 (by omega)
  have hx2 := ha.2.2.1 2 (by omega)
  have hx3 := ha.2.2.1 3 (by omega)
  have hback1 := high_transition q (W-1) 1 ha (by omega)
  change a = (q 1+b)/10 at hback1
  have he1 := growing_emission q (W-1) 1 ha (by decide) (by omega) hg
  change nextColumns q (W-1) 1 = (q 1+carry q 1)%10+(q 0+a)%10 at he1
  rw [ho1,hp0,hl1] at he1
  have hp1 := one_five_second_scalar (q 1) a b hx1 hab hbb hback1 he1
  have hl2 : carry q 2 = a := by
    change (q 1+carry q 1)/10 = a
    rw [hp1,hl1]
    omega
  have hback2 := high_transition q (W-1) 2 ha (by omega)
  change b = (q 2+c)/10 at hback2
  have he2 := growing_emission q (W-1) 2 ha (by decide) (by omega) hg
  change nextColumns q (W-1) 2 = (q 2+carry q 2)%10+(q 1+b)%10 at he2
  rw [ho2,hp1,hl2] at he2
  obtain ⟨hp2,hab',hcb'⟩ :=
    one_five_thirteen_third_scalar (q 2) a b c hx2 hab hbb hcb hback2 he2
  have hl3 : carry q 3 = b := by
    change (q 2+carry q 2)/10 = b
    rw [hp2,hl2]
    have hb01 : b = 0 ∨ b = 1 := by omega
    rcases hb01 with hb0 | hb1 <;> omega
  have hback3 := high_transition q (W-1) 3 ha (by omega)
  change c = (q 3+t)/10 at hback3
  have he3 := growing_emission q (W-1) 3 ha (by decide) (by omega) hg
  change nextColumns q (W-1) 3 = (q 3+carry q 3)%10+(q 2+c)%10 at he3
  rw [ho3,hp2,hl3] at he3
  obtain ⟨hp3,hct⟩ :=
    one_five_thirteen_nine_fourth_scalar (q 3) b c t hx3 hbb hcb htb hcb' hback3 he3
  have ha0 : a = 0 := by
    by_cases hn : a = 0
    · exact hn
    · apply False.elim
      have ha1 : a = 1 := by omega
      have hb1 : b = 1 := by omega
      exact actual196_ten_thirteen_eighteen_impossible (k-1) (W-1) p hcanP (by omega)
        (by simpa only [Nat.reduceAdd] using hp0)
        (by simpa only [ha1,Nat.mul_one,Nat.reduceAdd] using hp1)
        (by simpa only [hb1,Nat.mul_one,Nat.reduceAdd] using hp2)
  have hb1 : b = 1 := by
    by_cases hn : b = 1
    · exact hn
    · apply False.elim
      have hb0 : b = 0 := by omega
      have hc0 : c = 0 := by omega
      exact actual196_ten_four_nine_zero_impossible (k-1) (W-1) p hcanP (by omega)
        (by simpa only [Nat.reduceAdd] using hp0)
        (by simpa only [ha0,Nat.mul_zero,Nat.add_zero] using hp1)
        (by simpa only [hb0,Nat.mul_zero,Nat.add_zero] using hp2)
        (by simpa only [hc0,Nat.mul_zero] using hp3)
  have hc1 : c = 1 := by
    by_cases hn : c = 1
    · exact hn
    · apply False.elim
      have hc0 : c = 0 := by omega
      exact actual196_ten_four_eighteen_zero_impossible (k-1) (W-1) p hcanP (by omega)
        (by simpa only [Nat.reduceAdd] using hp0)
        (by simpa only [ha0,Nat.mul_zero,Nat.add_zero] using hp1)
        (by simpa only [hb1,Nat.mul_one,Nat.reduceAdd] using hp2)
        (by simpa only [hc0,Nat.mul_zero] using hp3)
  have ht1 : t = 1 := by omega
  have hp39 : q 3 = 9 := by simpa only [hc1,Nat.mul_one] using hp3
  have hl4 : carry q 4 = 1 := by
    change (q 3+carry q 3)/10 = 1
    rw [hp39,hl3,hb1]
  have hW9 : 9 ≤ W := by
    by_cases hn : 9 ≤ W
    · exact hn
    · apply False.elim
      have hWeq : W = 8 := by omega
      have hcentral := ha.2.2.2.2 3 (by omega) (by omega)
      change q 3 % 2 = 0 at hcentral
      rw [hp39] at hcentral
      omega
  refine ⟨hW9,hk,by omega,p,hcanP,ha,hg,hnext,hjoin,?_,?_,?_⟩
  · change [q 0,q 1,q 2,q 3] = [10,4,18,9]
    simp only [hp0,hp1,hp2,hp39,ha0,hb1,Nat.mul_zero,Nat.mul_one,
      Nat.add_zero,Nat.reduceAdd]
  · change [carry q 0,carry q 1,carry q 2,carry q 3,carry q 4] = [0,1,0,1,1]
    simp only [show carry q 0 = 0 from rfl,hl1,hl2,hl3,hl4,ha0,hb1]
  · have hgq : carry q (W-1) = 1 := hg
    change [carry q (W-1),a,b,c,t] = [1,0,1,1,1]
    simp only [hgq,ha0,hb1,hc1,ht1]

/-- The complete SAME G/NG/NG history returns to the existing [2,11,9,1] port. -/
theorem actual196_one_five_thirteen_nine_return_frontier
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 1) (h1 : columnSum d W 1 = 5)
    (h2 : columnSum d W 2 = 13) (h3 : columnSum d W 3 = 9) :
    9 ≤ W ∧ 0 < k ∧ (k-1) < k ∧ ∃ p : Nat → Nat,
      Canonical (orbit 196 (k-1)) p (W-1) ∧
      Admissible (W-1) (columnSum p (W-1)) ∧
      carry (columnSum p (W-1)) (W-1) = 1 ∧
      nextWidth (columnSum p (W-1)) (W-1) = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum p (W-1)) (W-1) i = columnSum d W i) ∧
      [columnSum p (W-1) 0,columnSum p (W-1) 1,
       columnSum p (W-1) 2,columnSum p (W-1) 3] = [10,4,18,9] ∧
      [carry (columnSum p (W-1)) 0,carry (columnSum p (W-1)) 1,
       carry (columnSum p (W-1)) 2,carry (columnSum p (W-1)) 3,
       carry (columnSum p (W-1)) 4] = [0,1,0,1,1] ∧
      [carry (columnSum p (W-1)) (W-1),carry (columnSum p (W-1)) ((W-1)-1),
       carry (columnSum p (W-1)) ((W-1)-2),carry (columnSum p (W-1)) ((W-1)-3),
       carry (columnSum p (W-1)) ((W-1)-4)] = [1,0,1,1,1] ∧
      ((k-1)-1) < (k-1) ∧ ∃ q : Nat → Nat,
        Canonical (orbit 196 ((k-1)-1)) q (W-1) ∧
        Admissible (W-1) (columnSum q (W-1)) ∧
        carry (columnSum q (W-1)) (W-1) = 0 ∧
        nextWidth (columnSum q (W-1)) (W-1) = (W-1) ∧
        (∀ i : Nat, i < (W-1) →
          nextColumns (columnSum q (W-1)) (W-1) i = columnSum p (W-1) i) ∧
        [columnSum q (W-1) 0,columnSum q (W-1) 1,
         columnSum q (W-1) 2,columnSum q (W-1) 3] = [5,2,9,4] ∧
        [carry (columnSum q (W-1)) 0,carry (columnSum q (W-1)) 1,
         carry (columnSum q (W-1)) 2,carry (columnSum q (W-1)) 3,
         carry (columnSum q (W-1)) 4] = [0,0,0,0,0] ∧
        [carry (columnSum q (W-1)) (W-1),carry (columnSum q (W-1)) ((W-1)-1),
         carry (columnSum q (W-1)) ((W-1)-2),carry (columnSum q (W-1)) ((W-1)-3),
         carry (columnSum q (W-1)) ((W-1)-4)] = [0,0,0,0,1] ∧
        (0 < ((k-1)-1) ∧ (((k-1)-1)-1) < ((k-1)-1) ∧ ∃ r : Nat → Nat, ∃ s : Nat,
      s ≤ 1 ∧ Canonical (orbit 196 (((k-1)-1)-1)) r (W-1) ∧
      Admissible (W-1) (columnSum r (W-1)) ∧
      carry (columnSum r (W-1)) (W-1) = 0 ∧
      nextWidth (columnSum r (W-1)) (W-1) = (W-1) ∧
      (∀ i : Nat, i < (W-1) →
        nextColumns (columnSum r (W-1)) (W-1) i = columnSum q (W-1) i) ∧
      [columnSum r (W-1) 0,columnSum r (W-1) 1,columnSum r (W-1) 2,columnSum r (W-1) 3] =
        [2,11,4+5*s,2+7*0-s] ∧
      [carry (columnSum r (W-1)) 0,carry (columnSum r (W-1)) 1,carry (columnSum r (W-1)) 2,
       carry (columnSum r (W-1)) 3,carry (columnSum r (W-1)) 4] = [0,0,1,s,0] ∧
      [carry (columnSum r (W-1)) (W-1),carry (columnSum r (W-1)) ((W-1)-1),
       carry (columnSum r (W-1)) ((W-1)-2),carry (columnSum r (W-1)) ((W-1)-3),
       carry (columnSum r (W-1)) ((W-1)-4)] = [0,1,0,0,s] ∧
      ((s = 1 ∧
        [columnSum r (W-1) 0,columnSum r (W-1) 1,columnSum r (W-1) 2,columnSum r (W-1) 3] =
          [2,11,9,1+7*0]) ∨
       (s = 0 ∧ 0 = 1 ∧ ((((k-1)-1)-1)-1) < (((k-1)-1)-1) ∧ ∃ z : Nat → Nat,
        Canonical (orbit 196 ((((k-1)-1)-1)-1)) z (W-1) ∧
        Admissible (W-1) (columnSum z (W-1)) ∧
        carry (columnSum z (W-1)) (W-1) = 0 ∧
        nextWidth (columnSum z (W-1)) (W-1) = (W-1) ∧
        (∀ i : Nat, i < (W-1) →
          nextColumns (columnSum z (W-1)) (W-1) i = columnSum r (W-1) i) ∧
        [columnSum z (W-1) 0,columnSum z (W-1) 1,columnSum z (W-1) 2,columnSum z (W-1) 3] =
          [1,5,12,9] ∧
        [carry (columnSum z (W-1)) 0,carry (columnSum z (W-1)) 1,carry (columnSum z (W-1)) 2,
         carry (columnSum z (W-1)) 3,carry (columnSum z (W-1)) 4] = [0,0,0,1,1] ∧
        [carry (columnSum z (W-1)) (W-1),carry (columnSum z (W-1)) ((W-1)-1),
         carry (columnSum z (W-1)) ((W-1)-2),carry (columnSum z (W-1)) ((W-1)-3),
         carry (columnSum z (W-1)) ((W-1)-4)] = [0,0,1,0,0])) ∧ s = 1) := by
  obtain ⟨hW9,hk,hstep,p,hcanP,haP,hgP,hnextP,hjoinP,hpreP,hlowP,hhighP⟩ :=
    actual196_one_five_thirteen_nine_incoming k W d hcanon hW h0 h1 h2 h3
  have hp := hpreP
  simp only [List.cons.injEq,and_true] at hp
  have hkP := actual_positive_clock (k-1) (W-1) p hcanP (by omega)
  obtain ⟨q,J,hcanQ,haQ,hJ,hnextQ,hjoinQ⟩ :=
    actual_predecessor (k-1) (W-1) p hkP hcanP (by omega)
  obtain ⟨ha0,hngQ,hpreQ,hlowQ,hhighQ⟩ :=
    incoming_ten_four_eighteen_nine_profile (columnSum q J) J 0 haQ hJ (by decide)
      ((hjoinQ 0 (by omega)).trans hp.1)
      (by simpa only [Nat.mul_zero,Nat.add_zero] using
        ((hjoinQ 1 (by omega)).trans hp.2.1))
      ((hjoinQ 2 (by omega)).trans hp.2.2.1)
      ((hjoinQ 3 (by omega)).trans hp.2.2.2)
  have hJW : J = W-1 := by simpa only [nextWidth,if_pos hngQ] using hnextQ
  subst J
  have hq := hpreQ
  simp only [List.cons.injEq,and_true] at hq
  obtain ⟨hkQ,hstepR,r,s,hs,hcanR,haR,hngR,hnextR,hjoinR,hpreR,hlowR,hhighR,hcases⟩ :=
    FiveTwoNineReturnFrontier.actual196_five_two_nine_return_frontier
      ((k-1)-1) (W-1) 0 q hcanQ (by omega) (by decide)
      hq.1 hq.2.1 hq.2.2.1
      (by simpa only [Nat.mul_zero,Nat.add_zero] using hq.2.2.2)
  have hs1 : s = 1 := by
    rcases hcases with hregular | hwrapped
    · exact hregular.1
    · have hzero_one := hwrapped.2.1
      omega
  exact ⟨hW9,hk,hstep,p,hcanP,haP,hgP,hnextP,hjoinP,hpreP,hlowP,hhighP,
    by omega,q,hcanQ,haQ,hngQ,hnextQ,hjoinQ,hpreQ,hlowQ,hhighQ,
    hkQ,hstepR,r,s,hs,hcanR,haR,hngR,hnextR,hjoinR,hpreR,hlowR,hhighR,hcases,hs1⟩

end P196.Actual196NongrowthAdjacency.OneFiveThirteenNineReturnFrontier

#print axioms P196.Actual196NongrowthAdjacency.OneFiveThirteenNineReturnFrontier.admissible_one_five_ten_fourth_le_sixteen
#print axioms P196.Actual196NongrowthAdjacency.OneFiveThirteenNineReturnFrontier.actual196_one_five_ten_fourth_le_sixteen
#print axioms P196.Actual196NongrowthAdjacency.OneFiveThirteenNineReturnFrontier.no_admissible_into_ten_thirteen_eighteen
#print axioms P196.Actual196NongrowthAdjacency.OneFiveThirteenNineReturnFrontier.actual196_ten_thirteen_eighteen_impossible
#print axioms P196.Actual196NongrowthAdjacency.OneFiveThirteenNineReturnFrontier.actual196_ten_four_nine_zero_impossible
#print axioms P196.Actual196NongrowthAdjacency.OneFiveThirteenNineReturnFrontier.actual196_ten_four_eighteen_zero_impossible
#print axioms P196.Actual196NongrowthAdjacency.OneFiveThirteenNineReturnFrontier.actual196_one_five_thirteen_nine_incoming
#print axioms P196.Actual196NongrowthAdjacency.OneFiveThirteenNineReturnFrontier.actual196_one_five_thirteen_nine_return_frontier
