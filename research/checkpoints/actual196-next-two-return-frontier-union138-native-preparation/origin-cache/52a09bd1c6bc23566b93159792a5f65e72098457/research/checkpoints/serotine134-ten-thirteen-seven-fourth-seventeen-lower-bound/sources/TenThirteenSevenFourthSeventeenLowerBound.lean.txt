import P196.Foundations.LychrelDigitSums
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction
import P196.Actual196NongrowthAdjacency.TenThirteenEightReturnObstruction

/-!
SOURCE_ONLY_UNCOMPILED. A separate stronger local bound for actual [10,13,7].
The previously sealed fourth>=12 module is unchanged.
Assuming fourth<=16 retains SAME actual nongrowing predecessors
[5,6,13,X<=17], [2,13,6,Y<=8], [1,6,13,Z<=3].
The existing current Task30 API gives Z>=7 on that exact canonical row.
The final x=9 wrap emits9 and is excluded only by Y<=8.
This supplier is the separate four-wrapper compatibility successor;
distinct review and actual Lean verification remain pending.
No new scalar census, numerical orbit suffix or global closure is claimed.
-/

namespace P196.Actual196NongrowthAdjacency.TenThirteenSevenFourthSeventeenLowerBound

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
  exact ⟨by omega,by omega,by omega⟩

private theorem growing_ten_thirteen_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 10) (h1 : nextColumns p L 1 = 13) :
    False := by
  have hh := growing_head p L 10 ha hg h0
  rcases hh with ⟨hx0,hl1b,hh1b,he0,ht0⟩
  have hp0 : p 0 = 9 := by omega
  have hl1 : carry p 1 = 0 := by omega
  have hh1 : carry p (L-1) = 1 := by omega
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  simp only [Nat.reduceSub,hp0,hl1,hh1,Nat.add_zero,
    Nat.reduceAdd,Nat.reduceMod,h1] at he1
  have hmod := Nat.mod_lt (p 1) (by decide : 0 < 10)
  omega

private theorem five_six_second_scalar
    (x a b : Nat) (_hx : x ≤ 18) (_ha : a ≤ 1) (_hb : b ≤ 1)
    (_ht : a = (x+b)/10)
    (_he : 6 = (x+1)%10+(14+a)%10) :
    x = 1+9*a := by omega

private theorem growing_five_six_high_third_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 5) (h1 : nextColumns p L 1 = 6)
    (h2 : 12 ≤ nextColumns p L 2) :
    False := by
  obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 5 (by decide) (by decide)
    (growing_head p L 5 ha hg h0)
  let a := carry p (L-1)
  let b := carry p (L-2)
  have hab : a ≤ 1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hbb : b ≤ 1 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hx1 := ha.2.2.1 1 (by omega)
  have hback := high_transition p L 1 ha (by omega)
  change a = (p 1+b)/10 at hback
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 = (p 1+carry p 1)%10+(p 0+a)%10 at he1
  rw [h1,hp0,hl1] at he1
  have hp1 := five_six_second_scalar (p 1) a b hx1 hab hbb hback he1
  have hl2 : carry p 2 = a := by
    change (p 1+carry p 1)/10 = a
    rw [hp1,hl1]
    omega
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 = (p 2+carry p 2)%10+(p 1+b)%10 at he2
  rw [hp1,hl2] at he2
  have hmod := Nat.mod_lt (p 2+a) (by decide : 0 < 10)
  have hright : (1+9*a+b)%10 ≤ 2 := by omega
  omega

private theorem growing_two_thirteen_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 2) (h1 : nextColumns p L 1 = 13) :
    False := by
  obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 2 (by decide) (by decide)
    (growing_head p L 2 ha hg h0)
  have hh1b := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  simp only [Nat.reduceSub,hp0,hl1,Nat.reduceAdd,h1] at he1
  have hmod := Nat.mod_lt (p 1+1) (by decide : 0 < 10)
  have hright : (11+carry p (L-1))%10 ≤ 2 := by omega
  omega

private theorem ng_zero_one_seven
    (x a b : Nat) (h : NgCell x 0 1 7 a b) :
    x = 13 ∧ a = 1 ∧ b = 1 := by
  rcases h with ⟨hx,ha,hb,hl,hh,he⟩
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl <;>
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_one_zero_thirteen
    (x a b : Nat) (h : NgCell x 1 0 13 a b) :
    x = 6 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨hx,ha,hb,hl,hh,he⟩
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl <;>
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem first_small_fourth
    (x y a b : Nat) (hy : y ≤ 16) (h : NgCell x 1 1 y a b) :
    x ≤ 17 := by
  rcases h with ⟨hx,ha,hb,hl,hh,he⟩
  omega

private theorem second_small_fourth
    (x y a b : Nat) (hy : y ≤ 17) (h : NgCell x 0 0 y a b) :
    x ≤ 8 := by
  rcases h with ⟨hx,ha,hb,hl,hh,he⟩
  omega

private theorem third_small_fourth
    (x y a b : Nat) (hy : y ≤ 8) (h : NgCell x 1 0 y a b) :
    x ≤ 3 := by
  rcases h with ⟨hx,ha,hb,hl,hh,he⟩
  have ha01 : a = 0 ∨ a = 1 := by omega
  rcases ha01 with ha0 | ha1
  · rw [ha0] at hl he
    omega
  · rw [ha1] at hl he
    omega

private theorem incoming_ten_thirteen_seven_small_profile
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 10) (h1 : nextColumns p L 1 = 13)
    (h2 : nextColumns p L 2 = 7) (h3 : nextColumns p L 3 ≤ 16) :
    carry p L = 0 ∧ p 0 = 5 ∧ p 1 = 6 ∧ p 2 = 13 ∧ p 3 ≤ 17 ∧
      [carry p 0,carry p 1,carry p 2,carry p 3] = [0,0,0,1] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] = [0,0,1,1] := by
  have hng : carry p L = 0 := by
    by_cases hn : carry p L = 0
    · exact hn
    · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
      have hg : carry p L = 1 := by omega
      exact False.elim (growing_ten_thirteen_impossible p L ha _hL hg h0 h1)
  have hh0 : carry p (L-0) = 0 := by
    simpa only [Nat.sub_zero] using hng
  have hcell0 := ng_cell p L 0 0 0 10
    ha (by omega) hng rfl hh0 h0
  change NgCell (p 0) 0 0 10 (carry p 1) (carry p (L-1)) at hcell0
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 10 _ _ hcell0
  have hh1' : carry p (L-1) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1
  have hcell1 := ng_cell p L 1 0 0 13
    ha (by omega) hng hl1 hh1' h1
  change NgCell (p 1) 0 0 13 (carry p 2) (carry p (L-2)) at hcell1
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_zero _ 13 _ _ hcell1
  have hh2' : carry p (L-2) = 1 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh2
  have hcell2 := ng_cell p L 2 0 1 7
    ha (by omega) hng hl2 hh2' h2
  change NgCell (p 2) 0 1 7 (carry p 3) (carry p (L-3)) at hcell2
  obtain ⟨hp2,hl3,hh3⟩ := ng_zero_one_seven _ _ _ hcell2
  have hh3' : carry p (L-3) = 1 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh3
  have hcell3 := ng_cell p L 3 1 1 (nextColumns p L 3)
    ha (by omega) hng hl3 hh3' rfl
  change NgCell (p 3) 1 1 (nextColumns p L 3) (carry p 4) (carry p (L-4)) at hcell3
  have hp3 : p 3 ≤ 17 := first_small_fourth _ _ _ _ h3 hcell3
  refine ⟨hng,?_,?_,?_,hp3,?_,?_⟩
  · simpa only [Nat.reduceDiv] using hp0
  · simpa only [Nat.reduceDiv] using hp1
  · exact hp2
  · simp only [show carry p 0 = 0 from rfl,hl1,hl2,hl3,Nat.reduceAdd]
  · simp only [hng,hh1',hh2',hh3']

private theorem incoming_five_six_thirteen_small_profile
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 5) (h1 : nextColumns p L 1 = 6)
    (h2 : nextColumns p L 2 = 13) (h3 : nextColumns p L 3 ≤ 17) :
    carry p L = 0 ∧ p 0 = 2 ∧ p 1 = 13 ∧ p 2 = 6 ∧ p 3 ≤ 8 ∧
      [carry p 0,carry p 1,carry p 2,carry p 3] = [0,0,1,0] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] = [0,1,0,0] := by
  have hng : carry p L = 0 := by
    by_cases hn : carry p L = 0
    · exact hn
    · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
      have hg : carry p L = 1 := by omega
      exact False.elim (growing_five_six_high_third_impossible p L ha _hL hg h0 h1 (by omega))
  have hh0 : carry p (L-0) = 0 := by
    simpa only [Nat.sub_zero] using hng
  have hcell0 := ng_cell p L 0 0 0 5
    ha (by omega) hng rfl hh0 h0
  change NgCell (p 0) 0 0 5 (carry p 1) (carry p (L-1)) at hcell0
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 5 _ _ hcell0
  have hh1' : carry p (L-1) = 1 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1
  have hcell1 := ng_cell p L 1 0 1 6
    ha (by omega) hng hl1 hh1' h1
  change NgCell (p 1) 0 1 6 (carry p 2) (carry p (L-2)) at hcell1
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_one_six _ _ _ hcell1
  have hh2' : carry p (L-2) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh2
  have hcell2 := ng_cell p L 2 1 0 13
    ha (by omega) hng hl2 hh2' h2
  change NgCell (p 2) 1 0 13 (carry p 3) (carry p (L-3)) at hcell2
  obtain ⟨hp2,hl3,hh3⟩ := ng_one_zero_thirteen _ _ _ hcell2
  have hh3' : carry p (L-3) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh3
  have hcell3 := ng_cell p L 3 0 0 (nextColumns p L 3)
    ha (by omega) hng hl3 hh3' rfl
  change NgCell (p 3) 0 0 (nextColumns p L 3) (carry p 4) (carry p (L-4)) at hcell3
  have hp3 : p 3 ≤ 8 := second_small_fourth _ _ _ _ h3 hcell3
  refine ⟨hng,?_,?_,?_,hp3,?_,?_⟩
  · simpa only [Nat.reduceDiv] using hp0
  · simpa only [Nat.reduceDiv] using hp1
  · exact hp2
  · simp only [show carry p 0 = 0 from rfl,hl1,hl2,hl3,Nat.reduceAdd]
  · simp only [hng,hh1',hh2',hh3']

private theorem incoming_two_thirteen_six_small_profile
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 2) (h1 : nextColumns p L 1 = 13)
    (h2 : nextColumns p L 2 = 6) (h3 : nextColumns p L 3 ≤ 8) :
    carry p L = 0 ∧ p 0 = 1 ∧ p 1 = 6 ∧ p 2 = 13 ∧ p 3 ≤ 3 ∧
      [carry p 0,carry p 1,carry p 2,carry p 3] = [0,0,0,1] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] = [0,0,1,0] := by
  have hng : carry p L = 0 := by
    by_cases hn : carry p L = 0
    · exact hn
    · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
      have hg : carry p L = 1 := by omega
      exact False.elim (growing_two_thirteen_impossible p L ha _hL hg h0 h1)
  have hh0 : carry p (L-0) = 0 := by
    simpa only [Nat.sub_zero] using hng
  have hcell0 := ng_cell p L 0 0 0 2
    ha (by omega) hng rfl hh0 h0
  change NgCell (p 0) 0 0 2 (carry p 1) (carry p (L-1)) at hcell0
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 2 _ _ hcell0
  have hh1' : carry p (L-1) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1
  have hcell1 := ng_cell p L 1 0 0 13
    ha (by omega) hng hl1 hh1' h1
  change NgCell (p 1) 0 0 13 (carry p 2) (carry p (L-2)) at hcell1
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_zero _ 13 _ _ hcell1
  have hh2' : carry p (L-2) = 1 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh2
  have hcell2 := ng_cell p L 2 0 1 6
    ha (by omega) hng hl2 hh2' h2
  change NgCell (p 2) 0 1 6 (carry p 3) (carry p (L-3)) at hcell2
  obtain ⟨hp2,hl3,hh3⟩ := ng_zero_one_six _ _ _ hcell2
  have hh3' : carry p (L-3) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh3
  have hcell3 := ng_cell p L 3 1 0 (nextColumns p L 3)
    ha (by omega) hng hl3 hh3' rfl
  change NgCell (p 3) 1 0 (nextColumns p L 3) (carry p 4) (carry p (L-4)) at hcell3
  have hp3 : p 3 ≤ 3 := third_small_fourth _ _ _ _ h3 hcell3
  refine ⟨hng,?_,?_,?_,hp3,?_,?_⟩
  · simpa only [Nat.reduceDiv] using hp0
  · simpa only [Nat.reduceDiv] using hp1
  · exact hp2
  · simp only [show carry p 0 = 0 from rfl,hl1,hl2,hl3,Nat.reduceAdd]
  · simp only [hng,hh1',hh2',hh3']

theorem actual196_ten_thirteen_seven_fourth_ge_seventeen
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 13)
    (h2 : columnSum d W 2 = 7) :
    17 ≤ columnSum d W 3 := by
  by_cases hlarge : 17 ≤ columnSum d W 3
  · exact hlarge
  have hsmall : columnSum d W 3 ≤ 16 := by omega
  have hfit0 : 0 < W := by omega
  have hfit1 : 1 < W := by omega
  have hfit2 : 2 < W := by omega
  have hfit3 : 3 < W := by omega
  have hk : 0 < k := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hcanP,haP,hL,hnextP,hjoinP⟩ :=
    actual_predecessor k W d hk hcanon hW
  have hsmallP : nextColumns (columnSum p L) L 3 ≤ 16 := by
    rw [hjoinP 3 hfit3]
    exact hsmall
  obtain ⟨hngP,hp0,hp1,hp2,hp3,_hlowP,_hhighP⟩ :=
    incoming_ten_thirteen_seven_small_profile (columnSum p L) L haP hL
      ((hjoinP 0 hfit0).trans h0) ((hjoinP 1 hfit1).trans h1)
      ((hjoinP 2 hfit2).trans h2) hsmallP
  have hLW : L = W := by
    simpa only [nextWidth,if_pos hngP] using hnextP
  subst L
  have hkP : 0 < k-1 := actual_positive_clock (k-1) W p hcanP hW
  obtain ⟨q,M,hcanQ,haQ,hM,hnextQ,hjoinQ⟩ :=
    actual_predecessor (k-1) W p hkP hcanP hW
  have hsmallQ : nextColumns (columnSum q M) M 3 ≤ 17 := by
    rw [hjoinQ 3 hfit3]
    exact hp3
  obtain ⟨hngQ,hq0,hq1,hq2,hq3,_hlowQ,_hhighQ⟩ :=
    incoming_five_six_thirteen_small_profile (columnSum q M) M haQ hM
      ((hjoinQ 0 hfit0).trans hp0) ((hjoinQ 1 hfit1).trans hp1)
      ((hjoinQ 2 hfit2).trans hp2) hsmallQ
  have hMW : M = W := by
    simpa only [nextWidth,if_pos hngQ] using hnextQ
  subst M
  have hkQ : 0 < (k-1)-1 := actual_positive_clock ((k-1)-1) W q hcanQ hW
  obtain ⟨r,N,hcanR,haR,hN,hnextR,hjoinR⟩ :=
    actual_predecessor ((k-1)-1) W q hkQ hcanQ hW
  have hsmallR : nextColumns (columnSum r N) N 3 ≤ 8 := by
    rw [hjoinR 3 hfit3]
    exact hq3
  obtain ⟨hngR,hr0,hr1,hr2,hr3,_hlowR,_hhighR⟩ :=
    incoming_two_thirteen_six_small_profile (columnSum r N) N haR hN
      ((hjoinR 0 hfit0).trans hq0) ((hjoinR 1 hfit1).trans hq1)
      ((hjoinR 2 hfit2).trans hq2) hsmallR
  have hNW : N = W := by
    simpa only [nextWidth,if_pos hngR] using hnextR
  subst N
  have hbound :=
    TenThirteenEightReturnObstruction.actual196_one_six_thirteen_fourth_ge_seven
      (((k-1)-1)-1) W r hcanR hW hr0 hr1 hr2
  exact False.elim ((by decide : ¬ (7 : Nat) ≤ 3) (Nat.le_trans hbound hr3))

end P196.Actual196NongrowthAdjacency.TenThirteenSevenFourthSeventeenLowerBound

#print axioms P196.Actual196NongrowthAdjacency.TenThirteenSevenFourthSeventeenLowerBound.actual196_ten_thirteen_seven_fourth_ge_seventeen
