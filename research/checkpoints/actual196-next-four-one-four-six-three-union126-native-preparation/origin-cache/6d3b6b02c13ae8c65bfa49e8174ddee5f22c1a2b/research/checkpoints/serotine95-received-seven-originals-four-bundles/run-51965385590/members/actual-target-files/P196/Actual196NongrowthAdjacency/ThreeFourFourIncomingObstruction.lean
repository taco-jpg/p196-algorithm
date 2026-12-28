import P196.Foundations.LychrelDigitSums
import P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal

namespace P196.Actual196NongrowthAdjacency.ThreeFourFourIncomingObstruction
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! Actual-history continuation of the TwelveSeven [6,8,9] nongrowing arm.
The two growth width reductions are guarded by actual folded reflection.
Only the exact [3,4,4] arm is excluded; source verification remains pending. -/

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

private theorem growing_outer_at_most_ten
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p)
    (hg : carry p L = 1) : nextColumns p L 0 ≤ 10 := by
  have he := next_column_overflow_outer p L ha.1 hg
  have ht : carry p 1 = p 0 / 10 := by
    simp only [carry, Nat.add_zero]
  omega

private theorem ng_twelve
    (x a b : Nat) (h : NgCell x 0 0 12 a b) :
    x = 6 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  have hx : x = 6 := by omega
  have ha : a = 0 := by omega
  have hb : b = 0 := by omega
  exact ⟨hx,ha,hb⟩

private theorem ng_0_0_4 (x a b : Nat)
    (h : NgCell x 0 0 4 a b) :
    x = 2 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_six
    (x a h : Nat)
    (hn : NgCell x (0) (0) (6) a h) :
    x = 3 ∧ a = 0 ∧ h = 0 := by
  rcases hn with ⟨_hx,_ha,_hh,_hl,_hu,_he⟩
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_three_even_second
    (x a h j : Nat)
    (_hj : j ≤ 1)
    (hn : NgCell x (0) (1) (2+2*j) a h) :
    x = 11+j ∧ a = 1 ∧ h = 0 := by
  rcases hn with ⟨_hx,_ha,_hh,_hl,_hu,_he⟩
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hj' with rfl | rfl
  all_goals
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_twelve_one_second
    (x a h b : Nat)
    (_hb : b ≤ 1)
    (hn : NgCell x (0) (0) (1+9*b) a h) :
    x = 5*b ∧ a = 0 ∧ h = 1-b := by
  rcases hn with ⟨_hx,_ha,_hh,_hl,_hu,_he⟩
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases hb' with rfl | rfl
  all_goals
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_twelve_one_third
    (x a h b c : Nat)
    (_hb : b ≤ 1)
    (_hc : c ≤ 1)
    (hn : NgCell x (0) (1-b) (3+9*c) a h) :
    x = 11-10*b+5*c ∧ a = 1-b ∧ h = 1-c := by
  rcases hn with ⟨_hx,_ha,_hh,_hl,_hu,_he⟩
  have hb' : b = 0 ∨ b = 1 := by omega
  have hc' : c = 0 ∨ c = 1 := by omega
  rcases hb' with rfl | rfl <;>
    rcases hc' with rfl | rfl
  all_goals
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_zero_second
    (x a h : Nat)
    (hn : NgCell x (0) (0) (0) a h) :
    x = 0 ∧ a = 0 ∧ h = 0 := by
  rcases hn with ⟨_hx,_ha,_hh,_hl,_hu,_he⟩
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_six_zero_third
    (x a h c : Nat)
    (_hc : c ≤ 1)
    (hn : NgCell x (0) (0) (11+5*c) a h) :
    x = 5+3*c ∧ a = 0 ∧ h = 1-c := by
  rcases hn with ⟨_hx,_ha,_hh,_hl,_hu,_he⟩
  have hc' : c = 0 ∨ c = 1 := by omega
  rcases hc' with rfl | rfl
  all_goals
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_three_zero_second
    (x a h : Nat)
    (hn : NgCell x (0) (1) (0) a h) :
    x = 10 ∧ a = 1 ∧ h = 0 := by
  rcases hn with ⟨_hx,_ha,_hh,_hl,_hu,_he⟩
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_three_zero_third
    (x a h c : Nat)
    (_hc : c ≤ 1)
    (hn : NgCell x (1) (0) (5+3*c) a h) :
    x = 2+c ∧ a = 0 ∧ h = c := by
  rcases hn with ⟨_hx,_ha,_hh,_hl,_hu,_he⟩
  have hc' : c = 0 ∨ c = 1 := by omega
  rcases hc' with rfl | rfl
  all_goals
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_six_five_second
    (x a h : Nat)
    (hn : NgCell x (0) (0) (5) a h) :
    x = 2 ∧ a = 0 ∧ h = 1 := by
  rcases hn with ⟨_hx,_ha,_hh,_hl,_hu,_he⟩
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_six_five_third
    (x a h c : Nat)
    (_hc : c ≤ 1)
    (hn : NgCell x (0) (1) (1+5*c) a h) :
    x = 10+3*c ∧ a = 1 ∧ h = 1-c := by
  rcases hn with ⟨_hx,_ha,_hh,_hl,_hu,_he⟩
  have hc' : c = 0 ∨ c = 1 := by omega
  rcases hc' with rfl | rfl
  all_goals
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_twelve_nine_second
    (x a h : Nat)
    (hn : NgCell x (0) (0) (9) a h) :
    x = 4 ∧ a = 0 ∧ h = 1 := by
  rcases hn with ⟨_hx,_ha,_hh,_hl,_hu,_he⟩
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_twelve_nine_third
    (x a h c : Nat)
    (_hc : c ≤ 1)
    (hn : NgCell x (0) (1) (3*c) a h) :
    x = 10+c ∧ a = 1 ∧ h = c := by
  rcases hn with ⟨_hx,_ha,_hh,_hl,_hu,_he⟩
  have hc' : c = 0 ∨ c = 1 := by omega
  rcases hc' with rfl | rfl
  all_goals
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_six_four_third
    (x a h c : Nat)
    (_hc : c ≤ 1)
    (hn : NgCell x (0) (0) (10+c) a h) :
    x = 5 ∧ a = 0 ∧ h = c := by
  rcases hn with ⟨_hx,_ha,_hh,_hl,_hu,_he⟩
  have hc' : c = 0 ∨ c = 1 := by omega
  rcases hc' with rfl | rfl
  all_goals
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_six_eight_second
    (x a h : Nat)
    (hn : NgCell x (0) (0) (8) a h) :
    x = 4 ∧ a = 0 ∧ h = 0 := by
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

private theorem growing_minimum_second
    (x a h j u : Nat)
    (_hx : x ≤ 18) (_ha : a ≤ 1) (_hh : h ≤ 1) (_hj : j ≤ 1)
    (hu : u = 12 ∨ u = 15)
    (_hl : a = (x+1)/10) (_hb : h = (x+j)/10)
    (_he : (x+1)%10 + (u+h)%10 = u-10) :
    x = 9 ∧ a = 1 ∧ h = 0 ∧ j = 0 := by
  have _hbase : 10 ≤ u ∧ u ≤ 18 := by
    rcases hu with rfl | rfl <;> decide
  have hdelay : (u+h)%10 = u-10+h := by omega
  rw [hdelay] at _he
  have hh0 : h = 0 := by omega
  have hx9 : x = 9 := by omega
  refine ⟨hx9,?_,hh0,?_⟩ <;> omega

private theorem growing_three_four_second
    (x a h j : Nat)
    (_hx : x ≤ 18) (_ha : a ≤ 1) (_hh : h ≤ 1) (_hj : j ≤ 1)
    (_hl : a = (x+1)/10) (_hb : h = (x+j)/10)
    (_he : (x+1)%10 + (12+h)%10 = 4) :
    x = 1+9*h ∧ a = h := by
  have hh' : h = 0 ∨ h = 1 := by omega
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hh' with rfl | rfl <;>
    rcases hj' with rfl | rfl
  all_goals
    refine ⟨?_,?_⟩ <;> omega

private theorem growing_three_four_third
    (x a lo j h : Nat)
    (_hx : x ≤ 18) (_ha : a ≤ 1) (_hlo : lo ≤ 1)
    (_hj : j ≤ 1) (_hh : h ≤ 1)
    (_hl : lo = (x+a)/10) (_hb : j = (x+h)/10)
    (_he : (x+a)%10 + (1+9*a+j)%10 = 4) :
    x = 3+9*j ∧ lo = j := by
  have ha' : a = 0 ∨ a = 1 := by omega
  have hj' : j = 0 ∨ j = 1 := by omega
  have hh' : h = 0 ∨ h = 1 := by omega
  rcases ha' with rfl | rfl <;>
    rcases hj' with rfl | rfl <;>
    rcases hh' with rfl | rfl
  all_goals
    refine ⟨?_,?_⟩ <;> omega

private theorem growing_three_two_third
    (x lo h c : Nat)
    (_hx : x ≤ 18) (_hlo : lo ≤ 1) (_hh : h ≤ 1) (_hc : c ≤ 1)
    (_hl : lo = (x+1)/10) (_hb : 0 = (x+h)/10)
    (_he : (x+1)%10 + 9 = 10+3*c) :
    x = 3*c ∧ lo = 0 := by
  have hc' : c = 0 ∨ c = 1 := by omega
  have hh' : h = 0 ∨ h = 1 := by omega
  rcases hc' with rfl | rfl <;>
    rcases hh' with rfl | rfl
  all_goals
    refine ⟨?_,?_⟩ <;> omega

private theorem growing_six_eight_second
    (x a h j : Nat)
    (_hx : x ≤ 18) (_ha : a ≤ 1) (_hh : h ≤ 1) (_hj : j ≤ 1)
    (_hl : a = (x+1)/10) (_hb : h = (x+j)/10)
    (_he : (x+1)%10 + (15+h)%10 = 8) :
    x = 2+9*h ∧ a = h := by
  have hh' : h = 0 ∨ h = 1 := by omega
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hh' with rfl | rfl <;>
    rcases hj' with rfl | rfl
  all_goals
    refine ⟨?_,?_⟩ <;> omega

private theorem growing_six_eight_third
    (x a lo j h : Nat)
    (_hx : x ≤ 18) (_ha : a ≤ 1) (_hlo : lo ≤ 1)
    (_hj : j ≤ 1) (_hh : h ≤ 1)
    (_hl : lo = (x+a)/10) (_hb : j = (x+h)/10)
    (_he : (x+a)%10 + (2+9*a+j)%10 = 9) :
    x = 7+9*j ∧ lo = j := by
  have ha' : a = 0 ∨ a = 1 := by omega
  have hj' : j = 0 ∨ j = 1 := by omega
  have hh' : h = 0 ∨ h = 1 := by omega
  rcases ha' with rfl | rfl <;>
    rcases hj' with rfl | rfl <;>
    rcases hh' with rfl | rfl
  all_goals
    refine ⟨?_,?_⟩ <;> omega

private theorem incoming_twelve_one_three
    (p : Nat → Nat) (L b c : Nat)
    (ha : Admissible L p) (hL : 4 ≤ L)
    (hb : b ≤ 1)
    (hc : c ≤ 1)
    (h0 : nextColumns p L 0 = 12)
    (h1 : nextColumns p L 1 = 1+9*b)
    (h2 : nextColumns p L 2 = 3+9*c) :
    carry p L = 0 ∧
      p 0 = 6 ∧ p 1 = 5*b ∧ p 2 = 11-10*b+5*c ∧
      [carry p 0,carry p 1,carry p 2,carry p 3] = [0,0,0,1-b] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] =
        [0,0,1-b,1-c] := by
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
  obtain ⟨hp0,hl1,hh1⟩ := ng_twelve _ _ _
    (ng_cell p L 0 0 0 (12) ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1,hl2,hh2⟩ := ng_twelve_one_second _ _ _ b hb
    (ng_cell p L 1 (0) (0) (1+9*b)
      ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2,hl3,hh3⟩ := ng_twelve_one_third _ _ _ b c hb hc
    (ng_cell p L 2 (0) (1-b) (3+9*c)
      ha (by omega) hng hl2 hh2 h2)
  exact ⟨hng,hp0,hp1,hp2,by simp only [hl0,hl1,hl2,hl3],
    by simp only [hng,hh1,hh2,hh3]⟩

private theorem incoming_six_zero
    (p : Nat → Nat) (L c : Nat)
    (ha : Admissible L p) (hL : 4 ≤ L)
    (hc : c ≤ 1)
    (h0 : nextColumns p L 0 = 6)
    (h1 : nextColumns p L 1 = 0)
    (h2 : nextColumns p L 2 = 11+5*c) :
    carry p L = 0 ∧
      p 0 = 3 ∧ p 1 = 0 ∧ p 2 = 5+3*c ∧
      [carry p 0,carry p 1,carry p 2,carry p 3] = [0,0,0,0] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] =
        [0,0,0,1-c] := by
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
    have _hfloor := growing_second_floor (p 1) 1
      (carry p (L-1)) 15 hh1 (Or.inr rfl)
    omega
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by
    simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_six _ _ _
    (ng_cell p L 0 0 0 (6) ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_second _ _ _
    (ng_cell p L 1 (0) (0) (0)
      ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2,hl3,hh3⟩ := ng_six_zero_third _ _ _ c hc
    (ng_cell p L 2 (0) (0) (11+5*c)
      ha (by omega) hng hl2 hh2 h2)
  exact ⟨hng,hp0,hp1,hp2,by simp only [hl0,hl1,hl2,hl3],
    by simp only [hng,hh1,hh2,hh3]⟩

private theorem incoming_three_zero
    (p : Nat → Nat) (L c : Nat)
    (ha : Admissible L p) (hL : 4 ≤ L)
    (hc : c ≤ 1)
    (h0 : nextColumns p L 0 = 3)
    (h1 : nextColumns p L 1 = 0)
    (h2 : nextColumns p L 2 = 5+3*c) :
    carry p L = 0 ∧
      p 0 = 1 ∧ p 1 = 10 ∧ p 2 = 2+c ∧
      [carry p 0,carry p 1,carry p 2,carry p 3] = [0,0,1,0] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] =
        [0,1,0,c] := by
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
    have _hfloor := growing_second_floor (p 1) 1
      (carry p (L-1)) 12 hh1 (Or.inl rfl)
    omega
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by
    simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_0_0_three _ _ _
    (ng_cell p L 0 0 0 (3) ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1,hl2,hh2⟩ := ng_three_zero_second _ _ _
    (ng_cell p L 1 (0) (1) (0)
      ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2,hl3,hh3⟩ := ng_three_zero_third _ _ _ c hc
    (ng_cell p L 2 (1) (0) (5+3*c)
      ha (by omega) hng hl2 hh2 h2)
  exact ⟨hng,hp0,hp1,hp2,by simp only [hl0,hl1,hl2,hl3],
    by simp only [hng,hh1,hh2,hh3]⟩

private theorem incoming_six_five
    (p : Nat → Nat) (L c : Nat)
    (ha : Admissible L p) (hL : 4 ≤ L)
    (hc : c ≤ 1)
    (h0 : nextColumns p L 0 = 6)
    (h1 : nextColumns p L 1 = 5)
    (h2 : nextColumns p L 2 = 1+5*c) :
    carry p L = 0 ∧
      p 0 = 3 ∧ p 1 = 2 ∧ p 2 = 10+3*c ∧
      [carry p 0,carry p 1,carry p 2,carry p 3] = [0,0,0,1] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] =
        [0,0,1,1-c] := by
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
    have hh2 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
    have hl2b := carry_bounded p L ha.2.2.1 2 (by omega)
    have htLow := (folded_carry_transition p L 1 (by omega) ha.2.2.2.1).1
    change carry p 2 = (p 1 + carry p 1)/10 at htLow
    rw [hl1] at htLow
    have htHigh := high_transition p L 1 ha (by omega)
    change carry p (L-1) = (p 1 + carry p (L-2))/10 at htHigh
    obtain ⟨hp1,hl2,_hh10,hh20⟩ := growing_minimum_second
      (p 1) (carry p 2) (carry p (L-1)) (carry p (L-2)) 15
      (ha.2.2.1 1 (by omega)) hl2b hh1 hh2 (Or.inr rfl)
      htLow htHigh he1.symm
    have he2 := growing_emission p L 2 ha (by omega) (by omega) hg
    change nextColumns p L 2 = (p 2 + carry p 2)%10 +
      (p 1 + carry p (L-2))%10 at he2
    rw [h2,hp1,hl2,hh20] at he2
    simp only [Nat.add_zero,Nat.reduceMod] at he2
    omega
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by
    simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_six _ _ _
    (ng_cell p L 0 0 0 (6) ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1,hl2,hh2⟩ := ng_six_five_second _ _ _
    (ng_cell p L 1 (0) (0) (5)
      ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2,hl3,hh3⟩ := ng_six_five_third _ _ _ c hc
    (ng_cell p L 2 (0) (1) (1+5*c)
      ha (by omega) hng hl2 hh2 h2)
  exact ⟨hng,hp0,hp1,hp2,by simp only [hl0,hl1,hl2,hl3],
    by simp only [hng,hh1,hh2,hh3]⟩

private theorem incoming_twelve_nine
    (p : Nat → Nat) (L c : Nat)
    (ha : Admissible L p) (hL : 4 ≤ L)
    (hc : c ≤ 1)
    (h0 : nextColumns p L 0 = 12)
    (h1 : nextColumns p L 1 = 9)
    (h2 : nextColumns p L 2 = 3*c) :
    carry p L = 0 ∧
      p 0 = 6 ∧ p 1 = 4 ∧ p 2 = 10+c ∧
      [carry p 0,carry p 1,carry p 2,carry p 3] = [0,0,0,1] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] =
        [0,0,1,c] := by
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
  obtain ⟨hp0,hl1,hh1⟩ := ng_twelve _ _ _
    (ng_cell p L 0 0 0 (12) ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1,hl2,hh2⟩ := ng_twelve_nine_second _ _ _
    (ng_cell p L 1 (0) (0) (9)
      ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2,hl3,hh3⟩ := ng_twelve_nine_third _ _ _ c hc
    (ng_cell p L 2 (0) (1) (3*c)
      ha (by omega) hng hl2 hh2 h2)
  exact ⟨hng,hp0,hp1,hp2,by simp only [hl0,hl1,hl2,hl3],
    by simp only [hng,hh1,hh2,hh3]⟩

private theorem incoming_six_four
    (p : Nat → Nat) (L c : Nat)
    (ha : Admissible L p) (hL : 4 ≤ L)
    (hc : c ≤ 1)
    (h0 : nextColumns p L 0 = 6)
    (h1 : nextColumns p L 1 = 4)
    (h2 : nextColumns p L 2 = 10+c) :
    carry p L = 0 ∧
      p 0 = 3 ∧ p 1 = 2 ∧ p 2 = 5 ∧
      [carry p 0,carry p 1,carry p 2,carry p 3] = [0,0,0,0] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] =
        [0,0,0,c] := by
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
    have _hfloor := growing_second_floor (p 1) 1
      (carry p (L-1)) 15 hh1 (Or.inr rfl)
    omega
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by
    simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_six _ _ _
    (ng_cell p L 0 0 0 (6) ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1,hl2,hh2⟩ := ng_0_0_4 _ _ _
    (ng_cell p L 1 (0) (0) (4)
      ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2,hl3,hh3⟩ := ng_six_four_third _ _ _ c hc
    (ng_cell p L 2 (0) (0) (10+c)
      ha (by omega) hng hl2 hh2 h2)
  exact ⟨hng,hp0,hp1,hp2,by simp only [hl0,hl1,hl2,hl3],
    by simp only [hng,hh1,hh2,hh3]⟩

private theorem growing_three_four_four_profile
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 3)
    (h1 : nextColumns p L 1 = 4)
    (h2 : nextColumns p L 2 = 4) :
    ∃ a c h : Nat, a ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧
      p 0 = 12 ∧ p 1 = 1+9*a ∧ p 2 = 3+9*c ∧
      [carry p 0,carry p 1,carry p 2,carry p 3] = [0,1,a,c] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] = [1,a,c,h] := by
  obtain ⟨hp0,hl1⟩ := growing_head_three _ _ _ (growing_head p L _ ha hg h0)
  have hh1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hh2 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hh3 := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have hl2b := carry_bounded p L ha.2.2.1 2 (by omega)
  have hl3b := carry_bounded p L ha.2.2.1 3 (by omega)
  have htLow2 := (folded_carry_transition p L 1 (by omega) ha.2.2.2.1).1
  change carry p 2 = (p 1 + carry p 1)/10 at htLow2
  rw [hl1] at htLow2
  have htHigh1 := high_transition p L 1 ha (by omega)
  change carry p (L-1) = (p 1 + carry p (L-2))/10 at htHigh1
  have he1 := growing_emission p L 1 ha (by omega) (by omega) hg
  change nextColumns p L 1 = (p 1 + carry p 1)%10 +
    (p 0 + carry p (L-1))%10 at he1
  rw [h1,hp0,hl1] at he1
  obtain ⟨hp1,hl2⟩ := growing_three_four_second
    (p 1) (carry p 2) (carry p (L-1)) (carry p (L-2))
    (ha.2.2.1 1 (by omega)) hl2b hh1 hh2 htLow2 htHigh1 he1.symm
  have htLow3 := (folded_carry_transition p L 2 (by omega) ha.2.2.2.1).1
  change carry p 3 = (p 2 + carry p 2)/10 at htLow3
  rw [hl2] at htLow3
  have htHigh2 := high_transition p L 2 ha (by omega)
  change carry p (L-2) = (p 2 + carry p (L-3))/10 at htHigh2
  have he2 := growing_emission p L 2 ha (by omega) (by omega) hg
  change nextColumns p L 2 = (p 2 + carry p 2)%10 +
    (p 1 + carry p (L-2))%10 at he2
  rw [h2,hp1,hl2] at he2
  obtain ⟨hp2,hl3⟩ := growing_three_four_third
    (p 2) (carry p (L-1)) (carry p 3) (carry p (L-2)) (carry p (L-3))
    (ha.2.2.1 2 (by omega)) hh1 hl3b hh2 hh3 htLow3 htHigh2 he2.symm
  have hl0 : carry p 0 = 0 := rfl
  exact ⟨carry p (L-1),carry p (L-2),carry p (L-3),hh1,hh2,hh3,
    hp0,hp1,hp2,by simp only [hl0,hl1,hl2,hl3],by simp only [hg]⟩

private theorem growing_six_eight_nine_profile
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 6)
    (h1 : nextColumns p L 1 = 8)
    (h2 : nextColumns p L 2 = 9) :
    ∃ a c h : Nat, a ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧
      p 0 = 15 ∧ p 1 = 2+9*a ∧ p 2 = 7+9*c ∧
      [carry p 0,carry p 1,carry p 2,carry p 3] = [0,1,a,c] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] = [1,a,c,h] := by
  obtain ⟨hp0,hl1⟩ := growing_head_six _ _ _ (growing_head p L _ ha hg h0)
  have hh1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hh2 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hh3 := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have hl2b := carry_bounded p L ha.2.2.1 2 (by omega)
  have hl3b := carry_bounded p L ha.2.2.1 3 (by omega)
  have htLow2 := (folded_carry_transition p L 1 (by omega) ha.2.2.2.1).1
  change carry p 2 = (p 1 + carry p 1)/10 at htLow2
  rw [hl1] at htLow2
  have htHigh1 := high_transition p L 1 ha (by omega)
  change carry p (L-1) = (p 1 + carry p (L-2))/10 at htHigh1
  have he1 := growing_emission p L 1 ha (by omega) (by omega) hg
  change nextColumns p L 1 = (p 1 + carry p 1)%10 +
    (p 0 + carry p (L-1))%10 at he1
  rw [h1,hp0,hl1] at he1
  obtain ⟨hp1,hl2⟩ := growing_six_eight_second
    (p 1) (carry p 2) (carry p (L-1)) (carry p (L-2))
    (ha.2.2.1 1 (by omega)) hl2b hh1 hh2 htLow2 htHigh1 he1.symm
  have htLow3 := (folded_carry_transition p L 2 (by omega) ha.2.2.2.1).1
  change carry p 3 = (p 2 + carry p 2)/10 at htLow3
  rw [hl2] at htLow3
  have htHigh2 := high_transition p L 2 ha (by omega)
  change carry p (L-2) = (p 2 + carry p (L-3))/10 at htHigh2
  have he2 := growing_emission p L 2 ha (by omega) (by omega) hg
  change nextColumns p L 2 = (p 2 + carry p 2)%10 +
    (p 1 + carry p (L-2))%10 at he2
  rw [h2,hp1,hl2] at he2
  obtain ⟨hp2,hl3⟩ := growing_six_eight_third
    (p 2) (carry p (L-1)) (carry p 3) (carry p (L-2)) (carry p (L-3))
    (ha.2.2.1 2 (by omega)) hh1 hl3b hh2 hh3 htLow3 htHigh2 he2.symm
  have hl0 : carry p 0 = 0 := rfl
  exact ⟨carry p (L-1),carry p (L-2),carry p (L-3),hh1,hh2,hh3,
    hp0,hp1,hp2,by simp only [hl0,hl1,hl2,hl3],by simp only [hg]⟩

private theorem growing_three_two_prefix
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 3) (h1 : nextColumns p L 1 = 2) :
    p 0 = 12 ∧ carry p 1 = 1 ∧ p 1 = 9 ∧ carry p 2 = 1 ∧
      carry p (L-1) = 0 ∧ carry p (L-2) = 0 := by
  obtain ⟨hp0,hl1⟩ := growing_head_three _ _ _ (growing_head p L 3 ha hg h0)
  have hh1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hh2 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hl2b := carry_bounded p L ha.2.2.1 2 (by omega)
  have htLow := (folded_carry_transition p L 1 (by omega) ha.2.2.2.1).1
  change carry p 2 = (p 1 + carry p 1)/10 at htLow
  rw [hl1] at htLow
  have htHigh := high_transition p L 1 ha (by omega)
  change carry p (L-1) = (p 1 + carry p (L-2))/10 at htHigh
  have he1 := growing_emission p L 1 ha (by omega) (by omega) hg
  change nextColumns p L 1 = (p 1 + carry p 1)%10 +
    (p 0 + carry p (L-1))%10 at he1
  rw [h1,hp0,hl1] at he1
  obtain ⟨hp1,hl2,hh10,hh20⟩ := growing_minimum_second
    (p 1) (carry p 2) (carry p (L-1)) (carry p (L-2)) 12
    (ha.2.2.1 1 (by omega)) hl2b hh1 hh2 (Or.inl rfl)
    htLow htHigh he1.symm
  exact ⟨hp0,hl1,hp1,hl2,hh10,hh20⟩

private theorem growing_three_two_ten_profile
    (p : Nat → Nat) (L c : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hc : c ≤ 1) (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 3)
    (h1 : nextColumns p L 1 = 2)
    (h2 : nextColumns p L 2 = 10+3*c) :
    ∃ h : Nat, h ≤ 1 ∧ p 0 = 12 ∧ p 1 = 9 ∧ p 2 = 3*c ∧
      [carry p 0,carry p 1,carry p 2,carry p 3] = [0,1,1,0] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] = [1,0,0,h] := by
  obtain ⟨hp0,hl1,hp1,hl2,hh1,hh2⟩ :=
    growing_three_two_prefix p L ha hL hg h0 h1
  have hh3 := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have hl3b := carry_bounded p L ha.2.2.1 3 (by omega)
  have htLow := (folded_carry_transition p L 2 (by omega) ha.2.2.2.1).1
  change carry p 3 = (p 2 + carry p 2)/10 at htLow
  rw [hl2] at htLow
  have htHigh := high_transition p L 2 ha (by omega)
  change carry p (L-2) = (p 2 + carry p (L-3))/10 at htHigh
  rw [hh2] at htHigh
  have he2 := growing_emission p L 2 ha (by omega) (by omega) hg
  change nextColumns p L 2 = (p 2 + carry p 2)%10 +
    (p 1 + carry p (L-2))%10 at he2
  rw [h2,hp1,hl2,hh2] at he2
  simp only [Nat.add_zero,Nat.reduceMod] at he2
  obtain ⟨hp2,hl3⟩ := growing_three_two_third
    (p 2) (carry p 3) (carry p (L-3)) c
    (ha.2.2.1 2 (by omega)) hl3b hh3 hc htLow htHigh he2.symm
  have hl0 : carry p 0 = 0 := rfl
  exact ⟨carry p (L-3),hh3,hp0,hp1,hp2,
    by simp only [hl0,hl1,hl2,hl3],by simp only [hg,hh1,hh2]⟩

private theorem actual_three_even_second_grows
    (k W j : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hcanon : Canonical (orbit 196 k) d W)
    (hW : 5 ≤ W) (hj : j ≤ 1)
    (h0 : columnSum d W 0 = 3) (h1 : columnSum d W 1 = 2+2*j) :
    ∃ a : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) a L ∧
      Admissible L (columnSum a L) ∧ 4 ≤ L ∧
      nextWidth (columnSum a L) L = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum a L) L i = columnSum d W i) ∧
      carry (columnSum a L) L = 1 := by
  obtain ⟨a,L,hprev,ha,hL,hwidth,hcols⟩ :=
    actual_predecessor k W d hk hcanon hW
  have hout0 := (hcols 0 (by omega)).trans h0
  have hout1 := (hcols 1 (by omega)).trans h1
  have hnotng : carry (columnSum a L) L ≠ 0 := by
    intro hng
    have hl0 : carry (columnSum a L) 0 = 0 := rfl
    have hh0 : carry (columnSum a L) (L-0) = 0 := by
      simpa only [Nat.sub_zero] using hng
    obtain ⟨hp0,hl1,hh1⟩ := ng_0_0_three _ _ _
      (ng_cell (columnSum a L) L 0 0 0 3 ha (by omega) hng hl0 hh0 hout0)
    obtain ⟨hp1,_hl2,_hh2⟩ := ng_three_even_second _ _ _ j hj
      (ng_cell (columnSum a L) L 1 0 1 (2+2*j)
        ha (by omega) hng hl1 hh1 hout1)
    have hglobal :=
      P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal.actual196_outer_one_tail
        (k-1) a L hprev hp0
    have hcap := hglobal.1
    rw [hp1] at hcap
    omega
  have hg : carry (columnSum a L) L = 1 := by
    have hbit := carry_bounded (columnSum a L) L ha.2.2.1 L (Nat.le_refl L)
    omega
  exact ⟨a,L,hprev,ha,hL,hwidth,hcols,hg⟩

private theorem actual_incoming_twelve_one_three
    (k W b c : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (hb : b ≤ 1)
    (hc : c ≤ 1)
    (h0 : columnSum d W 0 = 12)
    (h1 : columnSum d W 1 = 1+9*b)
    (h2 : columnSum d W 2 = 3+9*c) :
    ∃ a : Nat → Nat,
      Canonical (orbit 196 (k-1)) a W ∧ Admissible W (columnSum a W) ∧
      nextWidth (columnSum a W) W = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum a W) W i = columnSum d W i) ∧
      carry (columnSum a W) W = 0 ∧
      columnSum a W 0 = 6 ∧ columnSum a W 1 = 5*b ∧
      columnSum a W 2 = 11-10*b+5*c ∧
      [carry (columnSum a W) 0,carry (columnSum a W) 1,
       carry (columnSum a W) 2,carry (columnSum a W) 3] = [0,0,0,1-b] ∧
      [carry (columnSum a W) W,carry (columnSum a W) (W-1),
       carry (columnSum a W) (W-2),carry (columnSum a W) (W-3)] =
        [0,0,1-b,1-c] := by
  obtain ⟨a,L,hprev,ha,hL,hwidth,hcols⟩ :=
    actual_predecessor k W d hk hcanon hW
  obtain ⟨hng,hp0,hp1,hp2,hl,hh⟩ :=
    incoming_twelve_one_three (columnSum a L) L b c ha hL hb hc
      ((hcols 0 (by omega)).trans h0)
      ((hcols 1 (by omega)).trans h1)
      ((hcols 2 (by omega)).trans h2)
  have hLW : L = W := by
    simpa only [nextWidth,if_pos hng] using hwidth
  subst L
  exact ⟨a,hprev,ha,hwidth,hcols,hng,hp0,hp1,hp2,hl,hh⟩

private theorem actual_incoming_six_zero
    (k W c : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (hc : c ≤ 1)
    (h0 : columnSum d W 0 = 6)
    (h1 : columnSum d W 1 = 0)
    (h2 : columnSum d W 2 = 11+5*c) :
    ∃ a : Nat → Nat,
      Canonical (orbit 196 (k-1)) a W ∧ Admissible W (columnSum a W) ∧
      nextWidth (columnSum a W) W = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum a W) W i = columnSum d W i) ∧
      carry (columnSum a W) W = 0 ∧
      columnSum a W 0 = 3 ∧ columnSum a W 1 = 0 ∧
      columnSum a W 2 = 5+3*c ∧
      [carry (columnSum a W) 0,carry (columnSum a W) 1,
       carry (columnSum a W) 2,carry (columnSum a W) 3] = [0,0,0,0] ∧
      [carry (columnSum a W) W,carry (columnSum a W) (W-1),
       carry (columnSum a W) (W-2),carry (columnSum a W) (W-3)] =
        [0,0,0,1-c] := by
  obtain ⟨a,L,hprev,ha,hL,hwidth,hcols⟩ :=
    actual_predecessor k W d hk hcanon hW
  obtain ⟨hng,hp0,hp1,hp2,hl,hh⟩ :=
    incoming_six_zero (columnSum a L) L c ha hL hc
      ((hcols 0 (by omega)).trans h0)
      ((hcols 1 (by omega)).trans h1)
      ((hcols 2 (by omega)).trans h2)
  have hLW : L = W := by
    simpa only [nextWidth,if_pos hng] using hwidth
  subst L
  exact ⟨a,hprev,ha,hwidth,hcols,hng,hp0,hp1,hp2,hl,hh⟩

private theorem actual_incoming_three_zero
    (k W c : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (hc : c ≤ 1)
    (h0 : columnSum d W 0 = 3)
    (h1 : columnSum d W 1 = 0)
    (h2 : columnSum d W 2 = 5+3*c) :
    ∃ a : Nat → Nat,
      Canonical (orbit 196 (k-1)) a W ∧ Admissible W (columnSum a W) ∧
      nextWidth (columnSum a W) W = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum a W) W i = columnSum d W i) ∧
      carry (columnSum a W) W = 0 ∧
      columnSum a W 0 = 1 ∧ columnSum a W 1 = 10 ∧
      columnSum a W 2 = 2+c ∧
      [carry (columnSum a W) 0,carry (columnSum a W) 1,
       carry (columnSum a W) 2,carry (columnSum a W) 3] = [0,0,1,0] ∧
      [carry (columnSum a W) W,carry (columnSum a W) (W-1),
       carry (columnSum a W) (W-2),carry (columnSum a W) (W-3)] =
        [0,1,0,c] := by
  obtain ⟨a,L,hprev,ha,hL,hwidth,hcols⟩ :=
    actual_predecessor k W d hk hcanon hW
  obtain ⟨hng,hp0,hp1,hp2,hl,hh⟩ :=
    incoming_three_zero (columnSum a L) L c ha hL hc
      ((hcols 0 (by omega)).trans h0)
      ((hcols 1 (by omega)).trans h1)
      ((hcols 2 (by omega)).trans h2)
  have hLW : L = W := by
    simpa only [nextWidth,if_pos hng] using hwidth
  subst L
  exact ⟨a,hprev,ha,hwidth,hcols,hng,hp0,hp1,hp2,hl,hh⟩

private theorem actual_incoming_six_five
    (k W c : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (hc : c ≤ 1)
    (h0 : columnSum d W 0 = 6)
    (h1 : columnSum d W 1 = 5)
    (h2 : columnSum d W 2 = 1+5*c) :
    ∃ a : Nat → Nat,
      Canonical (orbit 196 (k-1)) a W ∧ Admissible W (columnSum a W) ∧
      nextWidth (columnSum a W) W = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum a W) W i = columnSum d W i) ∧
      carry (columnSum a W) W = 0 ∧
      columnSum a W 0 = 3 ∧ columnSum a W 1 = 2 ∧
      columnSum a W 2 = 10+3*c ∧
      [carry (columnSum a W) 0,carry (columnSum a W) 1,
       carry (columnSum a W) 2,carry (columnSum a W) 3] = [0,0,0,1] ∧
      [carry (columnSum a W) W,carry (columnSum a W) (W-1),
       carry (columnSum a W) (W-2),carry (columnSum a W) (W-3)] =
        [0,0,1,1-c] := by
  obtain ⟨a,L,hprev,ha,hL,hwidth,hcols⟩ :=
    actual_predecessor k W d hk hcanon hW
  obtain ⟨hng,hp0,hp1,hp2,hl,hh⟩ :=
    incoming_six_five (columnSum a L) L c ha hL hc
      ((hcols 0 (by omega)).trans h0)
      ((hcols 1 (by omega)).trans h1)
      ((hcols 2 (by omega)).trans h2)
  have hLW : L = W := by
    simpa only [nextWidth,if_pos hng] using hwidth
  subst L
  exact ⟨a,hprev,ha,hwidth,hcols,hng,hp0,hp1,hp2,hl,hh⟩

private theorem actual_incoming_twelve_nine
    (k W c : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (hc : c ≤ 1)
    (h0 : columnSum d W 0 = 12)
    (h1 : columnSum d W 1 = 9)
    (h2 : columnSum d W 2 = 3*c) :
    ∃ a : Nat → Nat,
      Canonical (orbit 196 (k-1)) a W ∧ Admissible W (columnSum a W) ∧
      nextWidth (columnSum a W) W = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum a W) W i = columnSum d W i) ∧
      carry (columnSum a W) W = 0 ∧
      columnSum a W 0 = 6 ∧ columnSum a W 1 = 4 ∧
      columnSum a W 2 = 10+c ∧
      [carry (columnSum a W) 0,carry (columnSum a W) 1,
       carry (columnSum a W) 2,carry (columnSum a W) 3] = [0,0,0,1] ∧
      [carry (columnSum a W) W,carry (columnSum a W) (W-1),
       carry (columnSum a W) (W-2),carry (columnSum a W) (W-3)] =
        [0,0,1,c] := by
  obtain ⟨a,L,hprev,ha,hL,hwidth,hcols⟩ :=
    actual_predecessor k W d hk hcanon hW
  obtain ⟨hng,hp0,hp1,hp2,hl,hh⟩ :=
    incoming_twelve_nine (columnSum a L) L c ha hL hc
      ((hcols 0 (by omega)).trans h0)
      ((hcols 1 (by omega)).trans h1)
      ((hcols 2 (by omega)).trans h2)
  have hLW : L = W := by
    simpa only [nextWidth,if_pos hng] using hwidth
  subst L
  exact ⟨a,hprev,ha,hwidth,hcols,hng,hp0,hp1,hp2,hl,hh⟩

private theorem actual_incoming_six_four
    (k W c : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (hc : c ≤ 1)
    (h0 : columnSum d W 0 = 6)
    (h1 : columnSum d W 1 = 4)
    (h2 : columnSum d W 2 = 10+c) :
    ∃ a : Nat → Nat,
      Canonical (orbit 196 (k-1)) a W ∧ Admissible W (columnSum a W) ∧
      nextWidth (columnSum a W) W = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum a W) W i = columnSum d W i) ∧
      carry (columnSum a W) W = 0 ∧
      columnSum a W 0 = 3 ∧ columnSum a W 1 = 2 ∧
      columnSum a W 2 = 5 ∧
      [carry (columnSum a W) 0,carry (columnSum a W) 1,
       carry (columnSum a W) 2,carry (columnSum a W) 3] = [0,0,0,0] ∧
      [carry (columnSum a W) W,carry (columnSum a W) (W-1),
       carry (columnSum a W) (W-2),carry (columnSum a W) (W-3)] =
        [0,0,0,c] := by
  obtain ⟨a,L,hprev,ha,hL,hwidth,hcols⟩ :=
    actual_predecessor k W d hk hcanon hW
  obtain ⟨hng,hp0,hp1,hp2,hl,hh⟩ :=
    incoming_six_four (columnSum a L) L c ha hL hc
      ((hcols 0 (by omega)).trans h0)
      ((hcols 1 (by omega)).trans h1)
      ((hcols 2 (by omega)).trans h2)
  have hLW : L = W := by
    simpa only [nextWidth,if_pos hng] using hwidth
  subst L
  exact ⟨a,hprev,ha,hwidth,hcols,hng,hp0,hp1,hp2,hl,hh⟩

private theorem actual_three_four_four_growing_parent
    (k W : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 3)
    (h1 : columnSum d W 1 = 4)
    (h2 : columnSum d W 2 = 4) :
    ∃ u : Nat → Nat, ∃ a c h : Nat,
      Canonical (orbit 196 (k-1)) u (W-1) ∧
      Admissible (W-1) (columnSum u (W-1)) ∧ 5 ≤ W-1 ∧
      nextWidth (columnSum u (W-1)) (W-1) = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum u (W-1)) (W-1) i = columnSum d W i) ∧
      carry (columnSum u (W-1)) (W-1) = 1 ∧
      a ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧
      columnSum u (W-1) 0 = 12 ∧ columnSum u (W-1) 1 = 1+9*a ∧
      columnSum u (W-1) 2 = 3+9*c ∧
      [carry (columnSum u (W-1)) 0,carry (columnSum u (W-1)) 1,
       carry (columnSum u (W-1)) 2,carry (columnSum u (W-1)) 3] = [0,1,a,c] ∧
      [carry (columnSum u (W-1)) (W-1),carry (columnSum u (W-1)) ((W-1)-1),
       carry (columnSum u (W-1)) ((W-1)-2),carry (columnSum u (W-1)) ((W-1)-3)] =
        [1,a,c,h] := by
  obtain ⟨u,L,hprev,ha,hL,hwidth,hcols,hg⟩ :=
    actual_three_even_second_grows k W 1 d hk hcanon hW (by decide) h0 (by omega)
  obtain ⟨a,c,h,hba,hbc,hbh,hp0,hp1,hp2,hl,hh⟩ :=
    growing_three_four_four_profile (columnSum u L) L ha hL hg
      ((hcols 0 (by omega)).trans h0)
      ((hcols 1 (by omega)).trans h1)
      ((hcols 2 (by omega)).trans h2)
  have hL5 : 5 ≤ L := by
    by_cases hfour : L = 4
    · have hs := columnSum_symmetric u L 1 (by omega)
      have hi : L-1-1 = 2 := by omega
      rw [hi,hp1,hp2] at hs
      omega
    · omega
  have hLG : L+1 = W := by
    simpa only [nextWidth,hg,Nat.one_ne_zero,if_false] using hwidth
  have hLW : L = W-1 := by omega
  subst L
  exact ⟨u,a,c,h,hprev,ha,hL5,hwidth,hcols,hg,hba,hbc,hbh,hp0,hp1,hp2,hl,hh⟩

private theorem actual_three_two_ten_growing_parent
    (k W c : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (hc : c ≤ 1)
    (h0 : columnSum d W 0 = 3)
    (h1 : columnSum d W 1 = 2)
    (h2 : columnSum d W 2 = 10+3*c) :
    ∃ u : Nat → Nat, ∃ h : Nat,
      Canonical (orbit 196 (k-1)) u (W-1) ∧
      Admissible (W-1) (columnSum u (W-1)) ∧ 5 ≤ W-1 ∧
      nextWidth (columnSum u (W-1)) (W-1) = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum u (W-1)) (W-1) i = columnSum d W i) ∧
      carry (columnSum u (W-1)) (W-1) = 1 ∧
      h ≤ 1 ∧ columnSum u (W-1) 0 = 12 ∧ columnSum u (W-1) 1 = 9 ∧
      columnSum u (W-1) 2 = 3*c ∧
      [carry (columnSum u (W-1)) 0,carry (columnSum u (W-1)) 1,
       carry (columnSum u (W-1)) 2,carry (columnSum u (W-1)) 3] = [0,1,1,0] ∧
      [carry (columnSum u (W-1)) (W-1),carry (columnSum u (W-1)) ((W-1)-1),
       carry (columnSum u (W-1)) ((W-1)-2),carry (columnSum u (W-1)) ((W-1)-3)] =
        [1,0,0,h] := by
  obtain ⟨u,L,hprev,ha,hL,hwidth,hcols,hg⟩ :=
    actual_three_even_second_grows k W 0 d hk hcanon hW (by decide) h0 h1
  obtain ⟨h,hbh,hp0,hp1,hp2,hl,hh⟩ :=
    growing_three_two_ten_profile (columnSum u L) L c ha hL hc hg
      ((hcols 0 (by omega)).trans h0)
      ((hcols 1 (by omega)).trans h1)
      ((hcols 2 (by omega)).trans h2)
  have hL5 : 5 ≤ L := by
    by_cases hfour : L = 4
    · have hs := columnSum_symmetric u L 1 (by omega)
      have hi : L-1-1 = 2 := by omega
      rw [hi,hp1,hp2] at hs
      omega
    · omega
  have hLG : L+1 = W := by
    simpa only [nextWidth,hg,Nat.one_ne_zero,if_false] using hwidth
  have hLW : L = W-1 := by omega
  subst L
  exact ⟨u,h,hprev,ha,hL5,hwidth,hcols,hg,hbh,hp0,hp1,hp2,hl,hh⟩

private theorem actual_three_two_five_impossible
    (k W : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 3)
    (h1 : columnSum d W 1 = 2)
    (h2 : columnSum d W 2 = 5) : False := by
  obtain ⟨u,L,_hprev,ha,hL,_hwidth,hcols,hg⟩ :=
    actual_three_even_second_grows k W 0 d hk hcanon hW (by decide) h0 h1
  obtain ⟨_hp0,_hl1,hp1,hl2,_hh1,hh2⟩ :=
    growing_three_two_prefix (columnSum u L) L ha hL hg
      ((hcols 0 (by omega)).trans h0)
      ((hcols 1 (by omega)).trans h1)
  have hout2 := (hcols 2 (by omega)).trans h2
  have he2 := growing_emission (columnSum u L) L 2 ha (by omega) (by omega) hg
  change nextColumns (columnSum u L) L 2 =
    (columnSum u L 2 + carry (columnSum u L) 2)%10 +
    (columnSum u L 1 + carry (columnSum u L) (L-2))%10 at he2
  rw [hout2,hp1,hl2,hh2] at he2
  simp only [Nat.add_zero,Nat.reduceMod] at he2
  omega

theorem actual196_three_four_four_impossible
    (k W : Nat) (d : Nat → Nat)
    (hk : 7 ≤ k) (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 3)
    (h1 : columnSum d W 1 = 4)
    (h2 : columnSum d W 2 = 4) : False := by
  obtain ⟨u,a,c,_h,hcu,_hau,hW1,_hwu,_hcolu,_hgu,ha,hc,_hh,
      hu0,hu1,hu2,_hlu,_hhu⟩ :=
    actual_three_four_four_growing_parent k W d (by omega) hcanon hW h0 h1 h2
  obtain ⟨v,hcv,_hav,_hwv,_hcolv,_hngv,hv0,hv1,hv2,_hlv,_hhv⟩ :=
    actual_incoming_twelve_one_three (k-1) (W-1) a c u
      (by omega) hcu hW1 ha hc hu0 hu1 hu2
  have ht2 : (k-1)-1 = k-2 := by omega
  rw [ht2] at hcv
  have ha' : a = 0 ∨ a = 1 := by omega
  rcases ha' with rfl | rfl
  · obtain ⟨w,hcw,_haw,_hww,_hcolw,_hngw,hw0,hw1,hw2,_hlw,_hhw⟩ :=
      actual_incoming_six_zero (k-2) (W-1) c v
        (by omega) hcv hW1 hc hv0 (by omega) (by omega)
    have ht3 : (k-2)-1 = k-3 := by omega
    rw [ht3] at hcw
    obtain ⟨z,hcz,_haz,_hwz,_hcolz,_hngz,hz0,hz1,hz2,_hlz,_hhz⟩ :=
      actual_incoming_three_zero (k-3) (W-1) c w
        (by omega) hcw hW1 hc hw0 hw1 hw2
    have ht4 : (k-3)-1 = k-4 := by omega
    rw [ht4] at hcz
    have hglobal :=
      P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal.actual196_outer_one_tail
        (k-4) z (W-1) hcz hz0
    have hpositive : 0 < columnSum z (W-1) 1 := by omega
    have hlower := (hglobal.2.2.2 hpositive).1
    rw [hz1,hz2] at hlower
    omega
  · obtain ⟨w,hcw,_haw,_hww,_hcolw,_hngw,hw0,hw1,hw2,_hlw,_hhw⟩ :=
      actual_incoming_six_five (k-2) (W-1) c v
        (by omega) hcv hW1 hc hv0 (by omega) (by omega)
    have ht3 : (k-2)-1 = k-3 := by omega
    rw [ht3] at hcw
    obtain ⟨x,_r,hcx,_hax,hW2,_hwx,_hcolx,_hgx,_hr,hx0,hx1,hx2,_hlx,_hhx⟩ :=
      actual_three_two_ten_growing_parent (k-3) (W-1) c w
        (by omega) hcw hW1 hc hw0 hw1 hw2
    have ht4 : (k-3)-1 = k-4 := by omega
    rw [ht4] at hcx
    obtain ⟨y,hcy,_hay,_hwy,_hcoly,_hngy,hy0,hy1,hy2,_hly,_hhy⟩ :=
      actual_incoming_twelve_nine (k-4) ((W-1)-1) c x
        (by omega) hcx hW2 hc hx0 hx1 hx2
    have ht5 : (k-4)-1 = k-5 := by omega
    rw [ht5] at hcy
    obtain ⟨z,hcz,_haz,_hwz,_hcolz,_hngz,hz0,hz1,hz2,_hlz,_hhz⟩ :=
      actual_incoming_six_four (k-5) ((W-1)-1) c y
        (by omega) hcy hW2 hc hy0 hy1 hy2
    have ht6 : (k-5)-1 = k-6 := by omega
    rw [ht6] at hcz
    exact actual_three_two_five_impossible (k-6) ((W-1)-1) z
      (by omega) hcz hW2 hz0 hz1 hz2

theorem actual196_six_eight_nine_growing_incoming_profile
    (k W : Nat) (d : Nat → Nat)
    (hk : 8 ≤ k) (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 6)
    (h1 : columnSum d W 1 = 8)
    (h2 : columnSum d W 2 = 9) :
    ∃ u : Nat → Nat, ∃ L a c h : Nat,
      Canonical (orbit 196 (k-1)) u L ∧ Admissible L (columnSum u L) ∧
      5 ≤ L ∧ carry (columnSum u L) L = 1 ∧ L+1 = W ∧
      nextWidth (columnSum u L) L = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum u L) L i = columnSum d W i) ∧
      a ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧
      [columnSum u L 0,columnSum u L 1,columnSum u L 2] = [15,2+9*a,7+9*c] ∧
      [carry (columnSum u L) 0,carry (columnSum u L) 1,
       carry (columnSum u L) 2,carry (columnSum u L) 3] = [0,1,a,c] ∧
      [carry (columnSum u L) L,carry (columnSum u L) (L-1),
       carry (columnSum u L) (L-2),carry (columnSum u L) (L-3)] = [1,a,c,h] := by
  obtain ⟨u,L,hprev,ha,hL,hwidth,hcols⟩ :=
    actual_predecessor k W d (by omega) hcanon hW
  have hout0 := (hcols 0 (by omega)).trans h0
  have hout1 := (hcols 1 (by omega)).trans h1
  have hout2 := (hcols 2 (by omega)).trans h2
  have hnotng : carry (columnSum u L) L ≠ 0 := by
    intro hng
    have hl0 : carry (columnSum u L) 0 = 0 := rfl
    have hh0 : carry (columnSum u L) (L-0) = 0 := by
      simpa only [Nat.sub_zero] using hng
    obtain ⟨hp0,hl1,hh1⟩ := ng_six _ _ _
      (ng_cell (columnSum u L) L 0 0 0 6 ha (by omega) hng hl0 hh0 hout0)
    obtain ⟨hp1,hl2,hh2⟩ := ng_six_eight_second _ _ _
      (ng_cell (columnSum u L) L 1 0 0 8 ha (by omega) hng hl1 hh1 hout1)
    obtain ⟨hp2,_hl3,_hh3⟩ := ng_twelve_nine_second _ _ _
      (ng_cell (columnSum u L) L 2 0 0 9 ha (by omega) hng hl2 hh2 hout2)
    have hLW : L = W := by
      simpa only [nextWidth,if_pos hng] using hwidth
    subst L
    exact actual196_three_four_four_impossible (k-1) W u
      (by omega) hprev hW hp0 hp1 hp2
  have hg : carry (columnSum u L) L = 1 := by
    have hbit := carry_bounded (columnSum u L) L ha.2.2.1 L (Nat.le_refl L)
    omega
  obtain ⟨a,c,h,hba,hbc,hbh,hp0,hp1,hp2,hl,hh⟩ :=
    growing_six_eight_nine_profile (columnSum u L) L ha hL hg hout0 hout1 hout2
  have hL5 : 5 ≤ L := by
    by_cases hfour : L = 4
    · have hs := columnSum_symmetric u L 1 (by omega)
      have hi : L-1-1 = 2 := by omega
      rw [hi,hp1,hp2] at hs
      omega
    · omega
  have hLG : L+1 = W := by
    simpa only [nextWidth,hg,Nat.one_ne_zero,if_false] using hwidth
  exact ⟨u,L,a,c,h,hprev,ha,hL5,hg,hLG,hwidth,hcols,hba,hbc,hbh,
    by simp only [hp0,hp1,hp2],hl,hh⟩

#print axioms P196.Actual196NongrowthAdjacency.ThreeFourFourIncomingObstruction.actual196_three_four_four_impossible
#print axioms P196.Actual196NongrowthAdjacency.ThreeFourFourIncomingObstruction.actual196_six_eight_nine_growing_incoming_profile

end P196.Actual196NongrowthAdjacency.ThreeFourFourIncomingObstruction
