import P196.Foundations.LychrelDigitSums
import P196.Actual196NongrowthAdjacency.NineFourteenTenTwelveReturnFrontier

/-!
SOURCE_ONLY_UNCOMPILED. A complete incoming cover for actual [1,4,6,3]
under the retained width-nine qualification. The extra high-fourth carry
from the SAME nongrowing a1v1 history excludes width nine and yields
width at least ten. The full parent history, including both other growth
alternatives, is retained by one conclusion-only insertion.
The new predecessor is [10,3+9*b,3+9*c,9*e], with e<=c and e<=f.
Its reflected carries differ from the older fourth-two family.
No orbit occurrence, universal exclusion, or global descent is asserted.
-/

namespace P196.Actual196NongrowthAdjacency.OneFourSixThreeIncoming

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

private theorem high_transition
    (p : Nat → Nat) (L i : Nat) (ha : Admissible L p) (hfit : i < L) :
    carry p (L-i) = (p i + carry p (L-(i+1)))/10 := by
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using (folded_carry_transition p L i hfit ha.2.2.2.1).2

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

private theorem affine_low_carry
    (r b c : Nat) (hr0 : 1 ≤ r) (hr8 : r ≤ 8)
    (hb : b ≤ 1) (hc : c ≤ 1) :
    (r+9*b+c)/10 = b := by
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases hbCases with rfl | rfl <;> rcases hcCases with rfl | rfl <;>
    simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero] <;> omega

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

private theorem growing_one_four_second
    (x b c : Nat) (_hx : x ≤ 18) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (_hback : b = (x+c)/10)
    (_hout : (x+1)%10+(10+b)%10 = 4) :
    x = 3+9*b := by
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases hbCases with rfl | rfl <;> rcases hcCases with rfl | rfl
  all_goals simp only [Nat.zero_add,Nat.add_zero,Nat.reduceMul,
    Nat.reduceAdd,Nat.reduceMod] at _hback _hout ⊢
  all_goals omega

private theorem growing_one_four_six_third
    (x b c d : Nat) (_hx : x ≤ 18)
    (_hb : b ≤ 1) (_hc : c ≤ 1) (_hd : d ≤ 1)
    (_hback : c = (x+d)/10)
    (_hout : (x+b)%10+(3+9*b+c)%10 = 6) :
    x = 3+9*c := by
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  have hdCases : d = 0 ∨ d = 1 := by omega
  rcases hbCases with rfl | rfl <;> rcases hcCases with rfl | rfl <;>
    rcases hdCases with rfl | rfl
  all_goals simp only [Nat.zero_add,Nat.add_zero,Nat.reduceMul,
    Nat.reduceAdd,Nat.reduceMod] at _hback _hout ⊢
  all_goals omega

private theorem three_after_affine_three_scalar
    (x c e f : Nat) (_hx : x ≤ 18)
    (_hc : c ≤ 1) (_he : e ≤ 1) (_hf : f ≤ 1)
    (_hback : e = (x+f)/10)
    (_hout : (x+c)%10+(3+9*c+e)%10 = 3) :
    x = 9*e ∧ e ≤ c ∧ e ≤ f ∧ (x+c)/10 = e := by
  have hcCases : c = 0 ∨ c = 1 := by omega
  have heCases : e = 0 ∨ e = 1 := by omega
  have hfCases : f = 0 ∨ f = 1 := by omega
  rcases hcCases with rfl | rfl <;> rcases heCases with rfl | rfl <;>
    rcases hfCases with rfl | rfl
  all_goals refine ⟨?_,?_,?_,?_⟩ <;>
    simp only [Nat.zero_add,Nat.add_zero,Nat.reduceMul,
      Nat.reduceAdd,Nat.reduceMod] at _hback _hout ⊢ <;> omega

private theorem growing_one_four_six_three_profile
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 1) (h1 : nextColumns p L 1 = 4)
    (h2 : nextColumns p L 2 = 6) (h3 : nextColumns p L 3 = 3) :
    ∃ b c e f : Nat, b ≤ 1 ∧ c ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1 ∧
      e ≤ c ∧ e ≤ f ∧
      [p 0,p 1,p 2,p 3] = [10,3+9*b,3+9*c,9*e] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,1,b,c,e] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] =
        [1,b,c,e,f] ∧
      (L = 8 → f = e) := by
  obtain ⟨hp0,hl1⟩ := growing_head_small
    (p 0) (carry p 1) (carry p (L-1)) 1 (by decide) (by decide)
    (growing_head p L 1 ha hg h0)
  have hb := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hc := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hd := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have he := carry_bounded p L ha.2.2.1 (L-4) (Nat.sub_le L 4)
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1+carry p 1)%10+(p 0+carry p (L-1))%10 at he1
  rw [h1,hp0,hl1] at he1
  have hp1 := growing_one_four_second
    (p 1) (carry p (L-1)) (carry p (L-2))
    (ha.2.2.1 1 (by omega)) hb hc
    (high_transition p L 1 ha (by omega)) he1.symm
  have hl2 : carry p 2 = carry p (L-1) := by
    have ht := (folded_carry_transition p L 1 (by omega) ha.2.2.2.1).1
    rw [hp1,hl1] at ht
    exact ht.trans (affine_low_carry 3 (carry p (L-1)) 1
      (by decide) (by decide) hb (by decide))
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 =
    (p 2+carry p 2)%10+(p 1+carry p (L-2))%10 at he2
  rw [h2,hp1,hl2] at he2
  have hp2 := growing_one_four_six_third
    (p 2) (carry p (L-1)) (carry p (L-2)) (carry p (L-3))
    (ha.2.2.1 2 (by omega)) hb hc hd
    (high_transition p L 2 ha (by omega)) he2.symm
  have hl3 : carry p 3 = carry p (L-2) := by
    have ht := (folded_carry_transition p L 2 (by omega) ha.2.2.2.1).1
    rw [hp2,hl2] at ht
    exact ht.trans (affine_low_carry 3 (carry p (L-2)) (carry p (L-1))
      (by decide) (by decide) hc hb)
  have he3 := growing_emission p L 3 ha (by decide) (by omega) hg
  change nextColumns p L 3 =
    (p 3+carry p 3)%10+(p 2+carry p (L-3))%10 at he3
  rw [h3,hp2,hl3] at he3
  obtain ⟨hp3,hec,hef,hl4scalar⟩ := three_after_affine_three_scalar
    (p 3) (carry p (L-2)) (carry p (L-3)) (carry p (L-4))
    (ha.2.2.1 3 (by omega)) hc hd he
    (high_transition p L 3 ha (by omega)) he3.symm
  have hl4 : carry p 4 = carry p (L-3) := by
    have ht := (folded_carry_transition p L 3 (by omega) ha.2.2.2.1).1
    rw [hl3] at ht
    exact ht.trans hl4scalar
  have hfit8 : L = 8 → carry p (L-4) = carry p (L-3) := by
    intro h8
    have hindex : L-4 = 4 := by omega
    rw [hindex]
    exact hl4
  have hl0 : carry p 0 = 0 := rfl
  refine ⟨carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4),
    hb,hc,hd,he,hec,hef,?_,?_,?_,hfit8⟩
  · simp only [hp0,hp1,hp2,hp3]
  · simp only [hl0,hl1,hl2,hl3,hl4]
  · simp only [hg]

private theorem one_four_six_three_low_four
    (p : Nat → Nat)
    (h0 : p 0 = 1) (h1 : p 1 = 4) (h2 : p 2 = 6) (h3 : p 3 = 3) :
    carry p 4 = 0 := by
  change (p 3+(p 2+(p 1+(p 0+0)/10)/10)/10)/10 = 0
  simp only [h0,h1,h2,h3,Nat.reduceAdd,Nat.reduceDiv]

private theorem growing_eight_affine_center_zero
    (p : Nat → Nat) (ha : Admissible 8 p) (hg : carry p 8 = 1)
    (e : Nat) (he : e ≤ 1) (hp3 : p 3 = 9*e) (hl4 : carry p 4 = e) :
    nextColumns p 8 4 = 0 := by
  have hs := ha.2.2.2.1 3 (by decide)
  change p 3 = p 4 at hs
  have hp4 : p 4 = 9*e := hs.symm.trans hp3
  have hem := growing_emission p 8 4 ha (by decide) (by decide) hg
  change nextColumns p 8 4 = (p 4+carry p 4)%10+(p 3+carry p 4)%10 at hem
  rw [hp4,hp3,hl4] at hem
  have heCases : e = 0 ∨ e = 1 := by omega
  rcases heCases with he0 | he1
  · simpa only [he0,Nat.reduceMul,Nat.reduceAdd,Nat.reduceMod] using hem
  · simpa only [he1,Nat.reduceMul,Nat.reduceAdd,Nat.reduceMod] using hem

theorem actual196_one_four_six_three_incoming
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 9 ≤ W)
    (h0 : columnSum d W 0 = 1) (h1 : columnSum d W 1 = 4)
    (h2 : columnSum d W 2 = 6) (h3 : columnSum d W 3 = 3) :
    0 < k ∧ (k-1) < k ∧
      ∃ p : Nat → Nat, ∃ L : Nat,
        Canonical (orbit 196 (k-1)) p L ∧ Admissible L (columnSum p L) ∧
        8 ≤ L ∧ L+1 = W ∧ carry (columnSum p L) L = 1 ∧
        nextWidth (columnSum p L) L = W ∧
        (∀ i : Nat, i < W → nextColumns (columnSum p L) L i = columnSum d W i) ∧
        ∃ b c e f : Nat, b ≤ 1 ∧ c ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1 ∧ e ≤ c ∧ e ≤ f ∧
          [columnSum p L 0,columnSum p L 1,columnSum p L 2,columnSum p L 3] =
            [10,3+9*b,3+9*c,9*e] ∧
          [carry (columnSum p L) 0,carry (columnSum p L) 1,
           carry (columnSum p L) 2,carry (columnSum p L) 3,
           carry (columnSum p L) 4] = [0,1,b,c,e] ∧
          [carry (columnSum p L) L,carry (columnSum p L) (L-1),
           carry (columnSum p L) (L-2),carry (columnSum p L) (L-3),
           carry (columnSum p L) (L-4)] = [1,b,c,e,f] ∧
          (L = 8 → f = e) := by
  have hk := actual_positive_clock k W d hcanon (by omega)
  obtain ⟨p,L,hcanP,ha,hL,hnext,hjoin⟩ := actual_predecessor k W d hk hcanon (by omega)
  have ho0 := (hjoin 0 (by omega)).trans h0
  have ho1 := (hjoin 1 (by omega)).trans h1
  have ho2 := (hjoin 2 (by omega)).trans h2
  have ho3 := (hjoin 3 (by omega)).trans h3
  have hnot : ¬ carry (columnSum p L) L = 0 := by
    intro hng
    have hl0 : carry (columnSum p L) 0 = 0 := rfl
    have hh0 : carry (columnSum p L) (L-0) = 0 := by
      simpa only [Nat.sub_zero] using hng
    obtain ⟨hp0,_,_⟩ := ng_zero_zero (columnSum p L 0) 1
      (carry (columnSum p L) 1) (carry (columnSum p L) (L-1))
      (ng_cell (columnSum p L) L 0 0 0 1 ha (by omega) hng hl0 hh0 ho0)
    have hzero : columnSum p L 0 = 0 := by simpa only [Nat.reduceDiv] using hp0
    have hpositive := ha.2.1
    omega
  have hbound := carry_bounded (columnSum p L) L ha.2.2.1 L (Nat.le_refl L)
  have hg : carry (columnSum p L) L = 1 := by omega
  have hplus : L+1 = W := by simpa only [nextWidth,if_neg hnot] using hnext

  obtain ⟨b,c,e,f,hb,hc,he,hf,hec,hef,hpre,hlow,hhigh,hfit8⟩ :=
    growing_one_four_six_three_profile (columnSum p L) L ha hL hg ho0 ho1 ho2 ho3
  exact ⟨hk,by omega,p,L,hcanP,ha,by omega,hplus,hg,hnext,hjoin,
    b,c,e,f,hb,hc,he,hf,hec,hef,hpre,hlow,hhigh,hfit8⟩

theorem actual196_one_four_six_three_retained_incoming
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 9 ≤ W)
    (h0 : columnSum d W 0 = 1) (h1 : columnSum d W 1 = 4)
    (h2 : columnSum d W 2 = 6) (h3 : columnSum d W 3 = 3)
    (hhigh4 : carry (columnSum d W) (W-4) = 1) :
    10 ≤ W ∧ 13 ≤ k ∧ 0 < k ∧ (k-1) < k ∧
      ∃ p : Nat → Nat, ∃ L : Nat,
        Canonical (orbit 196 (k-1)) p L ∧ Admissible L (columnSum p L) ∧
        9 ≤ L ∧ L+1 = W ∧ carry (columnSum p L) L = 1 ∧
        nextWidth (columnSum p L) L = W ∧
        (∀ i : Nat, i < W → nextColumns (columnSum p L) L i = columnSum d W i) ∧
        ∃ b c e f : Nat, b ≤ 1 ∧ c ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1 ∧ e ≤ c ∧ e ≤ f ∧
          [columnSum p L 0,columnSum p L 1,columnSum p L 2,columnSum p L 3] =
            [10,3+9*b,3+9*c,9*e] ∧
          [carry (columnSum p L) 0,carry (columnSum p L) 1,
           carry (columnSum p L) 2,carry (columnSum p L) 3,
           carry (columnSum p L) 4] = [0,1,b,c,e] ∧
          [carry (columnSum p L) L,carry (columnSum p L) (L-1),
           carry (columnSum p L) (L-2),carry (columnSum p L) (L-3),
           carry (columnSum p L) (L-4)] = [1,b,c,e,f] ∧
          (L = 8 → f = e) := by
  obtain ⟨hk,hstrict,p,L,hcanP,ha,hL8,hplus,hg,hnext,hjoin,
      b,c,e,f,hb,hc,he,hf,hec,hef,hpre,hlow,hhigh,hfit8⟩ :=
    actual196_one_four_six_three_incoming k W d hcanon hW h0 h1 h2 h3
  have hW10 : 10 ≤ W := by
    by_cases hlarge : 10 ≤ W
    · exact hlarge
    · apply False.elim
      have hW9 : W = 9 := by omega
      subst W
      have hL : L = 8 := by omega
      subst L
      have hp := hpre
      have hl := hlow
      simp only [List.cons.injEq,and_true] at hp hl
      have hzero := growing_eight_affine_center_zero (columnSum p 8) ha hg
        e he hp.2.2.2 hl.2.2.2.2
      have hd4 : columnSum d 9 4 = 0 := (hjoin 4 (by decide)).symm.trans hzero
      have hlow4 := one_four_six_three_low_four (columnSum d 9) h0 h1 h2 h3
      have hlow5 : carry (columnSum d 9) 5 = 0 := by
        change (columnSum d 9 4+carry (columnSum d 9) 4)/10 = 0
        simp only [hd4,hlow4,Nat.reduceAdd,Nat.reduceDiv]
      change carry (columnSum d 9) 5 = 1 at hhigh4
      omega
  have hclock := canonical_clock_width_upper k W d hcanon
  exact ⟨hW10,by omega,hk,hstrict,p,L,hcanP,ha,by omega,hplus,hg,hnext,hjoin,
    b,c,e,f,hb,hc,he,hf,hec,hef,hpre,hlow,hhigh,hfit8⟩

theorem actual196_nine_fourteen_ten_twelve_deeper_nongrowing_frontier
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 9) (h1 : columnSum d W 1 = 14)
    (h2 : columnSum d W 2 = 10) (h3 : columnSum d W 3 = 12) :
    8 ≤ W ∧ 0 < k ∧ (k-1) < k ∧
      ∃ p : Nat → Nat, ∃ L : Nat,
        Canonical (orbit 196 (k-1)) p L ∧ Admissible L (columnSum p L) ∧ 4 ≤ L ∧
        nextWidth (columnSum p L) L = W ∧
        (∀ i : Nat, i < W → nextColumns (columnSum p L) L i = columnSum d W i) ∧
        ((L = W ∧ carry (columnSum p L) L = 0 ∧
          [columnSum p L 0,columnSum p L 1,columnSum p L 2,columnSum p L 3] = [4,17,4,16] ∧
          [carry (columnSum p L) 0,carry (columnSum p L) 1,
           carry (columnSum p L) 2,carry (columnSum p L) 3,
           carry (columnSum p L) 4] = [0,0,1,0,1] ∧
          [carry (columnSum p L) L,carry (columnSum p L) (L-1),
           carry (columnSum p L) (L-2),carry (columnSum p L) (L-3),
           carry (columnSum p L) (L-4)] = [0,1,0,1,0] ∧
          3 ≤ k ∧ (k-2) < (k-1) ∧ (k-3) < (k-2) ∧
          ∃ q r : Nat → Nat, ∃ M : Nat,
            Canonical (orbit 196 (k-2)) q W ∧ Admissible W (columnSum q W) ∧
            carry (columnSum q W) W = 0 ∧
            (∀ i : Nat, i < W → nextColumns (columnSum q W) W i = columnSum p L i) ∧
            [columnSum q W 0,columnSum q W 1,columnSum q W 2,columnSum q W 3] = [2,8,12,7] ∧
            [carry (columnSum q W) 0,carry (columnSum q W) 1,
           carry (columnSum q W) 2,carry (columnSum q W) 3,
           carry (columnSum q W) 4] = [0,0,0,1,0] ∧
            [carry (columnSum q W) W,carry (columnSum q W) (W-1),
           carry (columnSum q W) (W-2),carry (columnSum q W) (W-3),
           carry (columnSum q W) (W-4)] = [0,0,1,0,1] ∧
            Canonical (orbit 196 (k-3)) r M ∧ Admissible M (columnSum r M) ∧ 4 ≤ M ∧
            nextWidth (columnSum r M) M = W ∧
            (∀ i : Nat, i < W → nextColumns (columnSum r M) M i = columnSum q W i) ∧
            ((M = W ∧ carry (columnSum r M) M = 0 ∧ 9 ≤ M ∧
          [columnSum r M 0,columnSum r M 1,columnSum r M 2,columnSum r M 3] = [1,4,6,3] ∧
          [carry (columnSum r M) 0,carry (columnSum r M) 1,
           carry (columnSum r M) 2,carry (columnSum r M) 3,
           carry (columnSum r M) 4] = [0,0,0,0,0] ∧
          [carry (columnSum r M) M,carry (columnSum r M) (M-1),
           carry (columnSum r M) (M-2),carry (columnSum r M) (M-3),
           carry (columnSum r M) (M-4)] = [0,0,0,0,1] ∧
          10 ≤ M ∧ 16 ≤ k ∧ (k-4) < (k-3) ∧
          ∃ s : Nat → Nat, ∃ N : Nat,
            Canonical (orbit 196 (k-4)) s N ∧ Admissible N (columnSum s N) ∧
            9 ≤ N ∧ N+1 = M ∧ carry (columnSum s N) N = 1 ∧
            nextWidth (columnSum s N) N = M ∧
            (∀ i : Nat, i < M →
              nextColumns (columnSum s N) N i = columnSum r M i) ∧
            ∃ b c e f : Nat, b ≤ 1 ∧ c ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1 ∧ e ≤ c ∧ e ≤ f ∧
              [columnSum s N 0,columnSum s N 1,columnSum s N 2,columnSum s N 3] =
                [10,3+9*b,3+9*c,9*e] ∧
              [carry (columnSum s N) 0,carry (columnSum s N) 1,
               carry (columnSum s N) 2,carry (columnSum s N) 3,
               carry (columnSum s N) 4] = [0,1,b,c,e] ∧
              [carry (columnSum s N) N,carry (columnSum s N) (N-1),
               carry (columnSum s N) (N-2),carry (columnSum s N) (N-3),
               carry (columnSum s N) (N-4)] = [1,b,c,e,f]) ∨
             (M+1 = W ∧ carry (columnSum r M) M = 1 ∧ 7 ≤ M ∧
          ∃ b c e f : Nat, b ≤ 1 ∧ c ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1 ∧
          [columnSum r M 0,columnSum r M 1,columnSum r M 2,columnSum r M 3] = [11,6+9*b,6+9*c,1+9*e] ∧
          [carry (columnSum r M) 0,carry (columnSum r M) 1,
           carry (columnSum r M) 2,carry (columnSum r M) 3,
           carry (columnSum r M) 4] = [0,1,b,c,e] ∧
          [carry (columnSum r M) M,carry (columnSum r M) (M-1),
           carry (columnSum r M) (M-2),carry (columnSum r M) (M-3),
           carry (columnSum r M) (M-4)] = [1,b,c,e,f] ∧
          (M = 7 → e = 1 ∧ f = c) ∧ (M = 8 → f = e)))) ∨
         (L+1 = W ∧ carry (columnSum p L) L = 1 ∧ 7 ≤ L ∧
          ∃ b c e f : Nat, b ≤ 1 ∧ c ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1 ∧
          [columnSum p L 0,columnSum p L 1,columnSum p L 2,columnSum p L 3] = [18,5+9*b,5+9*c,7+9*e] ∧
          [carry (columnSum p L) 0,carry (columnSum p L) 1,
           carry (columnSum p L) 2,carry (columnSum p L) 3,
           carry (columnSum p L) 4] = [0,1,b,c,e] ∧
          [carry (columnSum p L) L,carry (columnSum p L) (L-1),
           carry (columnSum p L) (L-2),carry (columnSum p L) (L-3),
           carry (columnSum p L) (L-4)] = [1,b,c,e,f] ∧
          (L = 7 → e = 1 ∧ f = c) ∧ (L = 8 → f = e))) := by
  obtain ⟨hW8,hk,hstrict,p,L,hcanP,haP,hL4,hnextP,hjoinP,hP⟩ :=
    NineFourteenTenTwelveReturnFrontier.actual196_nine_fourteen_ten_twelve_return_frontier
      k W d hcanon hW h0 h1 h2 h3
  rcases hP with hPNG | hPG
  · rcases hPNG with ⟨hLW,hngP,hpreP,hlowP,hhighP,hk3,hstrictQ,hstrictR,
      q,r,M,hcanQ,haQ,hngQ,hjoinQ,hpreQ,hlowQ,hhighQ,
      hcanR,haR,hM4,hnextR,hjoinR,hR⟩
    refine ⟨hW8,hk,hstrict,p,L,hcanP,haP,hL4,hnextP,hjoinP,Or.inl ?_⟩
    refine ⟨hLW,hngP,hpreP,hlowP,hhighP,hk3,hstrictQ,hstrictR,
      q,r,M,hcanQ,haQ,hngQ,hjoinQ,hpreQ,hlowQ,hhighQ,
      hcanR,haR,hM4,hnextR,hjoinR,?_⟩
    rcases hR with hRNG | hRG
    · rcases hRNG with ⟨hMW,hngR,hM9,hpreR,hlowR,hhighR⟩
      have hr := hpreR
      have hh := hhighR
      simp only [List.cons.injEq,and_true] at hr hh
      obtain ⟨hM10,hclock13,_hpositive,hstrictS,s,N,hcanS,haS,hN9,
          hplusS,hgS,hnextS,hjoinS,b,c,e,f,hb,hc,he,hf,hec,hef,
          hpreS,hlowS,hhighS,_hfit8⟩ :=
        actual196_one_four_six_three_retained_incoming
          (k-3) M r hcanR hM9 hr.1 hr.2.1 hr.2.2.1 hr.2.2.2 hh.2.2.2.2
      have hclock4 : (k-3)-1 = k-4 := by omega
      rw [hclock4] at hcanS hstrictS
      exact Or.inl ⟨hMW,hngR,hM9,hpreR,hlowR,hhighR,hM10,by omega,hstrictS,
        s,N,hcanS,haS,hN9,hplusS,hgS,hnextS,hjoinS,
        b,c,e,f,hb,hc,he,hf,hec,hef,hpreS,hlowS,hhighS⟩
    · exact Or.inr hRG
  · exact ⟨hW8,hk,hstrict,p,L,hcanP,haP,hL4,hnextP,hjoinP,Or.inr hPG⟩

end P196.Actual196NongrowthAdjacency.OneFourSixThreeIncoming

#print axioms P196.Actual196NongrowthAdjacency.OneFourSixThreeIncoming.actual196_one_four_six_three_incoming
#print axioms P196.Actual196NongrowthAdjacency.OneFourSixThreeIncoming.actual196_one_four_six_three_retained_incoming
#print axioms P196.Actual196NongrowthAdjacency.OneFourSixThreeIncoming.actual196_nine_fourteen_ten_twelve_deeper_nongrowing_frontier
