import P196.Foundations.LychrelDigitSums
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction
import P196.Direct196Nongrowth.TwoTenTwelveIncoming

/-!
SOURCE_ONLY_UNCOMPILED. Exact actual fourth-four continuation.
The accepted TwoTenTwelveIncoming cover supplies both first-two-column
incoming alternatives. Thirteen utility declarations are literal donor
reuse from the accepted Task42 source; they receive no new proof credit.
Every new history retains its actual clock, width, canonical witness,
pointwise column join, carry ports and boundary correlations.
-/

namespace P196.Actual196NongrowthAdjacency.TwoTenFifteenFourReturnFrontier

open DecimalDigits FoldedDecimal Lychrel196
open Direct196Nongrowth.TwoTenTwelveIncoming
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

private theorem ng_zero_one_four
    (x a b : Nat) (h : NgCell x 0 1 4 a b) :
    x = 12 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  have haCases : a = 0 ∨ a = 1 := by omega
  rcases haCases with ha0 | ha1
  · omega
  · refine ⟨?_,ha1,?_⟩ <;> omega

private theorem two_ten_fifteen_growing_third_scalar
    (x a b c : Nat) (_hx : x ≤ 18)
    (ha : a ≤ 1) (hb : b ≤ 1) (_hc : c ≤ 1)
    (_hback : b = (x+c)/10)
    (_hemit : 15 = (x+a)%10+(8+9*a+b)%10) :
    x = 7+9*b := by
  have haCases : a = 0 ∨ a = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases haCases with rfl | rfl <;>
    rcases hbCases with rfl | rfl <;> omega

private theorem one_five_seven_growing_third_scalar
    (x a b c : Nat) (_hx : x ≤ 18)
    (ha : a ≤ 1) (hb : b ≤ 1) (_hc : c ≤ 1)
    (_hback : b = (x+c)/10)
    (_hemit : 7 = (x+a)%10+(4+9*a+b)%10) :
    x = 3+9*b := by
  have haCases : a = 0 ∨ a = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases haCases with rfl | rfl <;>
    rcases hbCases with rfl | rfl <;> omega

private theorem one_five_seven_twelve_growing_fourth_scalar
    (x b c t : Nat) (_hx : x ≤ 18)
    (hb : b ≤ 1) (hc : c ≤ 1) (_ht : t ≤ 1)
    (_hback : c = (x+t)/10)
    (_hemit : 12 = (x+b)%10+(3+9*b+c)%10) :
    x = 9+9*c ∧ b ≤ c ∧ t ≤ c := by
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases hbCases with rfl | rfl <;>
    rcases hcCases with rfl | rfl <;>
    (refine ⟨?_,?_,?_⟩ <;> omega)

private theorem two_ten_fifteen_four_nongrowing_profile
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 2) (h1 : nextColumns p L 1 = 10)
    (h2 : nextColumns p L 2 = 15) (h3 : nextColumns p L 3 = 4) :
    carry p L = 0 ∧ nextWidth p L = L ∧
    p 0 = 1 ∧ p 1 = 5 ∧ p 2 = 7 ∧ p 3 = 12 ∧
    carry p 0 = 0 ∧ carry p 1 = 0 ∧ carry p 2 = 0 ∧
    carry p 3 = 0 ∧ carry p 4 = 1 ∧
    carry p (L-1) = 0 ∧ carry p (L-2) = 0 ∧
    carry p (L-3) = 1 ∧ carry p (L-4) = 0 := by
  have hcover := two_ten_twelve_incoming_cover p L ha (by omega) h0 (Or.inl h1)
  rcases hcover.2.2.2.2 with hngPorts | hgPorts
  · rcases hngPorts with ⟨hng,hwidth,hp0,hl1,hl2,hh1,hh2,hsecond⟩
    have hp1 : p 1 = 5 := by
      rcases hsecond with h5 | h6
      · exact h5.1
      · have hbad := h6.2
        omega
    obtain ⟨hp2,hl3,hh3⟩ := ng_zero_zero _ 15 _ _
      (ng_cell p L 2 0 0 15 ha (by omega) hng hl2 hh2 h2)
    have hp2' : p 2 = 7 := by
      simpa only [Nat.reduceDiv] using hp2
    have hh3' : carry p (L-3) = 1 := by
      simpa only [Nat.reduceAdd,Nat.reduceMod] using hh3
    obtain ⟨hp3,hl4,hh4⟩ := ng_zero_one_four _ _ _
      (ng_cell p L 3 0 1 4 ha (by omega) hng hl3 hh3' h3)
    exact ⟨hng,hwidth,hp0,hp1,hp2',hp3,rfl,hl1,hl2,hl3,hl4,hh1,hh2,hh3',hh4⟩
  · exfalso
    rcases hgPorts with ⟨hg,_hwidth,_hp0,_hl1,_hbb,hsecond⟩
    let a := carry p (L-1)
    let b := carry p (L-2)
    let c := carry p (L-3)
    have hab : a ≤ 1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
    have hbb : b ≤ 1 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
    have hcb : c ≤ 1 := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
    have hsource : p 1 = 8+9*a ∧ carry p 2 = a := by
      rcases hsecond with ⟨hp1,hl2,hh1,_h10⟩ | ⟨hp1,hl2,hh1,_h10⟩
      · change p 1 = 8+9*carry p (L-1) ∧ carry p 2 = carry p (L-1)
        exact ⟨by simpa only [hh1,Nat.mul_zero,Nat.add_zero] using hp1,
          hl2.trans hh1.symm⟩
      · change p 1 = 8+9*carry p (L-1) ∧ carry p 2 = carry p (L-1)
        exact ⟨by simpa only [hh1,Nat.mul_one,Nat.reduceAdd] using hp1,
          hl2.trans hh1.symm⟩
    have hback2 := high_transition p L 2 ha (by omega)
    change b = (p 2+c)/10 at hback2
    have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
    change nextColumns p L 2 = (p 2+carry p 2)%10+(p 1+b)%10 at he2
    rw [h2,hsource.1,hsource.2] at he2
    have hp2 := two_ten_fifteen_growing_third_scalar (p 2) a b c
      (ha.2.2.1 2 (by omega)) hab hbb hcb hback2 he2
    have he3 := growing_emission p L 3 ha (by decide) (by omega) hg
    change nextColumns p L 3 = (p 3+carry p 3)%10+(p 2+c)%10 at he3
    rw [h3,hp2] at he3
    have hreflect : 6 ≤ (7+9*b+c)%10 := by
      have hbCases : b = 0 ∨ b = 1 := by omega
      rcases hbCases with hb0 | hb1
      · rw [hb0]
        omega
      · rw [hb1]
        omega
    omega

private theorem one_five_seven_twelve_growing_profile
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 1) (h1 : nextColumns p L 1 = 5)
    (h2 : nextColumns p L 2 = 7) (h3 : nextColumns p L 3 = 12) :
    ∃ a b c t : Nat, a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ t ≤ 1 ∧
      carry p L = 1 ∧ nextWidth p L = L+1 ∧ 7 ≤ L ∧
      [p 0,p 1,p 2,p 3] = [10,4+9*a,3+9*b,9+9*c] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,1,a,b,c] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] =
        [1,a,b,c,t] ∧
      b ≤ c ∧ t ≤ c ∧ (L = 7 → c = 1 ∧ t = b) ∧ (L = 8 → c = t) := by
  have hbL := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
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
  let t := carry p (L-4)
  have hab : a ≤ 1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hbb : b ≤ 1 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hcb : c ≤ 1 := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have htb : t ≤ 1 := carry_bounded p L ha.2.2.1 (L-4) (Nat.sub_le L 4)
  have hback1 := high_transition p L 1 ha (by omega)
  change a = (p 1+b)/10 at hback1
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 = (p 1+carry p 1)%10+(p 0+a)%10 at he1
  rw [h1,hp0,hl1] at he1
  have hp1 := one_five_second_scalar (p 1) a b
    (ha.2.2.1 1 (by omega)) hab hbb hback1 he1
  have hl2 : carry p 2 = a := by
    change (p 1+carry p 1)/10 = a
    rw [hp1,hl1]
    omega
  have hback2 := high_transition p L 2 ha (by omega)
  change b = (p 2+c)/10 at hback2
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 = (p 2+carry p 2)%10+(p 1+b)%10 at he2
  rw [h2,hp1,hl2] at he2
  have hp2 := one_five_seven_growing_third_scalar (p 2) a b c
    (ha.2.2.1 2 (by omega)) hab hbb hcb hback2 he2
  have hl3 : carry p 3 = b := by
    change (p 2+carry p 2)/10 = b
    rw [hp2,hl2]
    omega
  have hback3 := high_transition p L 3 ha (by omega)
  change c = (p 3+t)/10 at hback3
  have he3 := growing_emission p L 3 ha (by decide) (by omega) hg
  change nextColumns p L 3 = (p 3+carry p 3)%10+(p 2+c)%10 at he3
  rw [h3,hp2,hl3] at he3
  obtain ⟨hp3,hbc,htc⟩ := one_five_seven_twelve_growing_fourth_scalar (p 3) b c t
    (ha.2.2.1 3 (by omega)) hbb hcb htb hback3 he3
  have hl4 : carry p 4 = c := by
    change (p 3+carry p 3)/10 = c
    rw [hp3,hl3]
    omega
  have hnot4 : L ≠ 4 := by
    intro h4
    have hs := ha.2.2.2.1 0 (by omega)
    have hs03 : p 0 = p 3 := by
      simpa only [h4,Nat.reduceSub] using hs
    omega
  have hnot5 : L ≠ 5 := by
    intro h5
    have hs := ha.2.2.2.1 1 (by omega)
    have hs13 : p 1 = p 3 := by
      simpa only [h5,Nat.reduceSub] using hs
    omega
  have hnot6 : L ≠ 6 := by
    intro h6
    have hs := ha.2.2.2.1 2 (by omega)
    have hs23 : p 2 = p 3 := by
      simpa only [h6,Nat.reduceSub] using hs
    omega
  have hL7 : 7 ≤ L := by omega
  have h7 : L = 7 → c = 1 ∧ t = b := by
    intro hL7eq
    have hcentral := ha.2.2.2.2 3 (by omega) (by omega)
    rw [hp3] at hcentral
    have hh4 : carry p (L-4) = t := rfl
    have hc3 : carry p 3 = t := by
      simpa only [hL7eq,Nat.reduceSub] using hh4
    exact ⟨by omega,hc3.symm.trans hl3⟩
  have h8 : L = 8 → c = t := by
    intro hL8
    have hh4 : carry p (L-4) = t := rfl
    have hc4 : carry p 4 = t := by
      simpa only [hL8,Nat.reduceSub] using hh4
    exact hl4.symm.trans hc4
  have hng : carry p L ≠ 0 := by omega
  have hwidth : nextWidth p L = L+1 := by
    simp only [nextWidth,if_neg hng]
  have hl0 : carry p 0 = 0 := rfl
  refine ⟨a,b,c,t,hab,hbb,hcb,htb,hg,hwidth,hL7,?_,?_,?_,hbc,htc,h7,h8⟩
  · simp only [hp0,hp1,hp2,hp3]
  · simp only [hl0,hl1,hl2,hl3,hl4]
  · simp only [hg,a,b,c,t]

/-- The actual fourth-four row has the same-width nongrowing predecessor. -/
theorem actual196_two_ten_fifteen_four_incoming
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 2) (h1 : columnSum d W 1 = 10)
    (h2 : columnSum d W 2 = 15) (h3 : columnSum d W 3 = 4) :
    0 < k ∧ ∃ p : Nat → Nat,
      Canonical (orbit 196 (k-1)) p W ∧
      Admissible W (columnSum p W) ∧ k-1 < k ∧
      carry (columnSum p W) W = 0 ∧ nextWidth (columnSum p W) W = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum p W) W i = columnSum d W i) ∧
      columnSum p W 0 = 1 ∧ columnSum p W 1 = 5 ∧
      columnSum p W 2 = 7 ∧ columnSum p W 3 = 12 ∧
      carry (columnSum p W) 0 = 0 ∧ carry (columnSum p W) 1 = 0 ∧
      carry (columnSum p W) 2 = 0 ∧ carry (columnSum p W) 3 = 0 ∧
      carry (columnSum p W) 4 = 1 ∧
      carry (columnSum p W) (W-1) = 0 ∧ carry (columnSum p W) (W-2) = 0 ∧
      carry (columnSum p W) (W-3) = 1 ∧ carry (columnSum p W) (W-4) = 0 := by
  have hk := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hp,ha,hL,hnext,hjoin⟩ := actual_predecessor k W d hk hcanon hW
  obtain ⟨hng,hwidth,hp0,hp1,hp2,hp3,hl0,hl1,hl2,hl3,hl4,hh1,hh2,hh3,hh4⟩ :=
    two_ten_fifteen_four_nongrowing_profile (columnSum p L) L ha hL
      ((hjoin 0 (by omega)).trans h0) ((hjoin 1 (by omega)).trans h1)
      ((hjoin 2 (by omega)).trans h2) ((hjoin 3 (by omega)).trans h3)
  have hLW : L = W := hwidth.symm.trans hnext
  subst L
  exact ⟨hk,p,hp,ha,by omega,hng,hwidth,hjoin,hp0,hp1,hp2,hp3,
    hl0,hl1,hl2,hl3,hl4,hh1,hh2,hh3,hh4⟩

/-- The same actual predecessor retains the fourth-nine wrap and short-width guards. -/
theorem actual196_one_five_seven_twelve_incoming
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 1) (h1 : columnSum d W 1 = 5)
    (h2 : columnSum d W 2 = 7) (h3 : columnSum d W 3 = 12) :
    8 ≤ W ∧ 0 < k ∧ k-1 < k ∧
      ∃ p : Nat → Nat, ∃ L a b c t : Nat,
        Canonical (orbit 196 (k-1)) p L ∧ Admissible L (columnSum p L) ∧
        7 ≤ L ∧ L+1 = W ∧ nextWidth (columnSum p L) L = W ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum p L) L i = columnSum d W i) ∧
        a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ t ≤ 1 ∧ carry (columnSum p L) L = 1 ∧
        [columnSum p L 0,columnSum p L 1,columnSum p L 2,columnSum p L 3] =
          [10,4+9*a,3+9*b,9+9*c] ∧
        [carry (columnSum p L) 0,carry (columnSum p L) 1,carry (columnSum p L) 2,
         carry (columnSum p L) 3,carry (columnSum p L) 4] = [0,1,a,b,c] ∧
        [carry (columnSum p L) L,carry (columnSum p L) (L-1),
         carry (columnSum p L) (L-2),carry (columnSum p L) (L-3),
         carry (columnSum p L) (L-4)] = [1,a,b,c,t] ∧
        b ≤ c ∧ t ≤ c ∧ (L = 7 → c = 1 ∧ t = b) ∧ (L = 8 → c = t) := by
  have hk := actual_positive_clock k W d hcanon hW
  have hstrict : k-1 < k := by omega
  obtain ⟨p,L,hp,ha,hL,hnext,hjoin⟩ := actual_predecessor k W d hk hcanon hW
  obtain ⟨a,b,c,t,hab,hbb,hcb,htb,hg,hwidth,hL7,hpre,hlow,hhigh,hbc,htc,h7,h8⟩ :=
    one_five_seven_twelve_growing_profile (columnSum p L) L ha hL
      ((hjoin 0 (by omega)).trans h0) ((hjoin 1 (by omega)).trans h1)
      ((hjoin 2 (by omega)).trans h2) ((hjoin 3 (by omega)).trans h3)
  have hplus : L+1 = W := hwidth.symm.trans hnext
  have hW8 : 8 ≤ W := by
    have hb : 8 ≤ L+1 := Nat.add_le_add_right hL7 1
    exact hplus ▸ hb
  exact ⟨hW8,hk,hstrict,p,L,a,b,c,t,hp,ha,hL7,hplus,hnext,hjoin,
    hab,hbb,hcb,htb,hg,hpre,hlow,hhigh,hbc,htc,h7,h8⟩

private theorem same_predecessor_clock_minimum
    (k W : Nat) (hW : 8 ≤ W) (hbound : 2*W ≤ (k-1)+7) :
    10 ≤ k := by
  omega

/-- Both rows are actual predecessors of the given row, with their complete joined history. -/
theorem actual196_two_ten_fifteen_four_return_frontier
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
        b ≤ c ∧ t ≤ c ∧ (L = 7 → c = 1 ∧ t = b) ∧ (L = 8 → c = t) := by
  obtain ⟨_hk,p,hcanP,haP,hstrictP,hngP,hnextP,hjoinP,
      hp0,hp1,hp2,hp3,hl0,hl1,hl2,hl3,hl4,hh1,hh2,hh3,hh4⟩ :=
    actual196_two_ten_fifteen_four_incoming k W d hcanon hW h0 h1 h2 h3
  obtain ⟨hW8,_hkp,hstrictQ,q,L,a,b,c,t,hcanQ,haQ,hL7,hplus,hnextQ,hjoinQ,
      hab,hbb,hcb,htb,hgQ,hpreQ,hlowQ,hhighQ,hbc,htc,h7,h8⟩ :=
    actual196_one_five_seven_twelve_incoming (k-1) W p hcanP hW hp0 hp1 hp2 hp3
  have hbound := canonical_clock_width_upper (k-1) W p hcanP
  have hk10 := same_predecessor_clock_minimum k W hW8 hbound
  refine ⟨hk10,hW8,p,q,L,a,b,c,t,hcanP,haP,hstrictP,hngP,hnextP,hjoinP,
    ?_,?_,?_,hcanQ,haQ,hstrictQ,hL7,hplus,hnextQ,hjoinQ,
    hab,hbb,hcb,htb,hgQ,hpreQ,hlowQ,hhighQ,hbc,htc,h7,h8⟩
  · simp only [hp0,hp1,hp2,hp3]
  · simp only [hl0,hl1,hl2,hl3,hl4]
  · simp only [hngP,hh1,hh2,hh3,hh4]

end P196.Actual196NongrowthAdjacency.TwoTenFifteenFourReturnFrontier

#print axioms P196.Actual196NongrowthAdjacency.TwoTenFifteenFourReturnFrontier.actual196_two_ten_fifteen_four_incoming
#print axioms P196.Actual196NongrowthAdjacency.TwoTenFifteenFourReturnFrontier.actual196_one_five_seven_twelve_incoming
#print axioms P196.Actual196NongrowthAdjacency.TwoTenFifteenFourReturnFrontier.actual196_two_ten_fifteen_four_return_frontier
