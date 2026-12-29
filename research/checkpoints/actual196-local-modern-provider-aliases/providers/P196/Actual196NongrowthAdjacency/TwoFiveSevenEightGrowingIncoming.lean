import P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal

/-! SOURCE_ONLY_UNCOMPILED. Actual folded prefix [2,5,7+t], t at most one,
forces a growing incoming edge. Its nongrowing inverse [1,2,13+t]
contradicts the accepted actual outer-one bound on the SAME predecessor.
The full growing source, clock, width, join, carries and boundary cases
are retained. No M194 or M195 theorem is an import dependency. -/

namespace P196.Actual196NongrowthAdjacency.TwoFiveSevenEightGrowingIncoming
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



private theorem growing_two_five_second_scalar
    (x a b : Nat) (_hx : x ≤ 18) (ha : a ≤ 1) (_hb : b ≤ 1)
    (_hback : a = (x+b)/10)
    (_hemit : 5 = (x+1)%10+(11+a)%10) :
    x = 3+9*a := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  rcases ha01 with rfl | rfl <;> omega

private theorem ng_zero_one_seven_eight
    (x t a b : Nat) (ht : t ≤ 1) (hn : NgCell x 0 1 (7+t) a b) :
    x = 13+t ∧ a = 1 ∧ b = 1-t := by
  rcases hn with ⟨hx,ha,hb,hl,hh,he⟩
  have ht01 : t = 0 ∨ t = 1 := by omega
  rcases ht01 with rfl | rfl <;> refine ⟨?_,?_,?_⟩ <;> omega

private theorem growing_two_five_seven_eight_third
    (x t a b c : Nat) (_hx : x ≤ 18)
    (ht : t ≤ 1) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (_hq : b = (x+c)/10)
    (_he : 7+t = (x+a)%10+(3+9*a+b)%10) :
    x = 4+t+9*b ∧ (x+a)/10 = b := by
  have ht01 : t = 0 ∨ t = 1 := by omega
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  have hc01 : c = 0 ∨ c = 1 := by omega
  rcases ht01 with rfl | rfl <;>
    rcases ha01 with rfl | rfl <;>
      rcases hb01 with rfl | rfl <;>
        rcases hc01 with rfl | rfl <;> constructor <;> omega

private theorem delayed_fourth_residue
    (t b c : Nat) (ht : t ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    (4+t+9*b+c)%10 = 4+t-b+c := by
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases hb01 with rfl | rfl <;> omega

private theorem low_second_carry_scalar
    (a : Nat) (ha : a ≤ 1) : (3+9*a+1)/10 = a := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  rcases ha01 with rfl | rfl <;> rfl

private theorem width_four_profile_impossible_scalar
    (t a b : Nat) (ht : t ≤ 1) (ha : a ≤ 1) (hb : b ≤ 1)
    (he : 3+9*a = 4+t+9*b) : False := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl <;> omega

private theorem width_five_emission_scalar
    (t a : Nat) (ht : t ≤ 1) (ha : a ≤ 1) :
    (3+9*a+t)%10+(4+t+9*t+a)%10 = 7+t := by
  have ht01 : t = 0 ∨ t = 1 := by omega
  have ha01 : a = 0 ∨ a = 1 := by omega
  rcases ht01 with rfl | rfl <;> rcases ha01 with rfl | rfl <;> rfl

private theorem width_six_emission_scalar
    (t b : Nat) (ht : t ≤ 1) (hb : b ≤ 1) :
    (4+t+9*b+b)%10+(4+t+9*b+b)%10 = 8+2*t := by
  have ht01 : t = 0 ∨ t = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases ht01 with rfl | rfl <;> rcases hb01 with rfl | rfl <;> rfl

private theorem growing_two_five_seven_eight_profile
    (p : Nat → Nat) (L t : Nat) (ha : Admissible L p)
    (hL : 4 ≤ L) (ht : t ≤ 1) (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 2) (h1 : nextColumns p L 1 = 5)
    (h2 : nextColumns p L 2 = 7+t) :
    5 ≤ L ∧ ∃ a b c : Nat,
      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧
      a = carry p (L-1) ∧ b = carry p (L-2) ∧ c = carry p (L-3) ∧
      [p 0,p 1,p 2] = [11,3+9*a,4+t+9*b] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3] = [0,1,a,b] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] = [1,a,b,c] ∧
      4+t-b+c ≤ nextColumns p L 3 ∧ nextColumns p L 3 ≤ 13+t-b+c ∧
      (L = 5 → b = t ∧ c = a ∧ nextColumns p L 3 = 7+t) ∧
      (L = 6 → c = b ∧ nextColumns p L 3 = 8+2*t) := by
  obtain ⟨_hx,_hl,_hh,_he,_ht⟩ := growing_head p L 2 ha hg h0
  have hp0 : p 0 = 11 := by omega
  have hl1 : carry p 1 = 1 := by omega
  let a := carry p (L-1)
  let b := carry p (L-2)
  let c := carry p (L-3)
  have hab : a ≤ 1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hbb : b ≤ 1 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hcb : c ≤ 1 := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have ht1 : a = (p 1+b)/10 := by
    simpa only [a,b] using (high_transition p L 1 ha (by omega))
  have he1 : 5 = (p 1+1)%10+(11+a)%10 := by
    simpa only [Nat.reduceSub,h1,hp0,hl1,a] using
      (growing_emission p L 1 ha (by omega) (by omega) hg)
  have hp1 := growing_two_five_second_scalar (p 1) a b
    (ha.2.2.1 1 (by omega)) hab hbb ht1 he1
  have hl2 : carry p 2 = a := by
    change (p 1+carry p 1)/10 = a
    rw [hl1,hp1]
    exact low_second_carry_scalar a hab
  have ht2 : b = (p 2+c)/10 := by
    simpa only [b,c,Nat.reduceAdd] using (high_transition p L 2 ha (by omega))
  have he2 : 7+t = (p 2+a)%10+(3+9*a+b)%10 := by
    simpa only [Nat.reduceSub,h2,hp1,hl2,b] using
      (growing_emission p L 2 ha (by omega) (by omega) hg)
  obtain ⟨hp2,hl3raw⟩ := growing_two_five_seven_eight_third
    (p 2) t a b c (ha.2.2.1 2 (by omega)) ht hab hbb hcb ht2 he2
  have hl3 : carry p 3 = b := by
    change (p 2+carry p 2)/10 = b
    rw [hl2]
    exact hl3raw
  have he3 : nextColumns p L 3 = (p 3+b)%10+(4+t+9*b+c)%10 := by
    simpa only [Nat.reduceSub,hl3,hp2,c] using
      (growing_emission p L 3 ha (by omega) (by omega) hg)
  have hres := delayed_fourth_residue t b c ht hbb hcb
  have hmod := Nat.mod_lt (p 3+b) (by decide : 0 < 10)
  have hmin : 4+t-b+c ≤ nextColumns p L 3 := by omega
  have hmax : nextColumns p L 3 ≤ 13+t-b+c := by omega
  have hL5 : 5 ≤ L := by
    by_cases hgood : 5 ≤ L
    · exact hgood
    · have h4 : L = 4 := by omega
      have hs := ha.2.2.2.1 1 (by omega)
      have heq : p 1 = p 2 := by simpa only [h4,Nat.reduceSub] using hs
      rw [hp1,hp2] at heq
      exact (width_four_profile_impossible_scalar t a b ht hab hbb heq).elim
  have hcase5 : L = 5 → b = t ∧ c = a ∧ nextColumns p L 3 = 7+t := by
    intro h5
    have hm := ha.2.2.2.2 2 (by omega) (by omega)
    rw [hp2] at hm
    have hbt : b = t := by omega
    have hca : c = a := by
      change carry p (L-3) = a
      simpa only [h5,Nat.reduceSub] using hl2
    have hs := ha.2.2.2.1 1 (by omega)
    have heq : p 1 = p 3 := by simpa only [h5,Nat.reduceSub] using hs
    have hp3 : p 3 = 3+9*a := heq.symm.trans hp1
    refine ⟨hbt,hca,?_⟩
    calc
      nextColumns p L 3 = (3+9*a+t)%10+(4+t+9*t+a)%10 := by
        simpa only [hp3,hbt,hca] using he3
      _ = 7+t := width_five_emission_scalar t a ht hab
  have hcase6 : L = 6 → c = b ∧ nextColumns p L 3 = 8+2*t := by
    intro h6
    have hcb' : c = b := by
      change carry p (L-3) = b
      simpa only [h6,Nat.reduceSub] using hl3
    have hs := ha.2.2.2.1 2 (by omega)
    have heq : p 2 = p 3 := by simpa only [h6,Nat.reduceSub] using hs
    have hp3 : p 3 = 4+t+9*b := heq.symm.trans hp2
    refine ⟨hcb',?_⟩
    calc
      nextColumns p L 3 = (4+t+9*b+b)%10+(4+t+9*b+b)%10 := by
        simpa only [hp3,hcb'] using he3
      _ = 8+2*t := width_six_emission_scalar t b ht hbb
  refine ⟨hL5,a,b,c,hab,hbb,hcb,rfl,rfl,rfl,?_,?_,?_,
    hmin,hmax,hcase5,hcase6⟩
  · simp only [hp0,hp1,hp2]
  · change [0,carry p 1,carry p 2,carry p 3] = [0,1,a,b]
    rw [hl1,hl2,hl3]
  · change [carry p L,a,b,c] = [1,a,b,c]
    rw [hg]


theorem actual196_two_five_seven_eight_growing_incoming
    (k W : Nat) (d : Nat → Nat) (t : Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W) (ht : t ≤ 1)
    (h0 : columnSum d W 0 = 2) (h1 : columnSum d W 1 = 5)
    (h2 : columnSum d W 2 = 7+t) :
    k-1 < k ∧ 6 ≤ W ∧ 5 ≤ k ∧ ∃ p : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) p L ∧
      Admissible L (columnSum p L) ∧ 5 ≤ L ∧
      carry (columnSum p L) L = 1 ∧ L+1 = W ∧ L = W-1 ∧ L < W ∧
      nextWidth (columnSum p L) L = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum p L) L i = columnSum d W i) ∧
      ∃ a b c : Nat,
        a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧
        a = carry (columnSum p L) (L-1) ∧
        b = carry (columnSum p L) (L-2) ∧
        c = carry (columnSum p L) (L-3) ∧
        [columnSum p L 0,columnSum p L 1,columnSum p L 2] =
          [11,3+9*a,4+t+9*b] ∧
        [carry (columnSum p L) 0,carry (columnSum p L) 1,
         carry (columnSum p L) 2,carry (columnSum p L) 3] = [0,1,a,b] ∧
        [carry (columnSum p L) L,carry (columnSum p L) (L-1),
         carry (columnSum p L) (L-2),carry (columnSum p L) (L-3)] = [1,a,b,c] ∧
        4+t-b+c ≤ columnSum d W 3 ∧ columnSum d W 3 ≤ 13+t-b+c ∧
        (L = 5 → b = t ∧ c = a ∧ columnSum d W 3 = 7+t) ∧
        (L = 6 → c = b ∧ columnSum d W 3 = 8+2*t) := by
  have hkpos := actual_positive_clock k W d hcanon hW
  have hclock := canonical_clock_width_upper k W d hcanon
  obtain ⟨p,L,hp,hpa,hL,hpnext,hpjoin⟩ :=
    actual_predecessor k W d hkpos hcanon hW
  have ep0 := (hpjoin 0 (by omega)).trans h0
  have ep1 := (hpjoin 1 (by omega)).trans h1
  have ep2 := (hpjoin 2 (by omega)).trans h2
  by_cases hpng : carry (columnSum p L) L = 0
  · exfalso
    have hn0 := ng_cell (columnSum p L) L 0 0 0 2 hpa (by omega)
      hpng rfl (by simpa only [Nat.sub_zero] using hpng) ep0
    obtain ⟨hp0raw,hl1,hh1raw⟩ := ng_zero_zero
      (columnSum p L 0) 2
      (carry (columnSum p L) 1) (carry (columnSum p L) (L-1)) hn0
    have hp0 : columnSum p L 0 = 1 := by omega
    have hh1 : carry (columnSum p L) (L-1) = 0 := by omega
    have hn1 := ng_cell (columnSum p L) L 1 0 0 5 hpa (by omega)
      hpng hl1 hh1 ep1
    obtain ⟨hp1raw,hl2,hh2raw⟩ := ng_zero_zero
      (columnSum p L 1) 5
      (carry (columnSum p L) 2) (carry (columnSum p L) (L-2)) hn1
    have hp1 : columnSum p L 1 = 2 := by omega
    have hh2 : carry (columnSum p L) (L-2) = 1 := by omega
    have hn2 := ng_cell (columnSum p L) L 2 0 1 (7+t) hpa (by omega)
      hpng hl2 hh2 ep2
    obtain ⟨hp2,_hl3,_hh3⟩ := ng_zero_one_seven_eight
      (columnSum p L 2) t
      (carry (columnSum p L) 3) (carry (columnSum p L) (L-3)) ht hn2
    have htail := Actual196OuterOneGlobal.actual196_outer_one_tail
      (k-1) p L hp hp0
    have hpositive : 0 < columnSum p L 1 := by omega
    have hupper := (htail.2.2.2 hpositive).2
    omega
  · have hb := carry_bounded (columnSum p L) L hpa.2.2.1 L (Nat.le_refl L)
    have hpg : carry (columnSum p L) L = 1 := by omega
    have hLW : L+1 = W := by
      simpa only [nextWidth,if_neg hpng] using hpnext
    obtain ⟨hL5,a,b,c,hab,hbb,hcb,hae,hbe,hce,hcols,hlow,hhigh,
        hmin,hmax,hcase5,hcase6⟩ :=
      growing_two_five_seven_eight_profile (columnSum p L) L t hpa hL ht hpg
        ep0 ep1 ep2
    have hW6 : 6 ≤ W := by omega
    have hk5 : 5 ≤ k := by omega
    have hmin' : 4+t-b+c ≤ columnSum d W 3 := by
      rw [← hpjoin 3 (by omega)]
      exact hmin
    have hmax' : columnSum d W 3 ≤ 13+t-b+c := by
      rw [← hpjoin 3 (by omega)]
      exact hmax
    have hcase5' : L = 5 → b = t ∧ c = a ∧ columnSum d W 3 = 7+t := by
      intro h5
      rw [← hpjoin 3 (by omega)]
      exact hcase5 h5
    have hcase6' : L = 6 → c = b ∧ columnSum d W 3 = 8+2*t := by
      intro h6
      rw [← hpjoin 3 (by omega)]
      exact hcase6 h6
    exact ⟨by omega,hW6,hk5,p,L,hp,hpa,hL5,hpg,hLW,by omega,by omega,
      hpnext,hpjoin,a,b,c,hab,hbb,hcb,hae,hbe,hce,hcols,hlow,hhigh,
      hmin',hmax',hcase5',hcase6'⟩

#print axioms P196.Actual196NongrowthAdjacency.TwoFiveSevenEightGrowingIncoming.actual196_two_five_seven_eight_growing_incoming

end P196.Actual196NongrowthAdjacency.TwoFiveSevenEightGrowingIncoming
