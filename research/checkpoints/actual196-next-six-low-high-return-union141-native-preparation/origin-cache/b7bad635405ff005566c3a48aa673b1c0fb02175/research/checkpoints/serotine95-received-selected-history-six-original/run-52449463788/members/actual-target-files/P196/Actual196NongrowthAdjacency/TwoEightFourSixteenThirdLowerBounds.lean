import P196.Foundations.LychrelDigitSums
import P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal

/-!
SOURCE_ONLY_UNCOMPILED. General actual third-column lower bounds for prefixes
[2,8] and [4,16]. Each proof keeps the original canonical predecessor and the
full pointwise next-column join. The accepted outer-one tail restriction is
used on that SAME predecessor; no independent predecessor is substituted.
No new scalar census, actual occurrence or complete decimal196 conclusion is
asserted. These sources remain outside the frozen six-module native scope.
-/

namespace P196.Actual196NongrowthAdjacency.TwoEightFourSixteenThirdLowerBounds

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


private theorem growing_two_second
    (x u v : Nat) (_hx : x ≤ 18) (hu : u ≤ 1) (hv : v ≤ 1)
    (_hq : u = (x+v)/10)
    (_he : 8 = (x+1)%10+(11+u)%10) :
    x = 6+9*u ∧ (x+1)/10 = u := by
  have hu01 : u = 0 ∨ u = 1 := by omega
  have hv01 : v = 0 ∨ v = 1 := by omega
  rcases hu01 with rfl | rfl <;>
    rcases hv01 with rfl | rfl <;> constructor <;> omega

private theorem nongrowing_even_two_column_prefix
    (p : Nat → Nat) (L y0 y1 : Nat) (ha : Admissible L p)
    (hL : 3 ≤ L) (hng : carry p L = 0)
    (hy0 : y0 % 2 = 0) (hy1 : y1 % 2 = 0)
    (h0 : nextColumns p L 0 = y0) (h1 : nextColumns p L 1 = y1) :
    p 0 = y0/2 ∧ p 1 = y1/2 ∧ p 2 = nextColumns p L 2 / 2 := by
  have hz : carry p 0 = 0 := rfl
  have c0 := ng_cell p L 0 0 0 y0 ha (by omega) hng hz
    (by simpa only [Nat.sub_zero] using hng) h0
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero (p 0) y0 _ _ c0
  have hh1z : carry p (L-1) = 0 := hh1.trans hy0
  have c1 := ng_cell p L 1 0 0 y1 ha (by omega) hng hl1 hh1z h1
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_zero (p 1) y1 _ _ c1
  have hh2z : carry p (L-2) = 0 := hh2.trans hy1
  have c2 := ng_cell p L 2 0 0 (nextColumns p L 2) ha (by omega)
    hng hl2 hh2z rfl
  obtain ⟨hp2,_hl3,_hh3⟩ := ng_zero_zero (p 2) (nextColumns p L 2) _ _ c2
  exact ⟨hp0,hp1,hp2⟩

private theorem four_sixteen_forces_nongrowing
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 2 ≤ L)
    (h0 : nextColumns p L 0 = 4) (h1 : nextColumns p L 1 = 16) :
    carry p L = 0 := by
  by_cases hng : carry p L = 0
  · exact hng
  · have hbit := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    have hhead := growing_head p L 4 ha hg h0
    rcases hhead with ⟨_hp0,_hl1,hh1,_he0,_ht0⟩
    have hp0 : p 0 = 13 := by omega
    have hl1 : carry p 1 = 1 := by omega
    have he1 : 16 = (p 1+1)%10+(13+carry p (L-1))%10 := by
      simpa only [Nat.reduceSub,h1,hp0,hl1] using
        (growing_emission p L 1 ha (by omega) (by omega) hg)
    have hmod := Nat.mod_lt (p 1+1) (by decide : 0 < 10)
    have hh01 : carry p (L-1) = 0 ∨ carry p (L-1) = 1 := by omega
    rcases hh01 with hh0 | hh1'
    · rw [hh0] at he1
      omega
    · rw [hh1'] at he1
      omega

private theorem growing_two_eight_third_remainder_ge_five
    (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    5 ≤ (6+9*a+b)%10 := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl <;> decide

private theorem two_eight_growing_third_ge_five
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 3 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 2) (h1 : nextColumns p L 1 = 8) :
    5 ≤ nextColumns p L 2 := by
  have hhead := growing_head p L 2 ha hg h0
  rcases hhead with ⟨_hp0,_hl1,_hh1,_he0,_ht0⟩
  have hp0 : p 0 = 11 := by omega
  have hl1 : carry p 1 = 1 := by omega
  let a := carry p (L-1)
  let b := carry p (L-2)
  have hab : a ≤ 1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hbb : b ≤ 1 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have ht1 : a = (p 1+b)/10 := by
    simpa only [a,b] using (high_transition p L 1 ha (by omega))
  have he1 : 8 = (p 1+1)%10+(11+a)%10 := by
    simpa only [Nat.reduceSub,h1,hp0,hl1] using
      (growing_emission p L 1 ha (by omega) (by omega) hg)
  obtain ⟨hp1,hl2raw⟩ := growing_two_second (p 1) a b
    (ha.2.2.1 1 (by omega)) hab hbb ht1 he1
  have hl2 : carry p 2 = a := by
    change (p 1+carry p 1)/10 = a
    rw [hl1]
    exact hl2raw
  have he2 : nextColumns p L 2 = (p 2+a)%10+(6+9*a+b)%10 := by
    simpa only [Nat.reduceSub,hp1,hl2] using
      (growing_emission p L 2 ha (by omega) (by omega) hg)
  have hrest := growing_two_eight_third_remainder_ge_five a b hab hbb
  omega

theorem actual196_two_eight_third_ge_four
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 2) (h1 : columnSum d W 1 = 8) :
    4 ≤ columnSum d W 2 := by
  have hkpos := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hp,hpa,hL,hpnext,hpjoin⟩ :=
    actual_predecessor k W d hkpos hcanon hW
  have ep0 := (hpjoin 0 (by omega)).trans h0
  have ep1 := (hpjoin 1 (by omega)).trans h1
  by_cases hng : carry (columnSum p L) L = 0
  · have hLW : L = W := by
      simpa only [nextWidth,if_pos hng] using hpnext
    subst L
    obtain ⟨hp0,hp1,hp2⟩ :=
      nongrowing_even_two_column_prefix (columnSum p W) W 2 8 hpa
        (by omega) hng (by decide) (by decide) ep0 ep1
    have hp0' : columnSum p W 0 = 1 := by simpa only [Nat.reduceDiv] using hp0
    have hp1' : columnSum p W 1 = 4 := by simpa only [Nat.reduceDiv] using hp1
    rw [hpjoin 2 (by omega)] at hp2
    have htail := Actual196OuterOneGlobal.actual196_outer_one_tail
      (k-1) p W hp hp0'
    have hpos : 0 < columnSum p W 1 := by omega
    have hlower := (htail.2.2.2 hpos).1
    omega
  · have hbit := carry_bounded (columnSum p L) L hpa.2.2.1 L (Nat.le_refl L)
    have hg : carry (columnSum p L) L = 1 := by omega
    have hthird := two_eight_growing_third_ge_five (columnSum p L) L hpa
      (by omega) hg ep0 ep1
    have he2 := hpjoin 2 (by omega)
    omega

theorem actual196_four_sixteen_third_ge_eight
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 4) (h1 : columnSum d W 1 = 16) :
    8 ≤ columnSum d W 2 := by
  have hkpos := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hp,hpa,hL,hpnext,hpjoin⟩ :=
    actual_predecessor k W d hkpos hcanon hW
  have ep0 := (hpjoin 0 (by omega)).trans h0
  have ep1 := (hpjoin 1 (by omega)).trans h1
  have hng := four_sixteen_forces_nongrowing (columnSum p L) L hpa
    (by omega) ep0 ep1
  have hLW : L = W := by
    simpa only [nextWidth,if_pos hng] using hpnext
  subst L
  obtain ⟨hp0,hp1,hp2⟩ :=
    nongrowing_even_two_column_prefix (columnSum p W) W 4 16 hpa
      (by omega) hng (by decide) (by decide) ep0 ep1
  have hp0' : columnSum p W 0 = 2 := by simpa only [Nat.reduceDiv] using hp0
  have hp1' : columnSum p W 1 = 8 := by simpa only [Nat.reduceDiv] using hp1
  rw [hpjoin 2 (by omega)] at hp2
  have hthird := actual196_two_eight_third_ge_four (k-1) W p hp hW hp0' hp1'
  omega

end P196.Actual196NongrowthAdjacency.TwoEightFourSixteenThirdLowerBounds

#print axioms P196.Actual196NongrowthAdjacency.TwoEightFourSixteenThirdLowerBounds.actual196_two_eight_third_ge_four
#print axioms P196.Actual196NongrowthAdjacency.TwoEightFourSixteenThirdLowerBounds.actual196_four_sixteen_third_ge_eight
