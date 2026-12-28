import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED. The four-column target [10,3,12,0] has no
admissible incoming predecessor of width at least four in either growth
case. Its canonical actual196 consequence retains width at least five.
For the same actual [10,3,3+9*c,9*e] row with bits e<=c, this gives c=e.
No orbit occurrence, global descent, or P196 resolution is asserted.
-/

namespace P196.Actual196NongrowthAdjacency.TenThreeTwelveZeroObstruction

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


private theorem growing_ten_three_twelve_third
    (x b c : Nat) (_hx : x ≤ 18) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (_hback : b = (x+c)/10)
    (_hout : (x+1)%10+(13+b)%10 = 12) :
    x = 8+9*b := by
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases hbCases with rfl | rfl <;> rcases hcCases with rfl | rfl
  all_goals simp only [Nat.zero_add,Nat.add_zero,Nat.reduceMul,
    Nat.reduceAdd,Nat.reduceMod] at _hback _hout ⊢
  all_goals omega

private theorem affine_eight_positive_residue
    (b c : Nat) (_hb : b ≤ 1) (_hc : c ≤ 1) :
    0 < (8+9*b+c)%10 := by
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases hbCases with rfl | rfl <;> rcases hcCases with rfl | rfl <;> decide

theorem no_admissible_into_ten_three_twelve_zero
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 10) (h1 : nextColumns p L 1 = 3)
    (h2 : nextColumns p L 2 = 12) (h3 : nextColumns p L 3 = 0) :
    False := by
  by_cases hng : carry p L = 0
  · have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
    obtain ⟨_hp0,hl1,hh1⟩ := ng_zero_zero _ 10 _ _
      (ng_cell p L 0 0 0 10 ha (by omega) hng rfl hh0 h0)
    have hh1' : carry p (L-1) = 0 := by
      simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1
    obtain ⟨_hp1,hl2,hh2⟩ := ng_zero_zero _ 3 _ _
      (ng_cell p L 1 0 0 3 ha (by omega) hng hl1 hh1' h1)
    have hh2' : carry p (L-2) = 1 := by
      simpa only [Nat.reduceAdd,Nat.reduceMod] using hh2
    have hc2 := ng_cell p L 2 0 1 12 ha (by omega) hng hl2 hh2' h2
    simp only [Nat.reduceAdd] at hc2
    have hthird : p 2 = 16 ∧ carry p 3 = 1 ∧ carry p (L-3) = 0 := by
      rcases hc2 with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
      exact ⟨by omega,by omega,by omega⟩
    obtain ⟨_hp2,hl3,hh3⟩ := hthird
    have hc3 := ng_cell p L 3 1 0 0 ha (by omega) hng hl3 hh3 h3
    simp only [Nat.reduceAdd] at hc3
    rcases hc3 with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
    omega
  · have _hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    have hh := growing_head p L 10 ha hg h0
    rcases hh with ⟨_hx,_ha,_hb1,_he,_ht⟩
    have hp0 : p 0 = 9 := by omega
    have hl1 : carry p 1 = 0 := by omega
    have hh1 : carry p (L-1) = 1 := by omega
    have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
    simp only [Nat.reduceSub,hp0,hl1,hh1,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at he1
    have ht1 := high_transition p L 1 ha (by omega)
    simp only [Nat.reduceAdd,hh1] at ht1
    have _hp1b := ha.2.2.1 1 (by omega)
    have _hh2b := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
    have hp1 : p 1 = 13 := by omega
    have hl2 : carry p 2 = 1 := by
      have ht := (folded_carry_transition p L 1 (by omega) ha.2.2.2.1).1
      simpa only [Nat.reduceAdd,hp1,hl1,Nat.reduceDiv] using ht
    have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
    change nextColumns p L 2 =
      (p 2+carry p 2)%10+(p 1+carry p (L-2))%10 at he2
    rw [h2,hp1,hl2] at he2
    have hhh3 := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
    have hp2 := growing_ten_three_twelve_third (p 2)
      (carry p (L-2)) (carry p (L-3)) (ha.2.2.1 2 (by omega))
      _hh2b hhh3 (high_transition p L 2 ha (by omega)) he2.symm
    have hpositive : 0 < (p 2+carry p (L-3))%10 := by
      rw [hp2]
      exact affine_eight_positive_residue (carry p (L-2))
        (carry p (L-3)) _hh2b hhh3
    have he3 := growing_emission p L 3 ha (by decide) (by omega) hg
    change nextColumns p L 3 =
      (p 3+carry p 3)%10+(p 2+carry p (L-3))%10 at he3
    rw [h3] at he3
    omega

theorem actual196_ten_three_twelve_zero_impossible
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 3)
    (h2 : columnSum d W 2 = 12) (h3 : columnSum d W 3 = 0) :
    False := by
  have hk := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,_hcanonP,ha,hL,_hwidth,hjoin⟩ :=
    actual_predecessor k W d hk hcanon hW
  exact no_admissible_into_ten_three_twelve_zero (columnSum p L) L ha hL
    ((hjoin 0 (by omega)).trans h0) ((hjoin 1 (by omega)).trans h1)
    ((hjoin 2 (by omega)).trans h2) ((hjoin 3 (by omega)).trans h3)

theorem actual196_ten_three_affine_bits_equal
    (k W c e : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (hc : c ≤ 1) (he : e ≤ 1) (hec : e ≤ c)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 3)
    (h2 : columnSum d W 2 = 3+9*c) (h3 : columnSum d W 3 = 9*e) :
    c = e := by
  by_cases heq : c = e
  · exact heq
  · have hc1 : c = 1 := by omega
    have he0 : e = 0 := by omega
    have hd2 : columnSum d W 2 = 12 := by omega
    have hd3 : columnSum d W 3 = 0 := by omega
    exact False.elim
      (actual196_ten_three_twelve_zero_impossible k W d hcanon hW h0 h1 hd2 hd3)

end P196.Actual196NongrowthAdjacency.TenThreeTwelveZeroObstruction

#print axioms P196.Actual196NongrowthAdjacency.TenThreeTwelveZeroObstruction.no_admissible_into_ten_three_twelve_zero
#print axioms P196.Actual196NongrowthAdjacency.TenThreeTwelveZeroObstruction.actual196_ten_three_twelve_zero_impossible
#print axioms P196.Actual196NongrowthAdjacency.TenThreeTwelveZeroObstruction.actual196_ten_three_affine_bits_equal
