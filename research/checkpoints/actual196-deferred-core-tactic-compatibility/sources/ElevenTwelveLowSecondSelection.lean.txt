import P196.Actual196NongrowthAdjacency.TwoFiveSevenEightGrowingIncoming
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-! SOURCE_ONLY_UNCOMPILED. Actual [2,18] has third at least fourteen and
upper carry(W-2)=1. Consequently actual [5,16] and [11,12] are impossible
at width at least five. The entire M196 incoming statement is preserved,
with a=0 appended on its SAME actual growing predecessor. -/

namespace P196.Actual196NongrowthAdjacency.ElevenTwelveLowSecondSelection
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



private theorem ng_zero_one_twelve
    (x l h : Nat) (hn : NgCell x 0 1 12 l h) :
    x = 16 ∧ l = 1 ∧ h = 0 := by
  rcases hn with ⟨_hx,hl,hh,_hlq,_hhq,_he⟩
  have hl01 : l = 0 ∨ l = 1 := by omega
  have hh01 : h = 0 ∨ h = 1 := by omega
  rcases hl01 with rfl | rfl <;>
    rcases hh01 with rfl | rfl <;> refine ⟨?_,?_,?_⟩ <;> omega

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

private theorem ng_zero_one_sixteen
    (x l h : Nat) (hn : NgCell x 0 1 16 l h) :
    x = 18 ∧ l = 1 ∧ h = 0 := by
  rcases hn with ⟨_hx,hl,hh,_hlq,_hhq,_he⟩
  have hl01 : l = 0 ∨ l = 1 := by omega
  have hh01 : h = 0 ∨ h = 1 := by omega
  rcases hl01 with rfl | rfl <;>
    rcases hh01 with rfl | rfl <;> refine ⟨?_,?_,?_⟩ <;> omega

private theorem growing_outer_le_ten
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p)
    (hg : carry p L = 1) :
    nextColumns p L 0 ≤ 10 := by
  have he := next_column_overflow_outer p L ha.1 hg
  have hc1 : carry p 1 = p 0 / 10 := by
    change (p 0+0)/10 = p 0/10
    rw [Nat.add_zero]
  rw [hc1] at he
  omega

private theorem growing_five_second_le_fourteen
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 2 ≤ L)
    (hg : carry p L = 1) (h0 : nextColumns p L 0 = 5) :
    nextColumns p L 1 ≤ 14 := by
  obtain ⟨_hx,_hl,_hh,_he,_ht⟩ := growing_head p L 5 ha hg h0
  have hp0 : p 0 = 14 := by omega
  have hl1 : carry p 1 = 1 := by omega
  have hb := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hmod := Nat.mod_lt (p 1+1) (by decide : 0 < 10)
  have he := growing_emission p L 1 ha (by omega) (by omega) hg
  simp only [Nat.reduceSub,hp0,hl1] at he
  omega

theorem actual196_two_eighteen_third_and_upper_cut
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 2) (h1 : columnSum d W 1 = 18) :
    14 ≤ columnSum d W 2 ∧ carry (columnSum d W) (W-2) = 1 := by
  have hkpos := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hp,hpa,hL,hpnext,hpjoin⟩ :=
    actual_predecessor k W d hkpos hcanon hW
  have ep0 := (hpjoin 0 (by omega)).trans h0
  have ep1 := (hpjoin 1 (by omega)).trans h1
  have hthird : 14 ≤ columnSum d W 2 := by
    by_cases hpng : carry (columnSum p L) L = 0
    · obtain ⟨hp0raw,hp1raw,hp2raw⟩ := nongrowing_even_two_column_prefix
        (columnSum p L) L 2 18 hpa (by omega) hpng
        (by decide) (by decide) ep0 ep1
      have hp0 : columnSum p L 0 = 1 := by omega
      have hp1 : columnSum p L 1 = 9 := by omega
      have htail := Actual196OuterOneGlobal.actual196_outer_one_tail
        (k-1) p L hp hp0
      have hpositive : 0 < columnSum p L 1 := by omega
      have hbound := (htail.2.2.2 hpositive).1
      rw [hpjoin 2 (by omega)] at hp2raw
      omega
    · exfalso
      have hb := carry_bounded (columnSum p L) L hpa.2.2.1 L (Nat.le_refl L)
      have hpg : carry (columnSum p L) L = 1 := by omega
      have hbound := DecimalPrefixObstruction.overflow_outer_two_second_le_eleven
        (columnSum p L) L hpa (by omega) hpg ep0
      omega
  have ha := NormalizationBridge.canonical_admissible (orbit 196 k) d W hcanon
  have hcutmax := carry_bounded (columnSum d W) W ha.2.2.1 (W-2) (Nat.sub_le W 2)
  have hcut := high_transition (columnSum d W) W 2 ha (by omega)
  exact ⟨hthird,by omega⟩

theorem actual196_five_sixteen_impossible
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 5) (h1 : columnSum d W 1 = 16) :
    False := by
  have hkpos := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hp,hpa,hL,hpnext,hpjoin⟩ :=
    actual_predecessor k W d hkpos hcanon hW
  have ep0 := (hpjoin 0 (by omega)).trans h0
  have ep1 := (hpjoin 1 (by omega)).trans h1
  by_cases hpng : carry (columnSum p L) L = 0
  · have hLW : L = W := by
      simpa only [nextWidth,if_pos hpng] using hpnext
    have hn0 := ng_cell (columnSum p L) L 0 0 0 5 hpa (by omega)
      hpng rfl (by simpa only [Nat.sub_zero] using hpng) ep0
    obtain ⟨hp0raw,hl1,hh1raw⟩ := ng_zero_zero
      (columnSum p L 0) 5
      (carry (columnSum p L) 1) (carry (columnSum p L) (L-1)) hn0
    have hp0 : columnSum p L 0 = 2 := by omega
    have hh1 : carry (columnSum p L) (L-1) = 1 := by omega
    have hn1 := ng_cell (columnSum p L) L 1 0 1 16 hpa (by omega)
      hpng hl1 hh1 ep1
    obtain ⟨hp1,_hl2,hh2⟩ := ng_zero_one_sixteen
      (columnSum p L 1)
      (carry (columnSum p L) 2) (carry (columnSum p L) (L-2)) hn1
    have hforced := actual196_two_eighteen_third_and_upper_cut
      (k-1) L p hp (by omega) hp0 hp1
    have hbad : (0 : Nat) = 1 := hh2.symm.trans hforced.2
    cases hbad
  · have hb := carry_bounded (columnSum p L) L hpa.2.2.1 L (Nat.le_refl L)
    have hpg : carry (columnSum p L) L = 1 := by omega
    have hbound := growing_five_second_le_fourteen
      (columnSum p L) L hpa (by omega) hpg ep0
    omega

theorem actual196_eleven_twelve_impossible
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 11) (h1 : columnSum d W 1 = 12) :
    False := by
  have hkpos := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hp,hpa,hL,hpnext,hpjoin⟩ :=
    actual_predecessor k W d hkpos hcanon hW
  have ep0 := (hpjoin 0 (by omega)).trans h0
  have ep1 := (hpjoin 1 (by omega)).trans h1
  by_cases hpng : carry (columnSum p L) L = 0
  · have hLW : L = W := by
      simpa only [nextWidth,if_pos hpng] using hpnext
    have hn0 := ng_cell (columnSum p L) L 0 0 0 11 hpa (by omega)
      hpng rfl (by simpa only [Nat.sub_zero] using hpng) ep0
    obtain ⟨hp0raw,hl1,hh1raw⟩ := ng_zero_zero
      (columnSum p L 0) 11
      (carry (columnSum p L) 1) (carry (columnSum p L) (L-1)) hn0
    have hp0 : columnSum p L 0 = 5 := by omega
    have hh1 : carry (columnSum p L) (L-1) = 1 := by omega
    have hn1 := ng_cell (columnSum p L) L 1 0 1 12 hpa (by omega)
      hpng hl1 hh1 ep1
    obtain ⟨hp1,_hl2,_hh2⟩ := ng_zero_one_twelve
      (columnSum p L 1)
      (carry (columnSum p L) 2) (carry (columnSum p L) (L-2)) hn1
    exact actual196_five_sixteen_impossible (k-1) L p hp (by omega) hp0 hp1
  · have hb := carry_bounded (columnSum p L) L hpa.2.2.1 L (Nat.le_refl L)
    have hpg : carry (columnSum p L) L = 1 := by omega
    have hbound := growing_outer_le_ten (columnSum p L) L hpa hpg
    omega

theorem actual196_two_five_seven_eight_low_second_incoming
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
        (L = 6 → c = b ∧ columnSum d W 3 = 8+2*t) ∧ a = 0 := by
  obtain ⟨hk,hW6,hk5,p,L,hp,hpa,hL5,hpg,hLW,hLsub,hLlt,hpnext,hpjoin,
      a,b,c,hab,hbb,hcb,hae,hbe,hce,hcols,hlow,hhigh,hmin,hmax,hcase5,hcase6⟩ :=
    TwoFiveSevenEightGrowingIncoming.actual196_two_five_seven_eight_growing_incoming
      k W d t hcanon hW ht h0 h1 h2
  obtain ⟨hp0,hcoltail⟩ := List.cons.inj hcols
  obtain ⟨hp1,_hcoltail2⟩ := List.cons.inj hcoltail
  have ha0 : a = 0 := by
    by_cases heq : a = 0
    · exact heq
    · exfalso
      have ha1 : a = 1 := by omega
      have hp1' : columnSum p L 1 = 12 := by omega
      exact actual196_eleven_twelve_impossible (k-1) L p hp hL5 hp0 hp1'
  exact ⟨hk,hW6,hk5,p,L,hp,hpa,hL5,hpg,hLW,hLsub,hLlt,hpnext,hpjoin,
    a,b,c,hab,hbb,hcb,hae,hbe,hce,hcols,hlow,hhigh,hmin,hmax,hcase5,hcase6,ha0⟩

#print axioms P196.Actual196NongrowthAdjacency.ElevenTwelveLowSecondSelection.actual196_two_eighteen_third_and_upper_cut
#print axioms P196.Actual196NongrowthAdjacency.ElevenTwelveLowSecondSelection.actual196_five_sixteen_impossible
#print axioms P196.Actual196NongrowthAdjacency.ElevenTwelveLowSecondSelection.actual196_eleven_twelve_impossible
#print axioms P196.Actual196NongrowthAdjacency.ElevenTwelveLowSecondSelection.actual196_two_five_seven_eight_low_second_incoming

end P196.Actual196NongrowthAdjacency.ElevenTwelveLowSecondSelection
