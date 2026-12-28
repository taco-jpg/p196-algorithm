import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.SixThreeNineIncomingProfile
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! A four-predecessor necessary profile for the SAME canonical [6,3,9] row.
Both first nongrowing wrap cases and every actual carry cut are retained.
Small-width exclusions are proved from the joined rows, not added as premises.
Source construction only: independent review and native verification are pending. -/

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

private theorem nongrowing_outer_scalar
    (x y : Nat) (hx : 0 < x)
    (hback : (x + y) / 10 = 0)
    (hout : x % 10 + (x + y) % 10 = 1) : False := by
  omega

private theorem nongrowing_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p)
    (hng : carry p L = 0) (hzero : nextColumns p L 0 = 1) : False := by
  have hc0 : carry p 0 = 0 := rfl
  have hback := (folded_carry_transition p L 0 ha.1 ha.2.2.2.1).2
  have hback' : (p 0 + carry p (L - 1)) / 10 = 0 := by
    simpa only [Nat.sub_zero, hng] using hback.symm
  have he := folded_emission_no_overflow p L 0 ha.1 ha.2.2.2.1 hng
  have hout : p 0 % 10 + (p 0 + carry p (L - 1)) % 10 = 1 := by
    simpa only [Nat.sub_zero, hc0, Nat.add_zero] using he.symm.trans hzero
  exact nongrowing_outer_scalar (p 0) (carry p (L - 1)) ha.2.1 hback' hout

private theorem ng_eighteen
    (x a z : Nat) (h : NgCell x 0 0 18 a z) :
    x = 9 ∧ a = 0 ∧ z = 0 := by
  rcases h with ⟨_hx, _ha, _hz, _hl, _hh, _he⟩
  omega

private theorem ng_six
    (x a b : Nat) (h : NgCell x 0 0 6 a b) :
    x = 3 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  exact ⟨by omega,by omega,by omega⟩

private theorem ng_three
    (x a b : Nat) (h : NgCell x 0 0 3 a b) :
    x = 1 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  exact ⟨by omega,by omega,by omega⟩

private theorem ng_nine_after_zero_one
    (x a b : Nat) (h : NgCell x 0 1 9 a b) :
    x = 9+5*a ∧ b = 1 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  exact ⟨by omega,by omega⟩

private theorem ng_one_after_zero_one
    (x a b : Nat) (h : NgCell x 0 1 1 a b) :
    x = 10 ∧ a = 1 ∧ b = 1 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  exact ⟨by omega,by omega,by omega⟩

private theorem ng_nine_affine_after_ones
    (x a b e : Nat) (he : e ≤ 1)
    (h : NgCell x 1 1 (9+5*e) a b) :
    x = 14+2*e ∧ a = 1 ∧ b = e := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_hout⟩
  have heCases : e = 0 ∨ e = 1 := by omega
  rcases heCases with rfl | rfl
  · exact ⟨by omega,by omega,by omega⟩
  · exact ⟨by omega,by omega,by omega⟩

private theorem ng_ten
    (x a b : Nat) (h : NgCell x 0 0 10 a b) :
    x = 5 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  exact ⟨by omega,by omega,by omega⟩

private theorem ng_final_affine
    (x a b e c : Nat) (_he : e ≤ 1) (hc : c ≤ 1)
    (h : NgCell x 0 0 (5+2*e+9*c) a b) :
    x = 2+e+5*c ∧ a = 0 ∧ b = 1-c := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_hout⟩
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases hcCases with rfl | rfl
  · exact ⟨by omega,by omega,by omega⟩
  · exact ⟨by omega,by omega,by omega⟩

private theorem growing_ten_head
    (x a b : Nat) (h : GrowingHead x a b 10) :
    x = 9 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx,_ha,_hb,_he,_ht⟩
  exact ⟨by omega,by omega,by omega⟩

private theorem growing_ten_after_one
    (x b c : Nat) (_hx : x ≤ 18) (hb : b ≤ 1) (_hc : c ≤ 1)
    (hback : b = (x+c)/10)
    (hout : (x+1)%10 + (10+b)%10 = 10) :
    x = 18 ∧ b = 1 ∧ (x+1)/10 = 1 := by
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases hbCases with rfl | rfl
  · omega
  · exact ⟨by omega,rfl,by omega⟩

private theorem growing_fourteen_affine_third
    (x c h e : Nat) (_hx : x ≤ 18) (hc : c ≤ 1)
    (_hh : h ≤ 1) (he : e ≤ 1)
    (hback : c = (x+h)/10)
    (hout : (x+1)%10 + (18+c)%10 = 14+2*e) :
    x = 5+2*e+9*c ∧ (x+1)/10 = c := by
  have hcCases : c = 0 ∨ c = 1 := by omega
  have heCases : e = 0 ∨ e = 1 := by omega
  rcases hcCases with rfl | rfl
  · rcases heCases with rfl | rfl
    · exact ⟨by omega,by omega⟩
    · exact ⟨by omega,by omega⟩
  · rcases heCases with rfl | rfl
    · exact ⟨by omega,by omega⟩
    · exact ⟨by omega,by omega⟩

private theorem growing_six_three_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 2 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 6) (h1 : nextColumns p L 1 = 3) : False := by
  obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 6 (by decide) (by decide)
    (growing_head p L 6 ha hg h0)
  have hb := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have he := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1+carry p 1)%10 + (p 0+carry p (L-1))%10 at he
  rw [h1,hp0,hl1] at he
  omega

private theorem growing_three_one_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 2 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 3) (h1 : nextColumns p L 1 = 1) : False := by
  obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 3 (by decide) (by decide)
    (growing_head p L 3 ha hg h0)
  have hb := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have he := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1+carry p 1)%10 + (p 0+carry p (L-1))%10 at he
  rw [h1,hp0,hl1] at he
  omega

private theorem growing_ten_eighteen_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 2 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 10) (h1 : nextColumns p L 1 = 18) : False := by
  obtain ⟨hp0,hl1,hh1⟩ :=
    growing_ten_head _ _ _ (growing_head p L 10 ha hg h0)
  have he := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1+carry p 1)%10 + (p 0+carry p (L-1))%10 at he
  rw [h1,hp0,hl1,hh1] at he
  omega

private theorem pullback_six_three_nine
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 3 ≤ L)
    (h0 : nextColumns p L 0 = 6) (h1 : nextColumns p L 1 = 3)
    (h2 : nextColumns p L 2 = 9) :
    carry p L = 0 ∧ ∃ e : Nat, e ≤ 1 ∧
      p 0 = 3 ∧ p 1 = 1 ∧ p 2 = 9+5*e ∧
      [carry p 0,carry p 1,carry p 2,carry p 3] = [0,0,0,e] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] = [0,0,1,1] := by
  have hng : carry p L = 0 := by
    by_cases hz : carry p L = 0
    · exact hz
    · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
      have hg : carry p L = 1 := by omega
      exact (growing_six_three_impossible p L ha (by omega) hg h0 h1).elim
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_six _ _ _
    (ng_cell p L 0 0 0 6 ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1,hl2,hh2⟩ := ng_three _ _ _
    (ng_cell p L 1 0 0 3 ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2,hh3⟩ := ng_nine_after_zero_one _ _ _
    (ng_cell p L 2 0 1 9 ha (by omega) hng hl2 hh2 h2)
  exact ⟨hng,carry p 3,carry_bounded p L ha.2.2.1 3 (by omega),
    hp0,hp1,hp2,by simp only [hl0,hl1,hl2],
    by simp only [hng,hh1,hh2,hh3]⟩

private theorem pullback_three_one_affine
    (p : Nat → Nat) (L e : Nat) (ha : Admissible L p)
    (hL : 3 ≤ L) (he : e ≤ 1)
    (h0 : nextColumns p L 0 = 3) (h1 : nextColumns p L 1 = 1)
    (h2 : nextColumns p L 2 = 9+5*e) :
    carry p L = 0 ∧ p 0 = 1 ∧ p 1 = 10 ∧ p 2 = 14+2*e ∧
      [carry p 0,carry p 1,carry p 2,carry p 3] = [0,0,1,1] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] = [0,1,1,e] := by
  have hng : carry p L = 0 := by
    by_cases hz : carry p L = 0
    · exact hz
    · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
      have hg : carry p L = 1 := by omega
      exact (growing_three_one_impossible p L ha (by omega) hg h0 h1).elim
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_three _ _ _
    (ng_cell p L 0 0 0 3 ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1,hl2,hh2⟩ := ng_one_after_zero_one _ _ _
    (ng_cell p L 1 0 1 1 ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2,hl3,hh3⟩ := ng_nine_affine_after_ones _ _ _ e he
    (ng_cell p L 2 1 1 (9+5*e) ha (by omega) hng hl2 hh2 h2)
  exact ⟨hng,hp0,hp1,hp2,by simp only [hl0,hl1,hl2,hl3],
    by simp only [hng,hh1,hh2,hh3]⟩

private theorem pullback_one_ten_affine
    (p : Nat → Nat) (L e : Nat) (ha : Admissible L p)
    (hL : 3 ≤ L) (he : e ≤ 1)
    (h0 : nextColumns p L 0 = 1) (h1 : nextColumns p L 1 = 10)
    (h2 : nextColumns p L 2 = 14+2*e) :
    carry p L = 1 ∧ ∃ c h : Nat, c ≤ 1 ∧ h ≤ 1 ∧
      p 0 = 10 ∧ p 1 = 18 ∧ p 2 = 5+2*e+9*c ∧
      [carry p 0,carry p 1,carry p 2,carry p 3] = [0,1,1,c] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] = [1,1,c,h] := by
  have hg : carry p L = 1 := by
    by_cases hz : carry p L = 0
    · exact (nongrowing_impossible p L ha hz h0).elim
    · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
      omega
  have hl0 : carry p 0 = 0 := rfl
  obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 1 (by decide) (by decide)
    (growing_head p L 1 ha hg h0)
  have hb := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hc := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hh := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have hout1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1+carry p 1)%10 + (p 0+carry p (L-1))%10 at hout1
  rw [h1,hp0,hl1] at hout1
  obtain ⟨hp1,hh1,hdiv1⟩ := growing_ten_after_one
    (p 1) (carry p (L-1)) (carry p (L-2))
    (ha.2.2.1 1 (by omega)) hb hc
    (high_transition p L 1 ha (by omega)) hout1.symm
  have hl2 : carry p 2 = 1 := by
    have ht := (folded_carry_transition p L 1 (by omega) ha.2.2.2.1).1
    rw [hl1] at ht
    exact ht.trans hdiv1
  have hout2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 =
    (p 2+carry p 2)%10 + (p 1+carry p (L-2))%10 at hout2
  rw [h2,hp1,hl2] at hout2
  obtain ⟨hp2,hdiv2⟩ := growing_fourteen_affine_third
    (p 2) (carry p (L-2)) (carry p (L-3)) e
    (ha.2.2.1 2 (by omega)) hc hh he
    (high_transition p L 2 ha (by omega)) hout2.symm
  have hl3 : carry p 3 = carry p (L-2) := by
    have ht := (folded_carry_transition p L 2 (by omega) ha.2.2.2.1).1
    rw [hl2] at ht
    exact ht.trans hdiv2
  exact ⟨hg,carry p (L-2),carry p (L-3),hc,hh,
    hp0,hp1,hp2,by simp only [hl0,hl1,hl2,hl3],
    by simp only [hg,hh1]⟩

private theorem pullback_ten_eighteen_affine
    (p : Nat → Nat) (L e c : Nat) (ha : Admissible L p)
    (hL : 3 ≤ L) (he : e ≤ 1) (hc : c ≤ 1)
    (h0 : nextColumns p L 0 = 10) (h1 : nextColumns p L 1 = 18)
    (h2 : nextColumns p L 2 = 5+2*e+9*c) :
    carry p L = 0 ∧ p 0 = 5 ∧ p 1 = 9 ∧ p 2 = 2+e+5*c ∧
      [carry p 0,carry p 1,carry p 2,carry p 3] = [0,0,0,0] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] = [0,0,0,1-c] := by
  have hng : carry p L = 0 := by
    by_cases hz : carry p L = 0
    · exact hz
    · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
      have hg : carry p L = 1 := by omega
      exact (growing_ten_eighteen_impossible p L ha (by omega) hg h0 h1).elim
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_ten _ _ _
    (ng_cell p L 0 0 0 10 ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1,hl2,hh2⟩ := ng_eighteen _ _ _
    (ng_cell p L 1 0 0 18 ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2,hl3,hh3⟩ := ng_final_affine _ _ _ e c he hc
    (ng_cell p L 2 0 0 (5+2*e+9*c) ha (by omega) hng hl2 hh2 h2)
  exact ⟨hng,hp0,hp1,hp2,by simp only [hl0,hl1,hl2,hl3],
    by simp only [hng,hh1,hh2,hh3]⟩

theorem actual196_six_three_nine_four_predecessor_profile
    (k W : Nat) (d : Nat → Nat)
    (hk : 4 ≤ k) (hcanon : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)
    (h0 : columnSum d W 0 = 6) (h1 : columnSum d W 1 = 3)
    (h2 : columnSum d W 2 = 9) :
    6 ≤ W ∧
    ∃ p q r s : Nat → Nat, ∃ L a c h : Nat,
      5 ≤ L ∧ L+1 = W ∧ a ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧
      Canonical (orbit 196 (k-1)) p W ∧
      Admissible W (columnSum p W) ∧
      nextWidth (columnSum p W) W = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum p W) W i = columnSum d W i) ∧
      carry (columnSum p W) W = 0 ∧
      [(columnSum p W) 0,(columnSum p W) 1,(columnSum p W) 2] = [3,1,9+5*a] ∧
      [carry (columnSum p W) 0,carry (columnSum p W) 1,
       carry (columnSum p W) 2,carry (columnSum p W) 3] = [0,0,0,a] ∧
      [carry (columnSum p W) W,carry (columnSum p W) (W-1),
       carry (columnSum p W) (W-2),carry (columnSum p W) (W-3)] = [0,0,1,1] ∧
      Canonical (orbit 196 (k-2)) q W ∧
      Admissible W (columnSum q W) ∧
      nextWidth (columnSum q W) W = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum q W) W i = columnSum p W i) ∧
      carry (columnSum q W) W = 0 ∧
      [(columnSum q W) 0,(columnSum q W) 1,(columnSum q W) 2] = [1,10,14+2*a] ∧
      [carry (columnSum q W) 0,carry (columnSum q W) 1,
       carry (columnSum q W) 2,carry (columnSum q W) 3] = [0,0,1,1] ∧
      [carry (columnSum q W) W,carry (columnSum q W) (W-1),
       carry (columnSum q W) (W-2),carry (columnSum q W) (W-3)] = [0,1,1,a] ∧
      Canonical (orbit 196 (k-3)) r L ∧
      Admissible L (columnSum r L) ∧
      nextWidth (columnSum r L) L = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum r L) L i = columnSum q W i) ∧
      carry (columnSum r L) L = 1 ∧
      [(columnSum r L) 0,(columnSum r L) 1,(columnSum r L) 2] = [10,18,5+2*a+9*c] ∧
      [carry (columnSum r L) 0,carry (columnSum r L) 1,
       carry (columnSum r L) 2,carry (columnSum r L) 3] = [0,1,1,c] ∧
      [carry (columnSum r L) L,carry (columnSum r L) (L-1),
       carry (columnSum r L) (L-2),carry (columnSum r L) (L-3)] = [1,1,c,h] ∧
      Canonical (orbit 196 (k-4)) s L ∧
      Admissible L (columnSum s L) ∧
      nextWidth (columnSum s L) L = L ∧
      (∀ i : Nat, i < L →
        nextColumns (columnSum s L) L i = columnSum r L i) ∧
      carry (columnSum s L) L = 0 ∧
      [(columnSum s L) 0,(columnSum s L) 1,(columnSum s L) 2] = [5,9,2+a+5*c] ∧
      [carry (columnSum s L) 0,carry (columnSum s L) 1,
       carry (columnSum s L) 2,carry (columnSum s L) 3] = [0,0,0,0] ∧
      [carry (columnSum s L) L,carry (columnSum s L) (L-1),
       carry (columnSum s L) (L-2),carry (columnSum s L) (L-3)] = [0,0,0,1-c] := by
  have hW5 : 5 ≤ W := by
    by_cases hf : W = 4
    · have hs := columnSum_symmetric d W 1 (by omega)
      have hi : W-1-1 = 2 := by omega
      rw [hi,h1,h2] at hs
      omega
    · omega
  obtain ⟨p,P,hpc,hpa,hP,hpwidth,hpcols⟩ :=
    actual_predecessor k W d (by omega) hcanon hW5
  obtain ⟨hpng,a,ha,hp0,hp1,hp2,hpl,hph⟩ :=
    pullback_six_three_nine (columnSum p P) P hpa (by omega)
      ((hpcols 0 (by omega)).trans h0)
      ((hpcols 1 (by omega)).trans h1)
      ((hpcols 2 (by omega)).trans h2)
  have hPW : P = W := by
    simpa only [nextWidth,if_pos hpng] using hpwidth
  subst P
  obtain ⟨q,Q,hqc,hqa,hQ,hqwidth,hqcols⟩ :=
    actual_predecessor (k-1) W p (by omega) hpc hW5
  have hclock2 : (k-1)-1 = k-2 := by omega
  rw [hclock2] at hqc
  obtain ⟨hqng,hq0,hq1,hq2,hql,hqh⟩ :=
    pullback_three_one_affine (columnSum q Q) Q a hqa (by omega) ha
      ((hqcols 0 (by omega)).trans hp0)
      ((hqcols 1 (by omega)).trans hp1)
      ((hqcols 2 (by omega)).trans hp2)
  have hQW : Q = W := by
    simpa only [nextWidth,if_pos hqng] using hqwidth
  subst Q
  obtain ⟨r,L,hrc,hra,hL,hrwidth,hrcols⟩ :=
    actual_predecessor (k-2) W q (by omega) hqc hW5
  have hclock3 : (k-2)-1 = k-3 := by omega
  rw [hclock3] at hrc
  obtain ⟨hrg,c,h,hc,hh,hr0,hr1,hr2,hrl,hrh⟩ :=
    pullback_one_ten_affine (columnSum r L) L a hra (by omega) ha
      ((hrcols 0 (by omega)).trans hq0)
      ((hrcols 1 (by omega)).trans hq1)
      ((hrcols 2 (by omega)).trans hq2)
  have hLW : L+1 = W := by
    simpa only [nextWidth,hrg,Nat.one_ne_zero,if_false] using hrwidth
  have hL5 : 5 ≤ L := by
    by_cases hf : L = 4
    · have hs := columnSum_symmetric r L 1 (by omega)
      have hi : L-1-1 = 2 := by omega
      rw [hi,hr1,hr2] at hs
      omega
    · omega
  have hW6 : 6 ≤ W := by omega
  obtain ⟨s,S,hsc,hsa,hS,hswidth,hscols⟩ :=
    actual_predecessor (k-3) L r (by omega) hrc hL5
  have hclock4 : (k-3)-1 = k-4 := by omega
  rw [hclock4] at hsc
  obtain ⟨hsng,hs0,hs1,hs2,hsl,hsh⟩ :=
    pullback_ten_eighteen_affine (columnSum s S) S a c hsa (by omega) ha hc
      ((hscols 0 (by omega)).trans hr0)
      ((hscols 1 (by omega)).trans hr1)
      ((hscols 2 (by omega)).trans hr2)
  have hSL : S = L := by
    simpa only [nextWidth,if_pos hsng] using hswidth
  subst S
  exact ⟨hW6,p,q,r,s,L,a,c,h,hL5,hLW,ha,hc,hh,
    hpc,hpa,hpwidth,hpcols,hpng,by simp only [hp0,hp1,hp2],hpl,hph,
    hqc,hqa,hqwidth,hqcols,hqng,by simp only [hq0,hq1,hq2],hql,hqh,
    hrc,hra,hrwidth,hrcols,hrg,by simp only [hr0,hr1,hr2],hrl,hrh,
    hsc,hsa,hswidth,hscols,hsng,by simp only [hs0,hs1,hs2],hsl,hsh⟩

#print axioms P196.Actual196NongrowthAdjacency.SixThreeNineIncomingProfile.actual196_six_three_nine_four_predecessor_profile

end P196.Actual196NongrowthAdjacency.SixThreeNineIncomingProfile
