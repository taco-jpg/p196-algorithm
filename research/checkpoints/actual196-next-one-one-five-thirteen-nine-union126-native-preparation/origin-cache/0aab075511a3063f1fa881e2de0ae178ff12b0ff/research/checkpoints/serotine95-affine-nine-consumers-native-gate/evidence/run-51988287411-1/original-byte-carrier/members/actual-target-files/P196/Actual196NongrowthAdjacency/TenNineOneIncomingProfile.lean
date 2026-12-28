import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.TenNineOneIncomingProfile
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! Standalone necessary incoming profile for the SAME canonical [10,9,1] row.
Both nongrowing and growing predecessors remain. Small-width exclusions use
reflection and the odd central-column parity condition, with the width-six
carry collision retained explicitly. No earlier uncompiled chain is assumed.
Source construction only: independent review and native verification pending. -/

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

private theorem ng_0_0_10
    (x a b : Nat) (h : NgCell x 0 0 10 a b) :
    x = 5 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem growing_head_ten (x a b : Nat) (h : GrowingHead x a b 10) :
    x = 9 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _he, _ht⟩
  omega

private theorem ng_nine_third
    (x a b : Nat) (h : NgCell x 0 0 9 a b) :
    x = 4 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  omega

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

private theorem growing_nine_after_nine
    (x h : Nat) (_hx : x ≤ 18) (_hh : h ≤ 1)
    (_hback : 1 = (x+h)/10) (_hout : x%10 = 9) :
    x = 9 ∧ h = 1 := by
  have hx9 : x = 9 := by omega
  have hh1 : h = 1 := by omega
  exact ⟨hx9,hh1⟩

private theorem growing_one_after_nine
    (x h : Nat) (_hx : x ≤ 18) (_hh : h ≤ 1)
    (_hback : 1 = (x+h)/10) (_hout : x%10 = 1) :
    x = 11 := by
  omega

private theorem nongrowing_ten_nine_one
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hng : carry p L = 0)
    (h0 : nextColumns p L 0 = 10)
    (h1 : nextColumns p L 1 = 9)
    (h2 : nextColumns p L 2 = 1) :
    p 0 = 5 ∧ p 1 = 4 ∧ p 2 = 10 ∧
      carry p 1 = 0 ∧ carry p 2 = 0 ∧ carry p 3 = 1 ∧
      carry p (L-1) = 0 ∧ carry p (L-2) = 1 ∧ carry p (L-3) = 1 := by
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by
    simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_0_0_10 _ _ _
    (ng_cell p L 0 0 0 10 ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1,hl2,hh2⟩ := ng_nine_third _ _ _
    (ng_cell p L 1 0 0 9 ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2,hl3,hh3⟩ := ng_six_five_third _ _ _ 0 (by decide)
    (ng_cell p L 2 0 1 1 ha (by omega) hng hl2 hh2 h2)
  exact ⟨hp0,hp1,hp2,hl1,hl2,hl3,hh1,hh2,hh3⟩

private theorem growing_ten_nine_one
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 10)
    (h1 : nextColumns p L 1 = 9)
    (h2 : nextColumns p L 2 = 1) :
    p 0 = 9 ∧ p 1 = 9 ∧ p 2 = 11 ∧
      carry p 1 = 0 ∧ carry p 2 = 0 ∧ carry p 3 = 1 ∧
      carry p (L-1) = 1 ∧ carry p (L-2) = 1 := by
  obtain ⟨hp0,hl1,hh1⟩ := growing_head_ten _ _ _
    (growing_head p L 10 ha hg h0)
  have hb2 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hb3 := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have ht1 := high_transition p L 1 ha (by omega)
  rw [hh1] at ht1
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1+carry p 1)%10 + (p 0+carry p (L-1))%10 at he1
  rw [h1,hp0,hl1,hh1] at he1
  obtain ⟨hp1,hh2⟩ := growing_nine_after_nine
    (p 1) (carry p (L-2)) (ha.2.2.1 1 (by omega)) hb2 ht1
    (by simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using he1.symm)
  have hl2 : carry p 2 = 0 := by
    have ht := (folded_carry_transition p L 1 (by omega) ha.2.2.2.1).1
    simpa only [hp1,hl1] using ht
  have ht2 := high_transition p L 2 ha (by omega)
  rw [hh2] at ht2
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 =
    (p 2+carry p 2)%10 + (p 1+carry p (L-2))%10 at he2
  rw [h2,hp1,hl2,hh2] at he2
  have hp2 : p 2 = 11 := growing_one_after_nine
    (p 2) (carry p (L-3)) (ha.2.2.1 2 (by omega)) hb3 ht2
    (by simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using he2.symm)
  have hl3 : carry p 3 = 1 := by
    have ht := (folded_carry_transition p L 2 (by omega) ha.2.2.2.1).1
    simpa only [hp2,hl2] using ht
  exact ⟨hp0,hp1,hp2,hl1,hl2,hl3,hh1,hh2⟩

theorem actual196_ten_nine_one_incoming_profile
    (k W : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hcanon : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)
    (h0 : columnSum d W 0 = 10)
    (h1 : columnSum d W 1 = 9)
    (h2 : columnSum d W 2 = 1) :
    6 ≤ W ∧ ∃ a : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) a L ∧
      Admissible L (columnSum a L) ∧ 6 ≤ L ∧
      nextWidth (columnSum a L) L = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum a L) L i = columnSum d W i) ∧
      ((carry (columnSum a L) L = 0 ∧ L = W ∧
        [columnSum a L 0,columnSum a L 1,columnSum a L 2] = [5,4,10] ∧
        [carry (columnSum a L) 0,carry (columnSum a L) 1,
         carry (columnSum a L) 2,carry (columnSum a L) 3] = [0,0,0,1] ∧
        [carry (columnSum a L) L,carry (columnSum a L) (L-1),
         carry (columnSum a L) (L-2),carry (columnSum a L) (L-3)] = [0,0,1,1]) ∨
       (carry (columnSum a L) L = 1 ∧ L+1 = W ∧ ∃ h : Nat, h ≤ 1 ∧
        [columnSum a L 0,columnSum a L 1,columnSum a L 2] = [9,9,11] ∧
        [carry (columnSum a L) 0,carry (columnSum a L) 1,
         carry (columnSum a L) 2,carry (columnSum a L) 3] = [0,0,0,1] ∧
        [carry (columnSum a L) L,carry (columnSum a L) (L-1),
         carry (columnSum a L) (L-2),carry (columnSum a L) (L-3)] = [1,1,1,h] ∧
        (L = 6 → h = 1))) := by
  have hcur : Admissible W (columnSum d W) :=
    NormalizationBridge.canonical_admissible (orbit 196 k) d W hcanon
  have hW5 : 5 ≤ W := by
    by_cases hfour : W = 4
    · have hs := columnSum_symmetric d W 1 (by omega)
      have hi : W-1-1 = 2 := by omega
      rw [hi,h1,h2] at hs
      omega
    · omega
  have hW6 : 6 ≤ W := by
    by_cases hfive : W = 5
    · have heven := hcur.2.2.2.2 2 (by omega) (by omega)
      rw [h2] at heven
      omega
    · omega
  obtain ⟨a,L,hac,ha,hL,hwidth,hcols⟩ :=
    actual_predecessor k W d hk hcanon hW5
  have ht0 : nextColumns (columnSum a L) L 0 = 10 :=
    (hcols 0 (by omega)).trans h0
  have ht1 : nextColumns (columnSum a L) L 1 = 9 :=
    (hcols 1 (by omega)).trans h1
  have ht2 : nextColumns (columnSum a L) L 2 = 1 :=
    (hcols 2 (by omega)).trans h2
  have hl0 : carry (columnSum a L) 0 = 0 := rfl
  by_cases hng : carry (columnSum a L) L = 0
  · obtain ⟨hp0,hp1,hp2,hl1,hl2,hl3,hh1,hh2,hh3⟩ :=
      nongrowing_ten_nine_one (columnSum a L) L ha hL hng ht0 ht1 ht2
    have hLW : L = W := by
      simpa only [nextWidth,if_pos hng] using hwidth
    have hL6 : 6 ≤ L := by omega
    refine ⟨hW6,a,L,hac,ha,hL6,hwidth,hcols,Or.inl ?_⟩
    exact ⟨hng,hLW,by simp only [hp0,hp1,hp2],
      by simp only [hl0,hl1,hl2,hl3],
      by simp only [hng,hh1,hh2,hh3]⟩
  · have hbit := carry_bounded (columnSum a L) L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry (columnSum a L) L = 1 := by omega
    obtain ⟨hp0,hp1,hp2,hl1,hl2,hl3,hh1,hh2⟩ :=
      growing_ten_nine_one (columnSum a L) L ha hL hg ht0 ht1 ht2
    have hLW : L+1 = W := by
      simpa only [nextWidth,if_neg hng] using hwidth
    have hL5 : 5 ≤ L := by omega
    have hL6 : 6 ≤ L := by
      by_cases hfive : L = 5
      · have heven := ha.2.2.2.2 2 (by omega) (by omega)
        rw [hp2] at heven
        omega
      · omega
    have hh3 := carry_bounded (columnSum a L) L ha.2.2.1
      (L-3) (Nat.sub_le L 3)
    have hcollision : L = 6 → carry (columnSum a L) (L-3) = 1 := by
      intro hsix
      have hi : L-3 = 3 := by omega
      rw [hi]
      exact hl3
    refine ⟨hW6,a,L,hac,ha,hL6,hwidth,hcols,Or.inr ?_⟩
    exact ⟨hg,hLW,carry (columnSum a L) (L-3),hh3,
      by simp only [hp0,hp1,hp2],
      by simp only [hl0,hl1,hl2,hl3],
      by simp only [hg,hh1,hh2],hcollision⟩

#print axioms P196.Actual196NongrowthAdjacency.TenNineOneIncomingProfile.actual196_ten_nine_one_incoming_profile

end P196.Actual196NongrowthAdjacency.TenNineOneIncomingProfile
