import P196.Foundations.LychrelDigitSums
import P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal

namespace P196.Actual196NongrowthAdjacency.SevenSixElevenAffineIncomingProfile
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! Standalone exclusion of an actual [3,13,*] row, then the SAME growing
predecessor of an actual [7,6,11+5*b] row. The terminal bit b is bounded but
not selected. Width-five and width-six predecessor carry collisions remain
explicit. No earlier source-only chain or occurrence is assumed.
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

private theorem growing_head_small
    (x a b y : Nat) (hy0 : 1 ≤ y) (hy9 : y ≤ 9)
    (h : GrowingHead x a b y) :
    x = y+9 ∧ a = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _he, _ht⟩
  omega

private theorem growing_small_second_bound
    (p : Nat → Nat) (L y : Nat) (ha : Admissible L p) (hL : 2 ≤ L)
    (hy0 : 1 ≤ y) (hy9 : y ≤ 9) (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = y) :
    nextColumns p L 1 ≤ y+9 := by
  obtain ⟨hp0,_hl1⟩ := growing_head_small _ _ _ _ hy0 hy9
    (growing_head p L y ha hg h0)
  have hh := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have he := growing_emission p L 1 ha (by omega) (by omega) hg
  simp only [Nat.sub_self,hp0] at he
  have hm := Nat.mod_lt (p 1 + carry p 1) (by decide : 0 < 10)
  omega

private theorem ng_0_0_three (x a h : Nat)
    (hc : NgCell x 0 0 3 a h) : x = 1 ∧ a = 0 ∧ h = 1 := by
  rcases hc with ⟨hx, ha, hh, hl, hu, he⟩
  omega

private theorem ng_three_eleven_second
    (x l h a : Nat) (ha : a ≤ 1)
    (hn : NgCell x 0 1 (11+2*a) l h) :
    x = 15+a ∧ l = 1 ∧ h = 1 := by
  rcases hn with ⟨_hx,_hl,_hh,_hlo,_hhi,_he⟩
  have hacase : a = 0 ∨ a = 1 := by omega
  rcases hacase with rfl | rfl
  all_goals
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_0_0_seven (x a h : Nat)
    (hc : NgCell x 0 0 7 a h) : x = 3 ∧ a = 0 ∧ h = 1 := by
  rcases hc with ⟨hx, ha, hh, hl, hu, he⟩
  omega

private theorem ng_seven_two_second
    (x l h a : Nat) (ha : a ≤ 1)
    (hn : NgCell x 0 1 (2+4*a) l h) :
    x = 11+2*a ∧ l = 1 ∧ h = 0 := by
  rcases hn with ⟨_hx,_hl,_hh,_hlo,_hhi,_he⟩
  have hacase : a = 0 ∨ a = 1 := by omega
  rcases hacase with rfl | rfl
  all_goals
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem growing_seven_two_second
    (x l h j a : Nat)
    (_hx : x ≤ 18) (_hl : l ≤ 1) (hh : h ≤ 1) (_hj : j ≤ 1) (ha : a ≤ 1)
    (_hlo : l = (x+1)/10) (_hback : h = (x+j)/10)
    (_hout : (x+1)%10 + (16+h)%10 = 2+4*a) :
    a = 1 ∧ x = 9 ∧ l = 1 ∧ h = 0 ∧ j = 0 := by
  have hacase : a = 0 ∨ a = 1 := by omega
  have hhcase : h = 0 ∨ h = 1 := by omega
  rcases hacase with rfl | rfl <;> rcases hhcase with rfl | rfl
  all_goals
    simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at _hout
    refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

private theorem growing_seven_six_eleven_third
    (x l h b : Nat)
    (_hx : x ≤ 18) (_hl : l ≤ 1) (_hh : h ≤ 1) (hb : b ≤ 1)
    (_hlo : l = (x+1)/10) (_hback : 0 = (x+h)/10)
    (_hout : (x+1)%10 + 9 = 11+5*b) :
    x = 1+5*b ∧ l = 0 := by
  have hbcase : b = 0 ∨ b = 1 := by omega
  rcases hbcase with rfl | rfl
  all_goals
    refine ⟨?_,?_⟩ <;> omega

theorem actual196_three_thirteen_impossible
    (k W : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 3)
    (h1 : columnSum d W 1 = 13) : False := by
  obtain ⟨a,L,hprev,ha,hL,_hwidth,hcols⟩ :=
    actual_predecessor k W d hk hcanon hW
  have hout0 := (hcols 0 (by omega)).trans h0
  have hout1 := (hcols 1 (by omega)).trans h1
  by_cases hng : carry (columnSum a L) L = 0
  · have hl0 : carry (columnSum a L) 0 = 0 := rfl
    have hh0 : carry (columnSum a L) (L-0) = 0 := by
      simpa only [Nat.sub_zero] using hng
    obtain ⟨hp0,hl1,hh1⟩ := ng_0_0_three _ _ _
      (ng_cell (columnSum a L) L 0 0 0 3 ha (by omega) hng hl0 hh0 hout0)
    obtain ⟨hp1,_hl2,_hh2⟩ := ng_three_eleven_second _ _ _ 1 (by decide)
      (ng_cell (columnSum a L) L 1 0 1 13 ha (by omega) hng hl1 hh1 hout1)
    have hglobal :=
      P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal.actual196_outer_one_tail
        (k-1) a L hprev hp0
    have hcap := hglobal.1
    rw [hp1] at hcap
    omega
  · have hbit := carry_bounded (columnSum a L) L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry (columnSum a L) L = 1 := by omega
    have hcap := growing_small_second_bound (columnSum a L) L 3 ha
      (by omega) (by decide) (by decide) hg hout0
    rw [hout1] at hcap
    omega

private theorem growing_seven_six_eleven_profile
    (p : Nat → Nat) (L b : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hb : b ≤ 1) (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 7)
    (h1 : nextColumns p L 1 = 6)
    (h2 : nextColumns p L 2 = 11+5*b) :
    p 0 = 16 ∧ p 1 = 9 ∧ p 2 = 1+5*b ∧
      carry p 1 = 1 ∧ carry p 2 = 1 ∧ carry p 3 = 0 ∧
      carry p (L-1) = 0 ∧ carry p (L-2) = 0 := by
  obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 7 (by decide) (by decide)
    (growing_head p L 7 ha hg h0)
  change p 0 = 16 at hp0
  have hh1b := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hh2b := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hh3b := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have hl2b := carry_bounded p L ha.2.2.1 2 (by omega)
  have hl3b := carry_bounded p L ha.2.2.1 3 (by omega)
  have ht1 : carry p 2 = (p 1+1)/10 := by
    simpa only [hl1] using
      (folded_carry_transition p L 1 (by omega) ha.2.2.2.1).1
  have hb1 := high_transition p L 1 ha (by omega)
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1+carry p 1)%10 + (p 0+carry p (L-1))%10 at he1
  rw [h1,hp0,hl1] at he1
  obtain ⟨_ha1,hp1,hl2,hh1,hh2⟩ := growing_seven_two_second
    (p 1) (carry p 2) (carry p (L-1)) (carry p (L-2)) 1
    (ha.2.2.1 1 (by omega)) hl2b hh1b hh2b (by decide) ht1 hb1 he1.symm
  have ht2 : carry p 3 = (p 2+1)/10 := by
    simpa only [hl2] using
      (folded_carry_transition p L 2 (by omega) ha.2.2.2.1).1
  have hb2 := high_transition p L 2 ha (by omega)
  rw [hh2] at hb2
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 =
    (p 2+carry p 2)%10 + (p 1+carry p (L-2))%10 at he2
  rw [h2,hp1,hl2,hh2] at he2
  simp only [Nat.add_zero,Nat.reduceMod] at he2
  obtain ⟨hp2,hl3⟩ := growing_seven_six_eleven_third
    (p 2) (carry p 3) (carry p (L-3)) b
    (ha.2.2.1 2 (by omega)) hl3b hh3b hb ht2 hb2 he2.symm
  exact ⟨hp0,hp1,hp2,hl1,hl2,hl3,hh1,hh2⟩

theorem actual196_seven_six_eleven_affine_incoming_profile
    (k W b : Nat) (d : Nat → Nat)
    (hk : 2 ≤ k) (hcanon : Canonical (orbit 196 k) d W)
    (hW : 5 ≤ W) (hb : b ≤ 1)
    (h0 : columnSum d W 0 = 7)
    (h1 : columnSum d W 1 = 6)
    (h2 : columnSum d W 2 = 11+5*b) :
    6 ≤ W ∧ (b = 0 → 7 ≤ W) ∧ ∃ a : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) a L ∧
      Admissible L (columnSum a L) ∧ 5 ≤ L ∧
      nextWidth (columnSum a L) L = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum a L) L i = columnSum d W i) ∧
      carry (columnSum a L) L = 1 ∧ L+1 = W ∧
      ∃ h : Nat, h ≤ 1 ∧
        [columnSum a L 0,columnSum a L 1,columnSum a L 2] = [16,9,1+5*b] ∧
        [carry (columnSum a L) 0,carry (columnSum a L) 1,
         carry (columnSum a L) 2,carry (columnSum a L) 3] = [0,1,1,0] ∧
        [carry (columnSum a L) L,carry (columnSum a L) (L-1),
         carry (columnSum a L) (L-2),carry (columnSum a L) (L-3)] = [1,0,0,h] ∧
        (L = 5 → b = 1 ∧ h = 1) ∧
        (L = 6 → h = 0) := by
  obtain ⟨a,L,hprev,ha,hL,hwidth,hcols⟩ :=
    actual_predecessor k W d (by omega) hcanon hW
  have hout0 := (hcols 0 (by omega)).trans h0
  have hout1 := (hcols 1 (by omega)).trans h1
  have hout2 := (hcols 2 (by omega)).trans h2
  have hnotng : carry (columnSum a L) L ≠ 0 := by
    intro hng
    have hl0 : carry (columnSum a L) 0 = 0 := rfl
    have hh0 : carry (columnSum a L) (L-0) = 0 := by
      simpa only [Nat.sub_zero] using hng
    obtain ⟨hp0,hl1,hh1⟩ := ng_0_0_seven _ _ _
      (ng_cell (columnSum a L) L 0 0 0 7 ha (by omega) hng hl0 hh0 hout0)
    obtain ⟨hp1,_hl2,_hh2⟩ := ng_seven_two_second _ _ _ 1 (by decide)
      (ng_cell (columnSum a L) L 1 0 1 6 ha (by omega) hng hl1 hh1 hout1)
    have hLW : L = W := by
      simpa only [nextWidth,if_pos hng] using hwidth
    exact actual196_three_thirteen_impossible (k-1) L a (by omega)
      hprev (by omega) hp0 hp1
  have hg : carry (columnSum a L) L = 1 := by
    have hbit := carry_bounded (columnSum a L) L ha.2.2.1 L (Nat.le_refl L)
    omega
  obtain ⟨hp0,hp1,hp2,hl1,hl2,hl3,hh1,hh2⟩ :=
    growing_seven_six_eleven_profile (columnSum a L) L b ha hL hb hg hout0 hout1 hout2
  have hLW : L+1 = W := by
    simpa only [nextWidth,if_neg hnotng] using hwidth
  have hL5 : 5 ≤ L := by
    by_cases hfour : L = 4
    · have hs := columnSum_symmetric a L 1 (by omega)
      have hi : L-1-1 = 2 := by omega
      rw [hi,hp1,hp2] at hs
      omega
    · omega
  have hW6 : 6 ≤ W := by omega
  have hl0 : carry (columnSum a L) 0 = 0 := rfl
  have hh3 := carry_bounded (columnSum a L) L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have hfive : L = 5 → b = 1 ∧ carry (columnSum a L) (L-3) = 1 := by
    intro hLfive
    have heven := ha.2.2.2.2 2 (by omega) (by omega)
    rw [hp2] at heven
    have hb1 : b = 1 := by omega
    have hi : L-3 = 2 := by omega
    refine ⟨hb1,?_⟩
    rw [hi]
    exact hl2
  have hsix : L = 6 → carry (columnSum a L) (L-3) = 0 := by
    intro hLsix
    have hi : L-3 = 3 := by omega
    rw [hi]
    exact hl3
  have hbzero : b = 0 → 7 ≤ W := by
    intro hb0
    have hL6 : 6 ≤ L := by
      by_cases hLfive : L = 5
      · have hb1 := (hfive hLfive).1
        omega
      · omega
    omega
  refine ⟨hW6,hbzero,a,L,hprev,ha,hL5,hwidth,hcols,hg,hLW,
    carry (columnSum a L) (L-3),hh3,?_,?_,?_,hfive,hsix⟩
  · simp only [hp0,hp1,hp2]
  · simp only [hl0,hl1,hl2,hl3]
  · simp only [hg,hh1,hh2]

#print axioms P196.Actual196NongrowthAdjacency.SevenSixElevenAffineIncomingProfile.actual196_three_thirteen_impossible
#print axioms P196.Actual196NongrowthAdjacency.SevenSixElevenAffineIncomingProfile.actual196_seven_six_eleven_affine_incoming_profile

end P196.Actual196NongrowthAdjacency.SevenSixElevenAffineIncomingProfile
