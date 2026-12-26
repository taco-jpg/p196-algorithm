import P196.Foundations.LychrelDigitSums
import P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal

namespace P196.Actual196NongrowthAdjacency.FifteenTwoSevenAffineIncomingProfile
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! Necessary incoming history of the SAME [15,2+9*a,7+9*c] row.
The growing third coefficient 9 with lower carry 1 is retained explicitly.
No occurrence or blanket exclusion is asserted. -/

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

private theorem ng_fifteen
    (x l h : Nat)
    (hn : NgCell x (0) (0) (15) l h) :
    x = 7 ∧ l = 0 ∧ h = 1 := by
  rcases hn with ⟨_hx,_hl,_hh,_hlo,_hhi,_he⟩
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_fifteen_second
    (x l h a : Nat)
    (_ha : a ≤ 1)
    (hn : NgCell x (0) (1) (2+9*a) l h) :
    x = 11+4*a ∧ l = 1 ∧ h = a := by
  rcases hn with ⟨_hx,_hl,_hh,_hlo,_hhi,_he⟩
  have ha' : a = 0 ∨ a = 1 := by omega
  rcases ha' with rfl | rfl
  all_goals
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_fifteen_third
    (x l h a c : Nat)
    (_ha : a ≤ 1) (_hc : c ≤ 1)
    (hn : NgCell x (1) (a) (7+9*c) l h) :
    x = 3+10*a+4*c ∧ l = a ∧ h = c := by
  rcases hn with ⟨_hx,_hl,_hh,_hlo,_hhi,_he⟩
  have ha' : a = 0 ∨ a = 1 := by omega
  have hc' : c = 0 ∨ c = 1 := by omega
  rcases ha' with rfl | rfl <;>
    rcases hc' with rfl | rfl
  all_goals
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_seven
    (x l h : Nat)
    (hn : NgCell x (0) (0) (7) l h) :
    x = 3 ∧ l = 0 ∧ h = 1 := by
  rcases hn with ⟨_hx,_hl,_hh,_hlo,_hhi,_he⟩
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_seven_second
    (x l h a : Nat)
    (_ha : a ≤ 1)
    (hn : NgCell x (0) (1) (11+4*a) l h) :
    x = 15+2*a ∧ l = 1 ∧ h = 1 := by
  rcases hn with ⟨_hx,_hl,_hh,_hlo,_hhi,_he⟩
  have ha' : a = 0 ∨ a = 1 := by omega
  rcases ha' with rfl | rfl
  all_goals
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_three_large_second
    (x l h a : Nat)
    (_ha : a ≤ 1)
    (hn : NgCell x (0) (1) (15+2*a) l h) :
    x = 17+a ∧ l = 1 ∧ h = 1 := by
  rcases hn with ⟨_hx,_hl,_hh,_hlo,_hhi,_he⟩
  have ha' : a = 0 ∨ a = 1 := by omega
  rcases ha' with rfl | rfl
  all_goals
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem growing_head_seven
    (x l h : Nat) (hn : GrowingHead x l h 7) :
    x = 16 ∧ l = 1 := by
  rcases hn with ⟨_hx,_hl,_hh,_he,_hq⟩
  constructor <;> omega

private theorem growing_three_large_second_impossible
    (x h a : Nat) (_hh : h ≤ 1)
    (_he : (x+1)%10 + (12+h)%10 = 15+2*a) : False := by
  have hh' : h = 0 ∨ h = 1 := by omega
  rcases hh' with rfl | rfl <;> omega

private theorem growing_seven_second
    (x l b e a : Nat)
    (_hx : x ≤ 18) (_hl : l ≤ 1) (_hb : b ≤ 1)
    (_he : e ≤ 1) (_ha : a ≤ 1)
    (_hlo : l = (x+1)/10) (_hhi : b = (x+e)/10)
    (_hout : (x+1)%10 + (16+b)%10 = 11+4*a) :
    x = 4+4*a+9*b ∧ l = b := by
  have ha' : a = 0 ∨ a = 1 := by omega
  have hb' : b = 0 ∨ b = 1 := by omega
  have he' : e = 0 ∨ e = 1 := by omega
  rcases ha' with rfl | rfl <;>
    rcases hb' with rfl | rfl <;>
    rcases he' with rfl | rfl
  all_goals
    constructor <;> omega

private theorem growing_seven_third
    (x b l e h a c : Nat)
    (_hx : x ≤ 18) (_hb : b ≤ 1) (_hl : l ≤ 1)
    (_he : e ≤ 1) (_hh : h ≤ 1) (_ha : a ≤ 1) (_hc : c ≤ 1)
    (_hlo : l = (x+b)/10) (_hhi : e = (x+h)/10)
    (_hout : (x+b)%10 + (4+4*a+9*b+e)%10 = 3+10*a+4*c) :
    (a = 0 ∧ c = 0 ∧ b = 1 ∧ l = 1 ∧ e = 0 ∧ h = 0 ∧ x = 9) ∨
    (a = 0 ∧ c = 1 ∧ l = e ∧ x = 3+9*l) ∨
    (a = 1 ∧ c = 0 ∧ l = e ∧ x = 5+9*l) ∨
    (a = 1 ∧ c = 1 ∧ l = e ∧ x = 9+9*l ∧ b ≤ l ∧ h ≤ l) := by
  have ha' : a = 0 ∨ a = 1 := by omega
  have hc' : c = 0 ∨ c = 1 := by omega
  have hb' : b = 0 ∨ b = 1 := by omega
  have he' : e = 0 ∨ e = 1 := by omega
  have hh' : h = 0 ∨ h = 1 := by omega
  rcases ha' with rfl | rfl <;> rcases hc' with rfl | rfl
  · left
    refine ⟨rfl,rfl,?_,?_,?_,?_,?_⟩
    all_goals
      rcases hb' with rfl | rfl <;>
        rcases he' with rfl | rfl <;>
        rcases hh' with rfl | rfl <;> omega
  · right
    left
    refine ⟨rfl,rfl,?_,?_⟩
    all_goals
      rcases hb' with rfl | rfl <;>
        rcases he' with rfl | rfl <;>
        rcases hh' with rfl | rfl <;> omega
  · right
    right
    left
    refine ⟨rfl,rfl,?_,?_⟩
    all_goals
      rcases hb' with rfl | rfl <;>
        rcases he' with rfl | rfl <;>
        rcases hh' with rfl | rfl <;> omega
  · right
    right
    right
    refine ⟨rfl,rfl,?_,?_,?_,?_⟩
    all_goals
      rcases hb' with rfl | rfl <;>
        rcases he' with rfl | rfl <;>
        rcases hh' with rfl | rfl <;> omega

private theorem growing_seven_third_nine_corner :
    1 = (9+1)/10 ∧ 0 = (9+0)/10 ∧
    (9+1)%10 + (4+4*0+9*1+0)%10 = 3+10*0+4*0 := by
  decide

private theorem incoming_fifteen_two_seven
    (p : Nat → Nat) (L a c : Nat)
    (ha : Admissible L p) (hL : 4 ≤ L)
    (hab : a ≤ 1) (hcb : c ≤ 1)
    (h0 : nextColumns p L 0 = 15)
    (h1 : nextColumns p L 1 = 2+9*a)
    (h2 : nextColumns p L 2 = 7+9*c) :
    carry p L = 0 ∧
      p 0 = 7 ∧ p 1 = 11+4*a ∧ p 2 = 3+10*a+4*c ∧
      [carry p 0,carry p 1,carry p 2,carry p 3] = [0,0,1,a] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] = [0,1,a,c] := by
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
  obtain ⟨hp0,hl1,hh1⟩ := ng_fifteen _ _ _
    (ng_cell p L 0 0 0 15 ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1,hl2,hh2⟩ := ng_fifteen_second _ _ _ a hab
    (ng_cell p L 1 0 1 (2+9*a) ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2,hl3,hh3⟩ := ng_fifteen_third _ _ _ a c hab hcb
    (ng_cell p L 2 1 a (7+9*c) ha (by omega) hng hl2 hh2 h2)
  exact ⟨hng,hp0,hp1,hp2,by simp only [hl0,hl1,hl2,hl3],
    by simp only [hng,hh1,hh2,hh3]⟩

private theorem actual_three_large_second_impossible
    (k W a : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hcanon : Canonical (orbit 196 k) d W)
    (hW : 5 ≤ W) (hab : a ≤ 1)
    (h0 : columnSum d W 0 = 3)
    (h1 : columnSum d W 1 = 15+2*a) : False := by
  obtain ⟨u,L,hprev,hu,hL,_hwidth,hcols⟩ :=
    actual_predecessor k W d hk hcanon hW
  have hout0 := (hcols 0 (by omega)).trans h0
  have hout1 := (hcols 1 (by omega)).trans h1
  by_cases hng : carry (columnSum u L) L = 0
  · have hl0 : carry (columnSum u L) 0 = 0 := rfl
    have hh0 : carry (columnSum u L) (L-0) = 0 := by
      simpa only [Nat.sub_zero] using hng
    obtain ⟨hp0,hl1,hh1⟩ := ng_0_0_three _ _ _
      (ng_cell (columnSum u L) L 0 0 0 3 hu (by omega) hng hl0 hh0 hout0)
    obtain ⟨hp1,_hl2,_hh2⟩ := ng_three_large_second _ _ _ a hab
      (ng_cell (columnSum u L) L 1 0 1 (15+2*a)
        hu (by omega) hng hl1 hh1 hout1)
    have hglobal :=
      P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal.actual196_outer_one_tail
        (k-1) u L hprev hp0
    have hcap := hglobal.1
    rw [hp1] at hcap
    omega
  · have hbit := carry_bounded (columnSum u L) L hu.2.2.1 L (Nat.le_refl L)
    have hg : carry (columnSum u L) L = 1 := by omega
    obtain ⟨hp0,hl1⟩ := growing_head_three _ _ _
      (growing_head (columnSum u L) L 3 hu hg hout0)
    have hh1 := carry_bounded (columnSum u L) L hu.2.2.1 (L-1) (Nat.sub_le L 1)
    have he1 := growing_emission (columnSum u L) L 1 hu (by omega) (by omega) hg
    change nextColumns (columnSum u L) L 1 =
      (columnSum u L 1 + carry (columnSum u L) 1)%10 +
      (columnSum u L 0 + carry (columnSum u L) (L-1))%10 at he1
    rw [hout1,hp0,hl1] at he1
    exact growing_three_large_second_impossible
      (columnSum u L 1) (carry (columnSum u L) (L-1)) a hh1 he1.symm

private theorem actual_seven_large_second_grows
    (k W a : Nat) (d : Nat → Nat)
    (hk : 2 ≤ k) (hcanon : Canonical (orbit 196 k) d W)
    (hW : 5 ≤ W) (hab : a ≤ 1)
    (h0 : columnSum d W 0 = 7)
    (h1 : columnSum d W 1 = 11+4*a) :
    ∃ u : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) u L ∧ Admissible L (columnSum u L) ∧
      4 ≤ L ∧ nextWidth (columnSum u L) L = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum u L) L i = columnSum d W i) ∧
      carry (columnSum u L) L = 1 := by
  obtain ⟨u,L,hprev,hu,hL,hwidth,hcols⟩ :=
    actual_predecessor k W d (by omega) hcanon hW
  have hout0 := (hcols 0 (by omega)).trans h0
  have hout1 := (hcols 1 (by omega)).trans h1
  have hnotng : carry (columnSum u L) L ≠ 0 := by
    intro hng
    have hl0 : carry (columnSum u L) 0 = 0 := rfl
    have hh0 : carry (columnSum u L) (L-0) = 0 := by
      simpa only [Nat.sub_zero] using hng
    obtain ⟨hp0,hl1,hh1⟩ := ng_seven _ _ _
      (ng_cell (columnSum u L) L 0 0 0 7 hu (by omega) hng hl0 hh0 hout0)
    obtain ⟨hp1,_hl2,_hh2⟩ := ng_seven_second _ _ _ a hab
      (ng_cell (columnSum u L) L 1 0 1 (11+4*a)
        hu (by omega) hng hl1 hh1 hout1)
    have hLW : L = W := by
      simpa only [nextWidth,if_pos hng] using hwidth
    subst L
    exact actual_three_large_second_impossible
      (k-1) W a u (by omega) hprev hW hab hp0 hp1
  have hg : carry (columnSum u L) L = 1 := by
    have hbit := carry_bounded (columnSum u L) L hu.2.2.1 L (Nat.le_refl L)
    omega
  exact ⟨u,L,hprev,hu,hL,hwidth,hcols,hg⟩

private theorem growing_seven_affine_profile
    (p : Nat → Nat) (L a c : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hab : a ≤ 1) (hcb : c ≤ 1) (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 7)
    (h1 : nextColumns p L 1 = 11+4*a)
    (h2 : nextColumns p L 2 = 3+10*a+4*c) :
    ∃ b l e h : Nat, b ≤ 1 ∧ l ≤ 1 ∧ e ≤ 1 ∧ h ≤ 1 ∧
      p 0 = 16 ∧ p 1 = 4+4*a+9*b ∧
      [carry p 0,carry p 1,carry p 2,carry p 3] = [0,1,b,l] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] = [1,b,e,h] ∧
      ((a = 0 ∧ c = 0 ∧ b = 1 ∧ l = 1 ∧ e = 0 ∧ h = 0 ∧ p 2 = 9) ∨
        (a = 0 ∧ c = 1 ∧ l = e ∧ p 2 = 3+9*l) ∨
        (a = 1 ∧ c = 0 ∧ l = e ∧ p 2 = 5+9*l) ∨
        (a = 1 ∧ c = 1 ∧ l = e ∧ p 2 = 9+9*l ∧ b ≤ l ∧ h ≤ l)) := by
  obtain ⟨hp0,hl1⟩ := growing_head_seven _ _ _ (growing_head p L 7 ha hg h0)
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
  obtain ⟨hp1,hl2⟩ := growing_seven_second
    (p 1) (carry p 2) (carry p (L-1)) (carry p (L-2)) a
    (ha.2.2.1 1 (by omega)) hl2b hh1 hh2 hab htLow2 htHigh1 he1.symm
  have htLow3 := (folded_carry_transition p L 2 (by omega) ha.2.2.2.1).1
  change carry p 3 = (p 2 + carry p 2)/10 at htLow3
  rw [hl2] at htLow3
  have htHigh2 := high_transition p L 2 ha (by omega)
  change carry p (L-2) = (p 2 + carry p (L-3))/10 at htHigh2
  have he2 := growing_emission p L 2 ha (by omega) (by omega) hg
  change nextColumns p L 2 = (p 2 + carry p 2)%10 +
    (p 1 + carry p (L-2))%10 at he2
  rw [h2,hp1,hl2] at he2
  have hcases := growing_seven_third
    (p 2) (carry p (L-1)) (carry p 3) (carry p (L-2)) (carry p (L-3)) a c
    (ha.2.2.1 2 (by omega)) hh1 hl3b hh2 hh3 hab hcb htLow3 htHigh2 he2.symm
  have hl0 : carry p 0 = 0 := rfl
  exact ⟨carry p (L-1),carry p 3,carry p (L-2),carry p (L-3),
    hh1,hl3b,hh2,hh3,hp0,hp1,
    by simp only [hl0,hl1,hl2],by simp only [hg],hcases⟩

private theorem actual_seven_affine_growing_profile
    (k W a c : Nat) (d : Nat → Nat)
    (hk : 2 ≤ k) (hcanon : Canonical (orbit 196 k) d W)
    (hW : 5 ≤ W) (hab : a ≤ 1) (hcb : c ≤ 1)
    (h0 : columnSum d W 0 = 7)
    (h1 : columnSum d W 1 = 11+4*a)
    (h2 : columnSum d W 2 = 3+10*a+4*c) :
    ∃ u : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) u L ∧ Admissible L (columnSum u L) ∧
      4 ≤ L ∧ nextWidth (columnSum u L) L = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum u L) L i = columnSum d W i) ∧
      carry (columnSum u L) L = 1 ∧ L+1 = W ∧
      ∃ b l e h : Nat, b ≤ 1 ∧ l ≤ 1 ∧ e ≤ 1 ∧ h ≤ 1 ∧
        columnSum u L 0 = 16 ∧ columnSum u L 1 = 4+4*a+9*b ∧
        [carry (columnSum u L) 0,carry (columnSum u L) 1,
         carry (columnSum u L) 2,carry (columnSum u L) 3] = [0,1,b,l] ∧
        [carry (columnSum u L) L,carry (columnSum u L) (L-1),
         carry (columnSum u L) (L-2),carry (columnSum u L) (L-3)] = [1,b,e,h] ∧
        ((a = 0 ∧ c = 0 ∧ b = 1 ∧ l = 1 ∧ e = 0 ∧ h = 0 ∧ columnSum u L 2 = 9) ∨
        (a = 0 ∧ c = 1 ∧ l = e ∧ columnSum u L 2 = 3+9*l) ∨
        (a = 1 ∧ c = 0 ∧ l = e ∧ columnSum u L 2 = 5+9*l) ∨
        (a = 1 ∧ c = 1 ∧ l = e ∧ columnSum u L 2 = 9+9*l ∧ b ≤ l ∧ h ≤ l)) := by
  obtain ⟨u,L,hprev,hu,hL,hwidth,hcols,hg⟩ :=
    actual_seven_large_second_grows k W a d hk hcanon hW hab h0 h1
  have hLW : L+1 = W := by
    have hnotzero : carry (columnSum u L) L ≠ 0 := by omega
    simpa only [nextWidth,if_neg hnotzero] using hwidth
  have hprofile := growing_seven_affine_profile (columnSum u L) L a c hu hL hab hcb hg
    ((hcols 0 (by omega)).trans h0)
    ((hcols 1 (by omega)).trans h1)
    ((hcols 2 (by omega)).trans h2)
  exact ⟨u,L,hprev,hu,hL,hwidth,hcols,hg,hLW,hprofile⟩

private theorem fifteen_two_seven_own_cuts
    (p : Nat → Nat) (W a c : Nat) (ha : Admissible W p) (hW : 4 ≤ W)
    (hab : a ≤ 1) (hcb : c ≤ 1)
    (h0 : p 0 = 15) (h1 : p 1 = 2+9*a) (h2 : p 2 = 7+9*c) :
    ∃ h : Nat, h ≤ 1 ∧ carry p W = 1 ∧
      [carry p 0,carry p 1,carry p 2,carry p 3] = [0,1,a,c] ∧
      [carry p W,carry p (W-1),carry p (W-2),carry p (W-3)] = [1,a,c,h] := by
  have hl0 : carry p 0 = 0 := rfl
  have hl1 : carry p 1 = 1 := by
    simpa only [carry,h0,Nat.add_zero]
  have hl2 : carry p 2 = a := by
    change (p 1 + carry p 1)/10 = a
    rw [h1,hl1]
    have ha' : a = 0 ∨ a = 1 := by omega
    rcases ha' with rfl | rfl <;> decide
  have hl3 : carry p 3 = c := by
    change (p 2 + carry p 2)/10 = c
    rw [h2,hl2]
    have ha' : a = 0 ∨ a = 1 := by omega
    have hc' : c = 0 ∨ c = 1 := by omega
    rcases ha' with rfl | rfl <;> rcases hc' with rfl | rfl <;> decide
  have hh3b := carry_bounded p W ha.2.2.1 (W-3) (Nat.sub_le W 3)
  have ht2 := high_transition p W 2 ha (by omega)
  change carry p (W-2) = (p 2 + carry p (W-3))/10 at ht2
  rw [h2] at ht2
  have hh2 : carry p (W-2) = c := by
    have hc' : c = 0 ∨ c = 1 := by omega
    rcases hc' with rfl | rfl <;> omega
  have ht1 := high_transition p W 1 ha (by omega)
  change carry p (W-1) = (p 1 + carry p (W-2))/10 at ht1
  rw [h1,hh2] at ht1
  have hh1 : carry p (W-1) = a := by
    have ha' : a = 0 ∨ a = 1 := by omega
    have hc' : c = 0 ∨ c = 1 := by omega
    rcases ha' with rfl | rfl <;> rcases hc' with rfl | rfl <;> omega
  have ht0 := high_transition p W 0 ha (by omega)
  change carry p W = (p 0 + carry p (W-1))/10 at ht0
  rw [h0,hh1] at ht0
  have hg : carry p W = 1 := by
    have ha' : a = 0 ∨ a = 1 := by omega
    rcases ha' with rfl | rfl <;> omega
  exact ⟨carry p (W-3),hh3b,hg,
    by simp only [hl0,hl1,hl2,hl3],by simp only [hg,hh1,hh2]⟩

theorem actual196_fifteen_two_seven_nongrowing_incoming_profile
    (k W a c : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hcanon : Canonical (orbit 196 k) d W)
    (hW : 5 ≤ W) (hab : a ≤ 1) (hcb : c ≤ 1)
    (h0 : columnSum d W 0 = 15)
    (h1 : columnSum d W 1 = 2+9*a)
    (h2 : columnSum d W 2 = 7+9*c) :
    ∃ t : Nat → Nat,
      Canonical (orbit 196 (k-1)) t W ∧ Admissible W (columnSum t W) ∧
      nextWidth (columnSum t W) W = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum t W) W i = columnSum d W i) ∧
      carry (columnSum t W) W = 0 ∧
      columnSum t W 0 = 7 ∧ columnSum t W 1 = 11+4*a ∧
      columnSum t W 2 = 3+10*a+4*c ∧
      [carry (columnSum t W) 0,carry (columnSum t W) 1,
       carry (columnSum t W) 2,carry (columnSum t W) 3] = [0,0,1,a] ∧
      [carry (columnSum t W) W,carry (columnSum t W) (W-1),
       carry (columnSum t W) (W-2),carry (columnSum t W) (W-3)] = [0,1,a,c] := by
  obtain ⟨t,L,hprev,ht,hL,hwidth,hcols⟩ :=
    actual_predecessor k W d hk hcanon hW
  obtain ⟨hng,hp0,hp1,hp2,hl,hh⟩ :=
    incoming_fifteen_two_seven (columnSum t L) L a c ht hL hab hcb
      ((hcols 0 (by omega)).trans h0)
      ((hcols 1 (by omega)).trans h1)
      ((hcols 2 (by omega)).trans h2)
  have hLW : L = W := by
    simpa only [nextWidth,if_pos hng] using hwidth
  subst L
  exact ⟨t,hprev,ht,hwidth,hcols,hng,hp0,hp1,hp2,hl,hh⟩

theorem actual196_fifteen_two_seven_two_predecessor_profile
    (k W a c : Nat) (d : Nat → Nat)
    (hk : 3 ≤ k) (hcanon : Canonical (orbit 196 k) d W)
    (hW : 5 ≤ W) (hab : a ≤ 1) (hcb : c ≤ 1)
    (h0 : columnSum d W 0 = 15)
    (h1 : columnSum d W 1 = 2+9*a)
    (h2 : columnSum d W 2 = 7+9*c) :
    ∃ s : Nat, s ≤ 1 ∧ carry (columnSum d W) W = 1 ∧
      [carry (columnSum d W) 0,carry (columnSum d W) 1,
       carry (columnSum d W) 2,carry (columnSum d W) 3] = [0,1,a,c] ∧
      [carry (columnSum d W) W,carry (columnSum d W) (W-1),
       carry (columnSum d W) (W-2),carry (columnSum d W) (W-3)] = [1,a,c,s] ∧
      ∃ t : Nat → Nat,
      Canonical (orbit 196 (k-1)) t W ∧ Admissible W (columnSum t W) ∧
      nextWidth (columnSum t W) W = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum t W) W i = columnSum d W i) ∧
      carry (columnSum t W) W = 0 ∧
      columnSum t W 0 = 7 ∧ columnSum t W 1 = 11+4*a ∧
      columnSum t W 2 = 3+10*a+4*c ∧
      [carry (columnSum t W) 0,carry (columnSum t W) 1,
       carry (columnSum t W) 2,carry (columnSum t W) 3] = [0,0,1,a] ∧
      [carry (columnSum t W) W,carry (columnSum t W) (W-1),
       carry (columnSum t W) (W-2),carry (columnSum t W) (W-3)] = [0,1,a,c] ∧
      ∃ u : Nat → Nat, ∃ L : Nat,
        Canonical (orbit 196 (k-2)) u L ∧ Admissible L (columnSum u L) ∧
        4 ≤ L ∧ nextWidth (columnSum u L) L = W ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum u L) L i = columnSum t W i) ∧
        carry (columnSum u L) L = 1 ∧ L+1 = W ∧
        ∃ b l e h : Nat, b ≤ 1 ∧ l ≤ 1 ∧ e ≤ 1 ∧ h ≤ 1 ∧
          columnSum u L 0 = 16 ∧ columnSum u L 1 = 4+4*a+9*b ∧
          [carry (columnSum u L) 0,carry (columnSum u L) 1,
           carry (columnSum u L) 2,carry (columnSum u L) 3] = [0,1,b,l] ∧
          [carry (columnSum u L) L,carry (columnSum u L) (L-1),
           carry (columnSum u L) (L-2),carry (columnSum u L) (L-3)] = [1,b,e,h] ∧
          ((a = 0 ∧ c = 0 ∧ b = 1 ∧ l = 1 ∧ e = 0 ∧ h = 0 ∧ columnSum u L 2 = 9) ∨
        (a = 0 ∧ c = 1 ∧ l = e ∧ columnSum u L 2 = 3+9*l) ∨
        (a = 1 ∧ c = 0 ∧ l = e ∧ columnSum u L 2 = 5+9*l) ∨
        (a = 1 ∧ c = 1 ∧ l = e ∧ columnSum u L 2 = 9+9*l ∧ b ≤ l ∧ h ≤ l)) := by
  have hd : Admissible W (columnSum d W) :=
    NormalizationBridge.canonical_admissible (orbit 196 k) d W hcanon
  obtain ⟨s,hs,hgS,hlS,hhS⟩ :=
    fifteen_two_seven_own_cuts (columnSum d W) W a c hd (by omega) hab hcb h0 h1 h2
  obtain ⟨t,hprevT,ht,hwidthT,hcolsT,hngT,hT0,hT1,hT2,hlT,hhT⟩ :=
    actual196_fifteen_two_seven_nongrowing_incoming_profile
      k W a c d (by omega) hcanon hW hab hcb h0 h1 h2
  obtain ⟨u,L,hprevU,hu,hL,hwidthU,hcolsU,hgU,hLW,hprofile⟩ :=
    actual_seven_affine_growing_profile
      (k-1) W a c t (by omega) hprevT hW hab hcb hT0 hT1 hT2
  have htime : k-1-1 = k-2 := by omega
  rw [htime] at hprevU
  exact ⟨s,hs,hgS,hlS,hhS,t,hprevT,ht,hwidthT,hcolsT,hngT,hT0,hT1,hT2,hlT,hhT,
    u,L,hprevU,hu,hL,hwidthU,hcolsU,hgU,hLW,hprofile⟩

#print axioms P196.Actual196NongrowthAdjacency.FifteenTwoSevenAffineIncomingProfile.actual196_fifteen_two_seven_nongrowing_incoming_profile
#print axioms P196.Actual196NongrowthAdjacency.FifteenTwoSevenAffineIncomingProfile.actual196_fifteen_two_seven_two_predecessor_profile

end P196.Actual196NongrowthAdjacency.FifteenTwoSevenAffineIncomingProfile
