import P196.Foundations.LychrelDigitSums
import P196.Actual196NongrowthAdjacency.GrowingNineUpperCutBoundary

/-!
SOURCE_ONLY_UNCOMPILED. Complete incoming research for actual [9,12,4+9u].
Both u bits and all NG/G histories must remain until proved restrictions.
No occurrence, orbit exclusion, or global196 conclusion is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.NineTwelveFourThirteenIncomingCover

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

private theorem ng_one_zero_four_thirteen
    (x u l h : Nat) (hu : u ≤ 1)
    (hn : NgCell x 1 0 (4+9*u) l h) :
    x = 1+5*u ∧ l = 0 ∧ h = 1-u := by
  rcases hn with ⟨_hx,hl,hh,_hlq,_hhq,_he⟩
  have hu01 : u = 0 ∨ u = 1 := by omega
  have hl01 : l = 0 ∨ l = 1 := by omega
  have hh01 : h = 0 ∨ h = 1 := by omega
  rcases hu01 with rfl | rfl <;>
    rcases hl01 with rfl | rfl <;>
      rcases hh01 with rfl | rfl <;> refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_zero_one_fourth_le_seventeen
    (x y l h : Nat) (hn : NgCell x 0 1 y l h) : y ≤ 17 := by
  rcases hn with ⟨_hx,hl,hh,_hlq,_hhq,_he⟩
  have hl01 : l = 0 ∨ l = 1 := by omega
  have hh01 : h = 0 ∨ h = 1 := by omega
  rcases hl01 with rfl | rfl <;> rcases hh01 with rfl | rfl <;> omega

private theorem growing_nine_twelve_second
    (x a b : Nat) (_hx : x ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1)
    (_hq : a = (x+b)/10)
    (_he : 12 = (x+1)%10+(18+a)%10) :
    x = 3+9*a ∧ (x+1)/10 = a := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases ha01 with rfl | rfl <;>
    rcases hb01 with rfl | rfl <;> constructor <;> omega

private theorem growing_nine_twelve_four_third
    (x a b c : Nat) (_hx : x ≤ 18)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (_hq : b = (x+c)/10)
    (_he : 4 = (x+a)%10+(3+9*a+b)%10) :
    x = 1+9*b ∧ (x+a)/10 = b := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  have hc01 : c = 0 ∨ c = 1 := by omega
  rcases ha01 with rfl | rfl <;>
    rcases hb01 with rfl | rfl <;>
      rcases hc01 with rfl | rfl <;> constructor <;> omega

private theorem growing_nine_twelve_thirteen_third
    (x a b c : Nat) (_hx : x ≤ 18)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (_hq : b = (x+c)/10)
    (_he : 13 = (x+a)%10+(3+9*a+b)%10) :
    a = 0 ∧ b = 1 ∧ c = 1 ∧ x = 9 ∧ (x+a)/10 = 0 := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  have hc01 : c = 0 ∨ c = 1 := by omega
  rcases ha01 with rfl | rfl <;>
    rcases hb01 with rfl | rfl <;>
      rcases hc01 with rfl | rfl <;> refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

private theorem growing_low_fourth_bounds
    (x b c : Nat) (hb : b ≤ 1) (hc : c ≤ 1) :
    1-b ≤ (x+b)%10+(1+9*b+c)%10 ∧
      (x+b)%10+(1+9*b+c)%10 ≤ 11-b := by
  have hb01 : b = 0 ∨ b = 1 := by omega
  have hc01 : c = 0 ∨ c = 1 := by omega
  have hmod := Nat.mod_lt (x+b) (by decide : 0 < 10)
  rcases hb01 with rfl | rfl <;>
    rcases hc01 with rfl | rfl <;> constructor <;> omega

private theorem incoming_nine_twelve_nongrowing
    (p : Nat → Nat) (L u : Nat) (ha : Admissible L p)
    (hL : 4 ≤ L) (hu : u ≤ 1) (hng : carry p L = 0)
    (h0 : nextColumns p L 0 = 9) (h1 : nextColumns p L 1 = 12)
    (h2 : nextColumns p L 2 = 4+9*u) :
    6 ≤ L ∧
    [p 0,p 1,p 2] = [4,16,1+5*u] ∧
    [carry p 0,carry p 1,carry p 2,carry p 3] = [0,0,1,0] ∧
    [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] = [0,1,0,1-u] ∧
    (L = 6 → u = 1) ∧ (u = 0 → nextColumns p L 3 ≤ 17) := by
  have hz : carry p 0 = 0 := rfl
  have c0 := ng_cell p L 0 0 0 9 ha (by omega) hng hz
    (by simpa only [Nat.sub_zero] using hng) h0
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero (p 0) 9 _ _ c0
  have hp0' : p 0 = 4 := by simpa only [Nat.reduceDiv] using hp0
  have hh1' : carry p (L-1) = 1 := by simpa only [Nat.reduceMod] using hh1
  have c1 := ng_cell p L 1 0 1 12 ha (by omega) hng hl1 hh1' h1
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_one_twelve (p 1) _ _ c1
  have c2 := ng_cell p L 2 1 0 (4+9*u) ha (by omega) hng hl2 hh2 h2
  obtain ⟨hp2,hl3,hh3⟩ := ng_one_zero_four_thirteen (p 2) u _ _ hu c2
  have hnot4 : L ≠ 4 := by
    intro h4
    have hs := ha.2.2.2.1 1 (by omega)
    have he : p 1 = p 2 := by simpa only [h4,Nat.reduceSub] using hs
    rw [hp1,hp2] at he
    omega
  have hnot5 : L ≠ 5 := by
    intro h5
    have hm := ha.2.2.2.2 2 (by omega) (by omega)
    rw [hp2] at hm
    have hu1 : u = 1 := by omega
    have he : 1 = 1-u := by simpa only [h5,Nat.reduceSub,hl2] using hh3
    omega
  have hL6 : 6 ≤ L := by omega
  have hcase6 : L = 6 → u = 1 := by
    intro h6
    have he : 0 = 1-u := by simpa only [h6,Nat.reduceSub,hl3] using hh3
    omega
  have hfourth : u = 0 → nextColumns p L 3 ≤ 17 := by
    intro hu0
    have hh3' : carry p (L-3) = 1 := by
      simpa only [hu0,Nat.sub_zero] using hh3
    exact ng_zero_one_fourth_le_seventeen (p 3) (nextColumns p L 3) _ _
      (ng_cell p L 3 0 1 (nextColumns p L 3) ha (by omega) hng hl3 hh3' rfl)
  refine ⟨hL6,?_,?_,?_,hcase6,hfourth⟩
  · simp only [hp0',hp1,hp2]
  · simp only [hz,hl1,hl2,hl3]
  · simp only [hng,hh1',hh2,hh3]

private theorem growing_nine_twelve_head
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p)
    (hL : 4 ≤ L) (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 9) (h1 : nextColumns p L 1 = 12) :
    ∃ a b c : Nat,
      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧
      a = carry p (L-1) ∧ b = carry p (L-2) ∧ c = carry p (L-3) ∧
      p 0 = 18 ∧ p 1 = 3+9*a ∧ carry p 1 = 1 ∧ carry p 2 = a := by
  have hhead := growing_head p L 9 ha hg h0
  rcases hhead with ⟨_hp0,_hl1,_hh1,_he0,_ht0⟩
  have hp0 : p 0 = 18 := by omega
  have hl1 : carry p 1 = 1 := by omega
  let a := carry p (L-1)
  let b := carry p (L-2)
  let c := carry p (L-3)
  have hab : a ≤ 1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hbb : b ≤ 1 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hcb : c ≤ 1 := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have ht1 : a = (p 1+b)/10 := by
    simpa only [a,b] using (high_transition p L 1 ha (by omega))
  have he1 : 12 = (p 1+1)%10+(18+a)%10 := by
    simpa only [Nat.reduceSub,h1,hp0,hl1] using
      (growing_emission p L 1 ha (by omega) (by omega) hg)
  obtain ⟨hp1,hl2raw⟩ := growing_nine_twelve_second (p 1) a b
    (ha.2.2.1 1 (by omega)) hab hbb ht1 he1
  have hl2 : carry p 2 = a := by
    change (p 1+carry p 1)/10 = a
    rw [hl1]
    exact hl2raw
  exact ⟨a,b,c,hab,hbb,hcb,rfl,rfl,rfl,hp0,hp1,hl1,hl2⟩

private theorem incoming_nine_twelve_four_growing
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p)
    (hL : 4 ≤ L) (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 9) (h1 : nextColumns p L 1 = 12)
    (h2 : nextColumns p L 2 = 4) :
    5 ≤ L ∧ ∃ a b c : Nat,
      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧
      a = carry p (L-1) ∧ b = carry p (L-2) ∧ c = carry p (L-3) ∧
      [p 0,p 1,p 2] = [18,3+9*a,1+9*b] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3] = [0,1,a,b] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] = [1,a,b,c] ∧
      1-b ≤ nextColumns p L 3 ∧ nextColumns p L 3 ≤ 11-b ∧
      (L = 5 → b = 1 ∧ c = a ∧ nextColumns p L 3 = 4) ∧
      (L = 6 → c = b ∧ nextColumns p L 3 = 2) := by
  obtain ⟨a,b,c,hab,hbb,hcb,hae,hbe,hce,hp0,hp1,hl1,hl2⟩ :=
    growing_nine_twelve_head p L ha hL hg h0 h1
  have ht2 : b = (p 2+c)/10 := by
    simpa only [Nat.reduceAdd,← hbe,← hce] using
      (high_transition p L 2 ha (by omega))
  have he2 : 4 = (p 2+a)%10+(3+9*a+b)%10 := by
    simpa only [Nat.reduceSub,h2,hp1,hl2,← hbe] using
      (growing_emission p L 2 ha (by omega) (by omega) hg)
  obtain ⟨hp2,hl3raw⟩ := growing_nine_twelve_four_third (p 2) a b c
    (ha.2.2.1 2 (by omega)) hab hbb hcb ht2 he2
  have hl3 : carry p 3 = b := by
    change (p 2+carry p 2)/10 = b
    rw [hl2]
    exact hl3raw
  have he3 : nextColumns p L 3 = (p 3+b)%10+(1+9*b+c)%10 := by
    simpa only [Nat.reduceSub,hl3,hp2,← hce] using
      (growing_emission p L 3 ha (by omega) (by omega) hg)
  obtain ⟨hmin,hmax⟩ := growing_low_fourth_bounds (p 3) b c hbb hcb
  have hmin' : 1-b ≤ nextColumns p L 3 := by omega
  have hmax' : nextColumns p L 3 ≤ 11-b := by omega
  have hL5 : 5 ≤ L := by
    by_cases hgood : 5 ≤ L
    · exact hgood
    · have h4 : L = 4 := by omega
      have hs := ha.2.2.2.1 1 (by omega)
      have he : p 1 = p 2 := by simpa only [h4,Nat.reduceSub] using hs
      rw [hp1,hp2] at he
      omega
  have hcase5 : L = 5 → b = 1 ∧ c = a ∧ nextColumns p L 3 = 4 := by
    intro h5
    have hm := ha.2.2.2.2 2 (by omega) (by omega)
    rw [hp2] at hm
    have hb1 : b = 1 := by omega
    have hca : c = a := by simpa only [h5,Nat.reduceSub,hl2] using hce
    have hs := ha.2.2.2.1 1 (by omega)
    have h13 : p 1 = p 3 := by simpa only [h5,Nat.reduceSub] using hs
    have hp3 : p 3 = 3+9*a := h13.symm.trans hp1
    refine ⟨hb1,hca,?_⟩
    have ha01 : a = 0 ∨ a = 1 := by omega
    rcases ha01 with ha0 | ha1
    · simpa only [hp3,hb1,hca,ha0,Nat.mul_zero,Nat.mul_one,
        Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using he3
    · simpa only [hp3,hb1,hca,ha1,Nat.mul_one,
        Nat.reduceAdd,Nat.reduceMod] using he3
  have hcase6 : L = 6 → c = b ∧ nextColumns p L 3 = 2 := by
    intro h6
    have hcb' : c = b := by simpa only [h6,Nat.reduceSub,hl3] using hce
    have hs := ha.2.2.2.1 2 (by omega)
    have h23 : p 2 = p 3 := by simpa only [h6,Nat.reduceSub] using hs
    have hp3 : p 3 = 1+9*b := h23.symm.trans hp2
    refine ⟨hcb',?_⟩
    have hb01 : b = 0 ∨ b = 1 := by omega
    rcases hb01 with hb0 | hb1
    · simpa only [hp3,hcb',hb0,Nat.mul_zero,Nat.add_zero,
        Nat.reduceAdd,Nat.reduceMod] using he3
    · simpa only [hp3,hcb',hb1,Nat.mul_one,
        Nat.reduceAdd,Nat.reduceMod] using he3
  refine ⟨hL5,a,b,c,hab,hbb,hcb,hae,hbe,hce,?_,?_,?_,
    hmin',hmax',hcase5,hcase6⟩
  · simp only [hp0,hp1,hp2]
  · change [0,carry p 1,carry p 2,carry p 3] = [0,1,a,b]
    rw [hl1,hl2,hl3]
  · rw [hg,← hae,← hbe,← hce]

private theorem incoming_nine_twelve_thirteen_growing
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p)
    (hL : 4 ≤ L) (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 9) (h1 : nextColumns p L 1 = 12)
    (h2 : nextColumns p L 2 = 13) :
    7 ≤ L ∧
    [p 0,p 1,p 2] = [18,3,9] ∧
    [carry p 0,carry p 1,carry p 2,carry p 3] = [0,1,0,0] ∧
    [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] = [1,0,1,1] ∧
    nextColumns p L 3 ≤ 9 ∧
    carry (nextColumns p L) ((L+1)-3) = 0 ∧
    (L = 7 → nextColumns p L 3 % 2 = 0 ∧ nextColumns p L 3 ≤ 8) ∧
    (L = 8 → nextColumns p L 3 ≤ 8) := by
  obtain ⟨a,b,c,hab,hbb,hcb,hae,hbe,hce,hp0,hp1,hl1,hl2⟩ :=
    growing_nine_twelve_head p L ha hL hg h0 h1
  have ht2 : b = (p 2+c)/10 := by
    simpa only [Nat.reduceAdd,← hbe,← hce] using
      (high_transition p L 2 ha (by omega))
  have he2 : 13 = (p 2+a)%10+(3+9*a+b)%10 := by
    simpa only [Nat.reduceSub,h2,hp1,hl2,← hbe] using
      (growing_emission p L 2 ha (by omega) (by omega) hg)
  obtain ⟨ha0,hb1,hc1,hp2,hl3raw⟩ :=
    growing_nine_twelve_thirteen_third (p 2) a b c
      (ha.2.2.1 2 (by omega)) hab hbb hcb ht2 he2
  have hp1' : p 1 = 3 := by simpa only [ha0,Nat.mul_zero,Nat.add_zero] using hp1
  have hl2' : carry p 2 = 0 := hl2.trans ha0
  have hl3 : carry p 3 = 0 := by
    change (p 2+carry p 2)/10 = 0
    rw [hl2]
    exact hl3raw
  have hh1 : carry p (L-1) = 0 := hae.symm.trans ha0
  have hh2 : carry p (L-2) = 1 := hbe.symm.trans hb1
  have hh3 : carry p (L-3) = 1 := hce.symm.trans hc1
  have he3 : nextColumns p L 3 = p 3 % 10 := by
    simpa only [Nat.reduceSub,hl3,hp2,hh3,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod] using
      (growing_emission p L 3 ha (by omega) (by omega) hg)
  have hfourth : nextColumns p L 3 ≤ 9 := by
    rw [he3]
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 10))
  have hnot4 : L ≠ 4 := by
    intro h4
    have hs := ha.2.2.2.1 1 (by omega)
    have he : p 1 = p 2 := by simpa only [h4,Nat.reduceSub] using hs
    have he' : (3 : Nat) = 9 := by simpa only [hp1',hp2] using he
    omega
  have hnot5 : L ≠ 5 := by
    intro h5
    have hm := ha.2.2.2.2 2 (by omega) (by omega)
    have hm' : (9 : Nat) % 2 = 0 := by simpa only [hp2] using hm
    omega
  have hnot6 : L ≠ 6 := by
    intro h6
    have he : (0 : Nat) = 1 := by
      simpa only [h6,Nat.reduceSub,hl3] using hh3
    omega
  have hL7 : 7 ≤ L := by omega
  have ht3 : 1 = (p 3+carry p (L-4))/10 := by
    simpa only [Nat.reduceAdd,hh3] using (high_transition p L 3 ha (by omega))
  have hcase7 : L = 7 → nextColumns p L 3 % 2 = 0 ∧ nextColumns p L 3 ≤ 8 := by
    intro h7
    have hm := ha.2.2.2.2 3 (by omega) (by omega)
    have hp3b := ha.2.2.1 3 (by omega)
    have hq : 1 = p 3 / 10 := by
      simpa only [h7,Nat.reduceSub,hl3,Nat.add_zero] using ht3
    constructor <;> omega
  have hcase8 : L = 8 → nextColumns p L 3 ≤ 8 := by
    intro h8
    have hp3b := ha.2.2.1 3 (by omega)
    have hl4 : carry p 4 = p 3 / 10 := by
      change (p 3+carry p 3)/10 = p 3 / 10
      rw [hl3,Nat.add_zero]
    have hq : 1 = (p 3+carry p 4)/10 := by
      simpa only [h8,Nat.reduceSub] using ht3
    omega
  have hcut : carry (nextColumns p L) ((L+1)-3) = 0 := by
    simpa only [Nat.reduceAdd] using
      (GrowingNineUpperCutBoundary.growing_nine_zero_low_upper_one_forces_next_upper_zero
        p L ha hg 2 (by omega) hp2 hl3 hh3)
  refine ⟨hL7,?_,?_,?_,hfourth,hcut,hcase7,hcase8⟩
  · simp only [hp0,hp1',hp2]
  · change [0,carry p 1,carry p 2,carry p 3] = [0,1,0,0]
    rw [hl1,hl2',hl3]
  · rw [hg,hh1,hh2,hh3]

/-- Complete SAME actual predecessor cover; no incoming mode or bit is omitted. -/
theorem actual196_nine_twelve_four_thirteen_incoming_cover
    (k W : Nat) (d : Nat → Nat) (u : Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W) (hu : u ≤ 1)
    (h0 : columnSum d W 0 = 9) (h1 : columnSum d W 1 = 12)
    (h2 : columnSum d W 2 = 4+9*u) :
    k-1 < k ∧ 6 ≤ W ∧ 5 ≤ k ∧ ∃ p : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) p L ∧
      Admissible L (columnSum p L) ∧ 5 ≤ L ∧ L ≤ W ∧
      nextWidth (columnSum p L) L = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum p L) L i = columnSum d W i) ∧
      ((carry (columnSum p L) L = 0 ∧ L = W ∧ 6 ≤ L ∧
        [columnSum p L 0,columnSum p L 1,columnSum p L 2] = [4,16,1+5*u] ∧
        [carry (columnSum p L) 0,carry (columnSum p L) 1,
         carry (columnSum p L) 2,carry (columnSum p L) 3] = [0,0,1,0] ∧
        [carry (columnSum p L) L,carry (columnSum p L) (L-1),
         carry (columnSum p L) (L-2),carry (columnSum p L) (L-3)] = [0,1,0,1-u] ∧
        (L = 6 → u = 1) ∧ (u = 0 → columnSum d W 3 ≤ 17)) ∨
       (carry (columnSum p L) L = 1 ∧ L+1 = W ∧ L = W-1 ∧ L < W ∧
        ((u = 0 ∧ ∃ a b c : Nat,
          a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧
          a = carry (columnSum p L) (L-1) ∧
          b = carry (columnSum p L) (L-2) ∧
          c = carry (columnSum p L) (L-3) ∧
          [columnSum p L 0,columnSum p L 1,columnSum p L 2] = [18,3+9*a,1+9*b] ∧
          [carry (columnSum p L) 0,carry (columnSum p L) 1,
           carry (columnSum p L) 2,carry (columnSum p L) 3] = [0,1,a,b] ∧
          [carry (columnSum p L) L,carry (columnSum p L) (L-1),
           carry (columnSum p L) (L-2),carry (columnSum p L) (L-3)] = [1,a,b,c] ∧
          1-b ≤ columnSum d W 3 ∧ columnSum d W 3 ≤ 11-b ∧
          (L = 5 → b = 1 ∧ c = a ∧ columnSum d W 3 = 4) ∧
          (L = 6 → c = b ∧ columnSum d W 3 = 2)) ∨
         (u = 1 ∧ 7 ≤ L ∧ 8 ≤ W ∧ 9 ≤ k ∧
          [columnSum p L 0,columnSum p L 1,columnSum p L 2] = [18,3,9] ∧
          [carry (columnSum p L) 0,carry (columnSum p L) 1,
           carry (columnSum p L) 2,carry (columnSum p L) 3] = [0,1,0,0] ∧
          [carry (columnSum p L) L,carry (columnSum p L) (L-1),
           carry (columnSum p L) (L-2),carry (columnSum p L) (L-3)] = [1,0,1,1] ∧
          columnSum d W 3 ≤ 9 ∧ carry (columnSum d W) (W-3) = 0 ∧
          (L = 7 → columnSum d W 3 % 2 = 0 ∧ columnSum d W 3 ≤ 8) ∧
          (L = 8 → columnSum d W 3 ≤ 8))))) := by
  have hkpos := actual_positive_clock k W d hcanon hW
  have hclock := canonical_clock_width_upper k W d hcanon
  obtain ⟨p,L,hp,hpa,hL,hpnext,hpjoin⟩ :=
    actual_predecessor k W d hkpos hcanon hW
  have ep0 := (hpjoin 0 (by omega)).trans h0
  have ep1 := (hpjoin 1 (by omega)).trans h1
  have ep2 := (hpjoin 2 (by omega)).trans h2
  by_cases hpng : carry (columnSum p L) L = 0
  · have hLW : L = W := by
      simpa only [nextWidth,if_pos hpng] using hpnext
    obtain ⟨hL6,hpcols,hplow,hphigh,hcase6,hfourth⟩ :=
      incoming_nine_twelve_nongrowing (columnSum p L) L u hpa hL hu hpng
        ep0 ep1 ep2
    have hfourthCurrent : u = 0 → columnSum d W 3 ≤ 17 := by
      intro hu0
      rw [← hpjoin 3 (by omega)]
      exact hfourth hu0
    refine ⟨by omega,by omega,by omega,p,L,hp,hpa,by omega,by omega,
      hpnext,hpjoin,?_⟩
    exact Or.inl ⟨hpng,hLW,hL6,hpcols,hplow,hphigh,hcase6,hfourthCurrent⟩
  · have hbit := carry_bounded (columnSum p L) L hpa.2.2.1 L (Nat.le_refl L)
    have hpg : carry (columnSum p L) L = 1 := by omega
    have hLW : L+1 = W := by
      simpa only [nextWidth,if_neg hpng] using hpnext
    have hu01 : u = 0 ∨ u = 1 := by omega
    rcases hu01 with hu0 | hu1
    · have ep2' : nextColumns (columnSum p L) L 2 = 4 := by
        simpa only [hu0,Nat.mul_zero,Nat.add_zero] using ep2
      obtain ⟨hL5,a,b,c,hab,hbb,hcb,hae,hbe,hce,hpcols,hplow,hphigh,
        hmin,hmax,hcase5,hcase6⟩ :=
        incoming_nine_twelve_four_growing (columnSum p L) L hpa hL hpg
          ep0 ep1 ep2'
      have hminCurrent : 1-b ≤ columnSum d W 3 := by
        rw [← hpjoin 3 (by omega)]
        exact hmin
      have hmaxCurrent : columnSum d W 3 ≤ 11-b := by
        rw [← hpjoin 3 (by omega)]
        exact hmax
      have hcaseCurrent5 : L = 5 → b = 1 ∧ c = a ∧ columnSum d W 3 = 4 := by
        intro h5
        obtain ⟨hb1,hca,he⟩ := hcase5 h5
        refine ⟨hb1,hca,?_⟩
        rw [← hpjoin 3 (by omega)]
        exact he
      have hcaseCurrent6 : L = 6 → c = b ∧ columnSum d W 3 = 2 := by
        intro h6
        obtain ⟨hcb',he⟩ := hcase6 h6
        refine ⟨hcb',?_⟩
        rw [← hpjoin 3 (by omega)]
        exact he
      refine ⟨by omega,by omega,by omega,p,L,hp,hpa,hL5,by omega,
        hpnext,hpjoin,?_⟩
      exact Or.inr ⟨hpg,hLW,by omega,by omega,Or.inl
        ⟨hu0,a,b,c,hab,hbb,hcb,hae,hbe,hce,hpcols,hplow,hphigh,
         hminCurrent,hmaxCurrent,hcaseCurrent5,hcaseCurrent6⟩⟩
    · have ep2' : nextColumns (columnSum p L) L 2 = 13 := by
        simpa only [hu1,Nat.mul_one,Nat.reduceAdd] using ep2
      obtain ⟨hL7,hpcols,hplow,hphigh,hfourth,hcut,hcase7,hcase8⟩ :=
        incoming_nine_twelve_thirteen_growing (columnSum p L) L hpa hL hpg
          ep0 ep1 ep2'
      have hfourthCurrent : columnSum d W 3 ≤ 9 := by
        rw [← hpjoin 3 (by omega)]
        exact hfourth
      have hcutSource : carry (nextColumns (columnSum p L) L) (W-3) = 0 := by
        simpa only [hLW] using hcut
      have hcutJoin := carry_congr_upto
        (nextColumns (columnSum p L) L) (columnSum d W) W hpjoin
        (W-3) (Nat.sub_le W 3)
      have hcutCurrent : carry (columnSum d W) (W-3) = 0 :=
        hcutJoin.symm.trans hcutSource
      have hcaseCurrent7 : L = 7 →
          columnSum d W 3 % 2 = 0 ∧ columnSum d W 3 ≤ 8 := by
        intro h7
        obtain ⟨heven,hbound⟩ := hcase7 h7
        constructor
        · rw [← hpjoin 3 (by omega)]
          exact heven
        · rw [← hpjoin 3 (by omega)]
          exact hbound
      have hcaseCurrent8 : L = 8 → columnSum d W 3 ≤ 8 := by
        intro h8
        rw [← hpjoin 3 (by omega)]
        exact hcase8 h8
      refine ⟨by omega,by omega,by omega,p,L,hp,hpa,by omega,by omega,
        hpnext,hpjoin,?_⟩
      exact Or.inr ⟨hpg,hLW,by omega,by omega,Or.inr
        ⟨hu1,hL7,by omega,by omega,hpcols,hplow,hphigh,hfourthCurrent,
         hcutCurrent,hcaseCurrent7,hcaseCurrent8⟩⟩

/-- A compact actual-width consequence of the complete SAME predecessor cover. -/
theorem actual196_nine_twelve_four_thirteen_width_constraints
    (k W : Nat) (d : Nat → Nat) (u : Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W) (hu : u ≤ 1)
    (h0 : columnSum d W 0 = 9) (h1 : columnSum d W 1 = 12)
    (h2 : columnSum d W 2 = 4+9*u) :
    6 ≤ W ∧ 5 ≤ k ∧ (W = 6 → u = 1 ∨ columnSum d W 3 = 4) := by
  obtain ⟨_hk,hW6,hk5,p,L,_hp,_hpa,_hL,_hle,_hnext,_hjoin,hmode⟩ :=
    actual196_nine_twelve_four_thirteen_incoming_cover k W d u hcanon hW hu h0 h1 h2
  refine ⟨hW6,hk5,?_⟩
  intro h6
  rcases hmode with hng | hg
  · rcases hng with ⟨_hng,hLW,_hL6,_hpc,_hpl,_hph,hcase6,_hfourth⟩
    exact Or.inl (hcase6 (by omega))
  · rcases hg with ⟨_hg,hLW,_hpred,_hlt,hlow | hhigh⟩
    · rcases hlow with ⟨_hu0,a,b,c,_ha,_hb,_hc,_hae,_hbe,_hce,
        _hpc,_hpl,_hph,_hmin,_hmax,hcase5,_hcase6⟩
      exact Or.inr ((hcase5 (by omega)).2.2)
    · exact Or.inl hhigh.1

end P196.Actual196NongrowthAdjacency.NineTwelveFourThirteenIncomingCover

#print axioms P196.Actual196NongrowthAdjacency.NineTwelveFourThirteenIncomingCover.actual196_nine_twelve_four_thirteen_incoming_cover
#print axioms P196.Actual196NongrowthAdjacency.NineTwelveFourThirteenIncomingCover.actual196_nine_twelve_four_thirteen_width_constraints
