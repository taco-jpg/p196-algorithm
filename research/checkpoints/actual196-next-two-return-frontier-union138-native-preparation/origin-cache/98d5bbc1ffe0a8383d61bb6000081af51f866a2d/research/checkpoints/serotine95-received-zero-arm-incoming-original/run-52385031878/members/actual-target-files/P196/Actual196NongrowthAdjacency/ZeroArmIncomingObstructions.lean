import P196.Foundations.LychrelDigitSums
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
SOURCE_ONLY_UNCOMPILED. Two physical incoming obstructions for the
reserved zero-arm continuation. Twelve utility declarations are literal
donor reuse without new credit. The new proofs use direct bounded carry
equations, without enumeration or an assertion of orbit occurrence.
-/

namespace P196.Actual196NongrowthAdjacency.ZeroArmIncomingObstructions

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

/-- The exterior [10,13,14,0] admits neither incoming width branch. -/
theorem no_admissible_into_ten_thirteen_fourteen_zero
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 10) (h1 : nextColumns p L 1 = 13)
    (h2 : nextColumns p L 2 = 14) (h3 : nextColumns p L 3 = 0) :
    False := by
  by_cases hng : carry p L = 0
  · have hh0 : carry p (L-0) = 0 := by
      simpa only [Nat.sub_zero] using hng
    obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 10 _ _
      (ng_cell p L 0 0 0 10 ha (by omega) hng rfl hh0 h0)
    have hh1' : carry p (L-1) = 0 := by
      simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1
    obtain ⟨hp1,hl2,hh2⟩ := ng_zero_zero _ 13 _ _
      (ng_cell p L 1 0 0 13 ha (by omega) hng hl1 hh1' h1)
    have hh2' : carry p (L-2) = 1 := by
      simpa only [Nat.reduceAdd,Nat.reduceMod] using hh2
    have hc2 := ng_cell p L 2 0 1 14 ha (by omega) hng hl2 hh2' h2
    change NgCell (p 2) 0 1 14 (carry p 3) (carry p (L-3)) at hc2
    rcases hc2 with ⟨hx2,hl3b,hh3b,he2,ht2,hv2⟩
    have hl3 : carry p 3 = 1 := by omega
    have hh3 : carry p (L-3) = 0 := by omega
    have hc3 := ng_cell p L 3 1 0 0 ha (by omega) hng hl3 hh3 h3
    rcases hc3 with ⟨hx3,hl4b,hh4b,he3,ht3,hv3⟩
    omega
  · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    have hhead := growing_head p L 10 ha hg h0
    rcases hhead with ⟨hx0,hl1b,hh1b,he0,ht0⟩
    have hp0 : p 0 = 9 := by omega
    have hl1 : carry p 1 = 0 := by omega
    have hh1 : carry p (L-1) = 1 := by omega
    have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
    simp only [Nat.reduceSub,hp0,hl1,hh1,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod,h1] at he1
    have hmod := Nat.mod_lt (p 1) (by decide : 0 < 10)
    omega

private theorem one_six_second_scalar
    (x a b : Nat) (_hx : x ≤ 18) (_ha : a ≤ 1) (_hb : b ≤ 1)
    (_ht : a = (x+b)/10)
    (_he : 6 = (x+1)%10 + (10+a)%10) :
    x = 5+9*a := by omega

private theorem one_six_twelve_third_scalar
    (x a b c : Nat) (_hx : x ≤ 18)
    (_ha : a ≤ 1) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (_ht : b = (x+c)/10)
    (_he : 12 = (x+a)%10 + (5+9*a+b)%10) :
    x = 7+9*b := by omega

/-- Incoming [1,6,12] has fourth column at most17. -/
theorem admissible_one_six_twelve_fourth_le_seventeen
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 1) (h1 : nextColumns p L 1 = 6)
    (h2 : nextColumns p L 2 = 12) :
    nextColumns p L 3 ≤ 17 := by
  have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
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
  have hab : a ≤ 1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hbb : b ≤ 1 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hcb : c ≤ 1 := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have hx1 := ha.2.2.1 1 (by omega)
  have hx2 := ha.2.2.1 2 (by omega)
  have hback1 := high_transition p L 1 ha (by omega)
  change a = (p 1+b)/10 at hback1
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 = (p 1+carry p 1)%10+(p 0+a)%10 at he1
  rw [h1,hp0,hl1] at he1
  have hp1 := one_six_second_scalar (p 1) a b hx1 hab hbb hback1 he1
  have hl2 : carry p 2 = a := by
    change (p 1+carry p 1)/10 = a
    rw [hp1,hl1]
    omega
  have hback2 := high_transition p L 2 ha (by omega)
  change b = (p 2+c)/10 at hback2
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 = (p 2+carry p 2)%10+(p 1+b)%10 at he2
  rw [h2,hp1,hl2] at he2
  have hp2 := one_six_twelve_third_scalar (p 2) a b c hx2 hab hbb hcb hback2 he2
  have hl3 : carry p 3 = b := by
    change (p 2+carry p 2)/10 = b
    rw [hp2,hl2]
    omega
  have he3 := growing_emission p L 3 ha (by decide) (by omega) hg
  change nextColumns p L 3 = (p 3+carry p 3)%10+(p 2+c)%10 at he3
  rw [hp2,hl3] at he3
  have hmod := Nat.mod_lt (p 3+b) (by decide : 0 < 10)
  have hright : (7+9*b+c)%10 ≤ 8 := by omega
  omega

/-- The local obstruction is transported through the actual preceding row. -/
theorem actual196_ten_thirteen_fourteen_zero_impossible
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 13)
    (h2 : columnSum d W 2 = 14) (h3 : columnSum d W 3 = 0) :
    False := by
  obtain ⟨p,L,hp,ha,hL,hnext,hjoin⟩ := actual_predecessor
    k W d (actual_positive_clock k W d hcanon hW) hcanon hW
  exact no_admissible_into_ten_thirteen_fourteen_zero (columnSum p L) L ha hL
    ((hjoin 0 (by omega)).trans h0) ((hjoin 1 (by omega)).trans h1)
    ((hjoin 2 (by omega)).trans h2) ((hjoin 3 (by omega)).trans h3)

/-- Actual [1,6,12,18] is excluded by the stronger fourth-column bound. -/
theorem actual196_one_six_twelve_fourth_le_seventeen
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 1) (h1 : columnSum d W 1 = 6)
    (h2 : columnSum d W 2 = 12) :
    columnSum d W 3 ≤ 17 := by
  obtain ⟨p,L,hp,ha,hL,hnext,hjoin⟩ := actual_predecessor
    k W d (actual_positive_clock k W d hcanon hW) hcanon hW
  have hbound := admissible_one_six_twelve_fourth_le_seventeen (columnSum p L) L ha hL
    ((hjoin 0 (by omega)).trans h0) ((hjoin 1 (by omega)).trans h1)
    ((hjoin 2 (by omega)).trans h2)
  rw [hjoin 3 (by omega)] at hbound
  exact hbound

/-- The retained c≤b correlation forces equality when the second column is13. -/
theorem actual196_ten_thirteen_zero_arm_selector
    (k W b c : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (hb : b ≤ 1) (hc : c ≤ 1) (hcb : c ≤ b)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 13)
    (h2 : columnSum d W 2 = 5+9*b) (h3 : columnSum d W 3 = 9*c) :
    b = c := by
  by_cases hneq : b = c
  · exact hneq
  apply False.elim
  have hb1 : b = 1 := by omega
  have hc0 : c = 0 := by omega
  exact actual196_ten_thirteen_fourteen_zero_impossible k W d hcanon hW h0 h1
    (by simpa only [hb1,Nat.mul_one,Nat.reduceAdd] using h2)
    (by simpa only [hc0,Nat.mul_zero] using h3)

end P196.Actual196NongrowthAdjacency.ZeroArmIncomingObstructions

#print axioms P196.Actual196NongrowthAdjacency.ZeroArmIncomingObstructions.no_admissible_into_ten_thirteen_fourteen_zero
#print axioms P196.Actual196NongrowthAdjacency.ZeroArmIncomingObstructions.admissible_one_six_twelve_fourth_le_seventeen
#print axioms P196.Actual196NongrowthAdjacency.ZeroArmIncomingObstructions.actual196_ten_thirteen_fourteen_zero_impossible
#print axioms P196.Actual196NongrowthAdjacency.ZeroArmIncomingObstructions.actual196_one_six_twelve_fourth_le_seventeen
#print axioms P196.Actual196NongrowthAdjacency.ZeroArmIncomingObstructions.actual196_ten_thirteen_zero_arm_selector
