import P196.Foundations.LychrelDigitSums
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction
import P196.Actual196NongrowthAdjacency.OneSixHighThirdIncomingBound
import P196.Actual196NongrowthAdjacency.OneSixFourteenEightIncoming

/-!
SOURCE_ONLY_UNCOMPILED. Candidate exclusion of the retained actual [1,6,14,8]
return boundary. Both Task32 predecessor arms are retained until separately
excluded. The high arm uses the SAME actual nongrowing predecessors and the
existing one-six high-third bound. No occurrence, universal cycle, original196
entry or complete P196 resolution is asserted. Thirteen utility declarations
are literal reuse from Task31; the source has not yet passed Lean compilation.
-/

namespace P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction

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

private theorem growing_two_thirteen_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 2) (h1 : nextColumns p L 1 = 13) :
    False := by
  obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 2 (by decide) (by decide)
    (growing_head p L 2 ha hg h0)
  have hh1b := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  simp only [Nat.reduceSub,hp0,hl1,Nat.reduceAdd,h1] at he1
  have hmod := Nat.mod_lt (p 1+1) (by decide : 0 < 10)
  have hright : (11+carry p (L-1))%10 ≤ 2 := by omega
  omega


private theorem growing_ten_second_le_nine
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (hg : carry p L = 1) (h0 : nextColumns p L 0 = 10) :
    nextColumns p L 1 ≤ 9 := by
  rcases growing_head p L 10 ha hg h0 with ⟨hx0,hl1b,hh1b,he0,ht0⟩
  have hp0 : p 0 = 9 := by omega
  have hl1 : carry p 1 = 0 := by omega
  have hh1 : carry p (L-1) = 1 := by omega
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  simp only [Nat.reduceSub,hp0,hl1,hh1,Nat.add_zero,
    Nat.reduceAdd,Nat.reduceMod] at he1
  have hmod := Nat.mod_lt (p 1) (by decide : 0 < 10)
  omega

private theorem growing_ten_five_eighteen_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 10) (h1 : nextColumns p L 1 = 5)
    (h2 : nextColumns p L 2 = 18) : False := by
  rcases growing_head p L 10 ha hg h0 with ⟨hx0,hl1b,hh1b,he0,ht0⟩
  have hp0 : p 0 = 9 := by omega
  have hl1 : carry p 1 = 0 := by omega
  have hh1 : carry p (L-1) = 1 := by omega
  have hh2b := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hx1 := ha.2.2.1 1 (by omega)
  have hb1 := high_transition p L 1 ha (by omega)
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  simp only [Nat.reduceSub,hp0,hl1,hh1,Nat.add_zero,
    Nat.reduceAdd,Nat.reduceMod,h1] at he1
  have hp1 : p 1 = 15 := by
    have hb : 1 = (p 1 + carry p (L-2))/10 := by
      simpa only [Nat.reduceAdd,hh1] using hb1
    omega
  have hl2 : carry p 2 = 1 := by
    change (p 1 + carry p 1)/10 = 1
    rw [hp1,hl1]
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 =
    (p 2 + carry p 2)%10 + (p 1 + carry p (L-2))%10 at he2
  rw [h2,hp1,hl2] at he2
  have hm := Nat.mod_lt (p 2+1) (by decide : 0 < 10)
  have hr : (15+carry p (L-2))%10 ≤ 6 := by omega
  omega

private theorem incoming_ten_five_eighteen_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 10) (h1 : nextColumns p L 1 = 5)
    (h2 : nextColumns p L 2 = 18) : False := by
  by_cases hng : carry p L = 0
  · have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
    obtain ⟨_hp0,hl1,hh1⟩ := ng_zero_zero _ 10 _ _
      (ng_cell p L 0 0 0 10 ha (by omega) hng rfl hh0 h0)
    have hh1' : carry p (L-1) = 0 := by
      simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1
    obtain ⟨_hp1,hl2,hh2⟩ := ng_zero_zero _ 5 _ _
      (ng_cell p L 1 0 0 5 ha (by omega) hng hl1 hh1' h1)
    have hh2' : carry p (L-2) = 1 := by
      simpa only [Nat.reduceAdd,Nat.reduceMod] using hh2
    have cell := ng_cell p L 2 0 1 18 ha (by omega) hng hl2 hh2' h2
    rcases cell with ⟨hx,ha1,hb1,hl,hh,he⟩
    omega
  · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    exact growing_ten_five_eighteen_impossible p L ha _hL (by omega) h0 h1 h2

private theorem five_seven_second_scalar
    (x a b : Nat) (hx : x ≤ 18) (_ha : a ≤ 1) (hb : b ≤ 1)
    (hback : a = (x+b)/10)
    (hemit : 7 = (x+1)%10+(14+a)%10) :
    x = 2+9*a := by omega

private theorem five_seven_nine_third_scalar
    (x a b c : Nat) (hx : x ≤ 18)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hback : b = (x+c)/10)
    (hemit : 9 = (x+a)%10+(2+9*a+b)%10) :
    x = 7+9*b := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl <;> omega

private theorem growing_five_seven_nine_four_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 5) (h1 : nextColumns p L 1 = 7)
    (h2 : nextColumns p L 2 = 9) (h3 : nextColumns p L 3 = 4) : False := by
  obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 5 (by decide) (by decide)
    (growing_head p L 5 ha hg h0)
  let a := carry p (L-1)
  let b := carry p (L-2)
  let c := carry p (L-3)
  have hab : a ≤ 1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hbb : b ≤ 1 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hcb : c ≤ 1 := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have hx1 := ha.2.2.1 1 (by omega)
  have hx2 := ha.2.2.1 2 (by omega)
  have hb1 := high_transition p L 1 ha (by omega)
  change a = (p 1+b)/10 at hb1
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 = (p 1+carry p 1)%10+(p 0+a)%10 at he1
  rw [h1,hp0,hl1] at he1
  have hp1 := five_seven_second_scalar (p 1) a b hx1 hab hbb hb1 he1
  have hl2 : carry p 2 = a := by
    change (p 1+carry p 1)/10 = a
    rw [hp1,hl1]
    omega
  have hb2 := high_transition p L 2 ha (by omega)
  change b = (p 2+c)/10 at hb2
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 = (p 2+carry p 2)%10+(p 1+b)%10 at he2
  rw [h2,hp1,hl2] at he2
  have hp2 := five_seven_nine_third_scalar (p 2) a b c hx2 hab hbb hcb hb2 he2
  have he3 := growing_emission p L 3 ha (by decide) (by omega) hg
  change nextColumns p L 3 = (p 3+carry p 3)%10+(p 2+c)%10 at he3
  rw [h3,hp2] at he3
  have hr : 6 ≤ (7+9*b+c)%10 := by
    have hb01 : b = 0 ∨ b = 1 := by omega
    rcases hb01 with hbZero | hbOne
    · rw [hbZero]
      omega
    · rw [hbOne]
      omega
  omega


/-- Any actual [2,13] prefix has third column at most eleven. -/
theorem actual196_two_thirteen_third_le_eleven
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 2) (h1 : columnSum d W 1 = 13) :
    columnSum d W 2 ≤ 11 := by
  have hk := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hcanP,ha,hL,hnext,hjoin⟩ :=
    actual_predecessor k W d hk hcanon hW
  have ho0 := (hjoin 0 (by omega)).trans h0
  have ho1 := (hjoin 1 (by omega)).trans h1
  have hng : carry (columnSum p L) L = 0 := by
    by_cases hn : carry (columnSum p L) L = 0
    · exact hn
    · have hb := carry_bounded (columnSum p L) L ha.2.2.1 L (Nat.le_refl L)
      exact False.elim (growing_two_thirteen_impossible (columnSum p L) L ha hL
        (by omega) ho0 ho1)
  have hLW : L = W := by
    simpa only [nextWidth,if_pos hng] using hnext
  subst L
  let q := columnSum p W
  have hh0 : carry q (W-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 2 _ _
    (ng_cell q W 0 0 0 2 ha (by omega) hng rfl hh0 ho0)
  have hh1' : carry q (W-1) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_zero _ 13 _ _
    (ng_cell q W 1 0 0 13 ha (by omega) hng hl1 hh1' ho1)
  have hh2' : carry q (W-2) = 1 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh2
  have hp0' : columnSum p W 0 = 1 := by
    simpa only [Nat.reduceDiv] using hp0
  have hp1' : columnSum p W 1 = 6 := by
    simpa only [Nat.reduceDiv] using hp1
  have hcap := (OneSixHighThirdIncomingBound.actual196_one_six_high_third_bounds
    (k-1) W p hcanP hW hp0' hp1').1
  have hc := ng_cell q W 2 0 1 (columnSum d W 2)
    ha (by omega) hng hl2 hh2' (hjoin 2 (by omega))
  rcases hc with ⟨hx,ha1,hb1,hl,hh,he⟩
  change q 2 ≤ 15 at hcap
  omega

/-- The low-second arm has no physical incoming predecessor. -/
theorem actual196_ten_five_eighteen_impossible
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 5)
    (h2 : columnSum d W 2 = 18) : False := by
  have hk := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,_hcanP,ha,hL,_hnext,hjoin⟩ :=
    actual_predecessor k W d hk hcanon hW
  exact incoming_ten_five_eighteen_impossible (columnSum p L) L ha hL
    ((hjoin 0 (by omega)).trans h0) ((hjoin 1 (by omega)).trans h1)
    ((hjoin 2 (by omega)).trans h2)

private theorem incoming_five_seven_nine_four_profile
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 5) (h1 : nextColumns p L 1 = 7)
    (h2 : nextColumns p L 2 = 9) (h3 : nextColumns p L 3 = 4) :
    carry p L = 0 ∧ p 0 = 2 ∧ p 1 = 13 ∧ p 2 = 14 := by
  have hng : carry p L = 0 := by
    by_cases hn : carry p L = 0
    · exact hn
    · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
      exact False.elim (growing_five_seven_nine_four_impossible p L ha _hL
        (by omega) h0 h1 h2 h3)
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 5 _ _
    (ng_cell p L 0 0 0 5 ha (by omega) hng rfl hh0 h0)
  have hh1' : carry p (L-1) = 1 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1
  have hc1 := ng_cell p L 1 0 1 7 ha (by omega) hng hl1 hh1' h1
  have hs1 : p 1 = 13 ∧ carry p 2 = 1 ∧ carry p (L-2) = 1 := by
    rcases hc1 with ⟨hx,ha1,hb1,hl,hh,he⟩
    have hp1 : p 1 = 13 := by omega
    have hl2 : carry p 2 = 1 := by
      simpa only [hp1,Nat.reduceAdd,Nat.reduceDiv] using hl
    have he' : 26 + 1 = 26 + carry p (L-2) := by
      simpa only [hp1,Nat.reduceAdd,hl2,Nat.reduceMul] using he
    exact ⟨hp1,hl2,(Nat.add_left_cancel he').symm⟩
  have hc2 := ng_cell p L 2 1 1 9 ha (by omega) hng hs1.2.1 hs1.2.2 h2
  have hp2 : p 2 = 14 := by
    rcases hc2 with ⟨hx,ha1,hb1,hl,hh,he⟩
    omega
  exact ⟨hng,by simpa only [Nat.reduceDiv] using hp0,hs1.1,hp2⟩

private theorem actual196_five_seven_nine_four_impossible
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 5) (h1 : columnSum d W 1 = 7)
    (h2 : columnSum d W 2 = 9) (h3 : columnSum d W 3 = 4) : False := by
  have hk := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hcanP,ha,hL,hnext,hjoin⟩ :=
    actual_predecessor k W d hk hcanon hW
  obtain ⟨hng,hp0,hp1,hp2⟩ := incoming_five_seven_nine_four_profile
    (columnSum p L) L ha hL
    ((hjoin 0 (by omega)).trans h0) ((hjoin 1 (by omega)).trans h1)
    ((hjoin 2 (by omega)).trans h2) ((hjoin 3 (by omega)).trans h3)
  have hLW : L = W := by
    simpa only [nextWidth,if_pos hng] using hnext
  subst L
  have hcap := actual196_two_thirteen_third_le_eleven (k-1) W p hcanP hW hp0 hp1
  omega

private theorem incoming_ten_fourteen_eighteen_nine_profile
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 10) (h1 : nextColumns p L 1 = 14)
    (h2 : nextColumns p L 2 = 18) (h3 : nextColumns p L 3 = 9) :
    carry p L = 0 ∧ p 0 = 5 ∧ p 1 = 7 ∧ p 2 = 9 ∧ p 3 = 4 := by
  have hng : carry p L = 0 := by
    by_cases hn : carry p L = 0
    · exact hn
    · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
      have hcap := growing_ten_second_le_nine p L ha _hL (by omega) h0
      omega
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 10 _ _
    (ng_cell p L 0 0 0 10 ha (by omega) hng rfl hh0 h0)
  have hh1' : carry p (L-1) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_zero _ 14 _ _
    (ng_cell p L 1 0 0 14 ha (by omega) hng hl1 hh1' h1)
  have hh2' : carry p (L-2) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh2
  obtain ⟨hp2,hl3,hh3⟩ := ng_zero_zero _ 18 _ _
    (ng_cell p L 2 0 0 18 ha (by omega) hng hl2 hh2' h2)
  have hh3' : carry p (L-3) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh3
  obtain ⟨hp3,_hl4,_hh4⟩ := ng_zero_zero _ 9 _ _
    (ng_cell p L 3 0 0 9 ha (by omega) hng hl3 hh3' h3)
  exact ⟨hng,by simpa only [Nat.reduceDiv] using hp0,
    by simpa only [Nat.reduceDiv] using hp1,
    by simpa only [Nat.reduceDiv] using hp2,
    by simpa only [Nat.reduceDiv] using hp3⟩

/-- The high-second arm reaches an actual [2,13,14] contradiction. -/
theorem actual196_ten_fourteen_eighteen_nine_impossible
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 14)
    (h2 : columnSum d W 2 = 18) (h3 : columnSum d W 3 = 9) : False := by
  have hk := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hcanP,ha,hL,hnext,hjoin⟩ :=
    actual_predecessor k W d hk hcanon hW
  obtain ⟨hng,hp0,hp1,hp2,hp3⟩ := incoming_ten_fourteen_eighteen_nine_profile
    (columnSum p L) L ha hL
    ((hjoin 0 (by omega)).trans h0) ((hjoin 1 (by omega)).trans h1)
    ((hjoin 2 (by omega)).trans h2) ((hjoin 3 (by omega)).trans h3)
  have hLW : L = W := by
    simpa only [nextWidth,if_pos hng] using hnext
  subst L
  exact actual196_five_seven_nine_four_impossible (k-1) W p hcanP hW hp0 hp1 hp2 hp3

/-- Both immediate-predecessor arms of actual [1,6,14,8] are impossible. -/
theorem actual196_one_six_fourteen_eight_impossible
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 1) (h1 : columnSum d W 1 = 6)
    (h2 : columnSum d W 2 = 14) (h3 : columnSum d W 3 = 8) : False := by
  obtain ⟨hW6,_hk,_hless,p,a,ha,hcanP,_haP,_hg,_hnext,_hjoin,hpre,_hlow,_hhigh⟩ :=
    OneSixFourteenEightIncoming.actual196_one_six_fourteen_eight_incoming
      k W d hcanon hW h0 h1 h2 h3
  have hp := hpre
  simp only [List.cons.injEq,and_true] at hp
  have ha01 : a = 0 ∨ a = 1 := by omega
  rcases ha01 with rfl | rfl
  · have hp1 : columnSum p (W-1) 1 = 5 := by
      simpa only [Nat.reduceMul,Nat.reduceAdd] using hp.2.1
    exact actual196_ten_five_eighteen_impossible (k-1) (W-1) p hcanP
      (by omega) hp.1 hp1 hp.2.2.1
  · have hp1 : columnSum p (W-1) 1 = 14 := by
      simpa only [Nat.reduceMul,Nat.reduceAdd] using hp.2.1
    exact actual196_ten_fourteen_eighteen_nine_impossible (k-1) (W-1) p hcanP
      (by omega) hp.1 hp1 hp.2.2.1 hp.2.2.2

end P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction

#print axioms P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction.actual196_two_thirteen_third_le_eleven
#print axioms P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction.actual196_ten_five_eighteen_impossible
#print axioms P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction.actual196_ten_fourteen_eighteen_nine_impossible
#print axioms P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction.actual196_one_six_fourteen_eight_impossible
