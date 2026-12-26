import P196.Foundations.LychrelDigitSums
import P196.Actual196NongrowthAdjacency.GrowingNineUpperCutBoundary
import P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal

namespace P196.Actual196NongrowthAdjacency.TenTwelveElevenNineIncomingProfile

open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! Necessary incoming constraints for the actual [10,12,11,9] branch.
The original first-edge endpoint is retained byte-for-byte.  The new endpoint
forces the preceding growth and removes the fourth14 case using the accepted
SAME-row growing-nine boundary.  It does not exclude the remaining branch or
assert that this prefix occurs on the orbit of 196. -/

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

private theorem actual_nongrowing_pullback
    (k W : Nat) (d : Nat → Nat) (x0 x1 x2 x3 : Nat)
    (P : (Nat → Nat) → Nat → Prop)
    (hk : 0 < k) (hc : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = x0) (h1 : columnSum d W 1 = x1)
    (h2 : columnSum d W 2 = x2) (h3 : columnSum d W 3 = x3)
    (himage : ∀ (p : Nat → Nat) (L : Nat), Admissible L p → 4 ≤ L →
      nextColumns p L 0 = x0 → nextColumns p L 1 = x1 →
      nextColumns p L 2 = x2 → nextColumns p L 3 = x3 →
      carry p L = 0 ∧ P p L) :
    ∃ a : Nat → Nat,
      Canonical (orbit 196 (k-1)) a W ∧
      Admissible W (columnSum a W) ∧
      carry (columnSum a W) W = 0 ∧
      nextWidth (columnSum a W) W = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum a W) W i = columnSum d W i) ∧
      P (columnSum a W) W := by
  obtain ⟨a, L, hprev, ha, hL, hstep, he⟩ :=
    actual_predecessor k W d hk hc hW
  obtain ⟨hng, hP⟩ := himage (columnSum a L) L ha hL
    ((he 0 (by omega)).trans h0) ((he 1 (by omega)).trans h1)
    ((he 2 (by omega)).trans h2) ((he 3 (by omega)).trans h3)
  have hwidth : L = W := by
    simpa only [nextWidth, if_pos hng] using hstep
  subst L
  exact ⟨a, hprev, ha, hng, hstep, he, hP⟩

private theorem growing_outer_scalar
    (x a b : Nat) (_hx : x ≤ 18) (_ha : a ≤ 1) (_hb : b ≤ 1)
    (_hout : 10 + 10 * a = x + 1)
    (_hback : (x + b) / 10 = 1) :
    x = 9 ∧ a = 0 ∧ b = 1 := by
  omega

private theorem ng_0_0_12
    (x a b : Nat) (h : NgCell x 0 0 12 a b) :
    x = 6 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_0_11
    (x a b : Nat) (h : NgCell x 0 0 11 a b) :
    x = 5 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_1_9
    (x a b : Nat) (h : NgCell x 0 1 9 a b) :
    x = 9+5*a ∧ b = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  have haCases : a = 0 ∨ a = 1 := by omega
  rcases haCases with rfl | rfl <;> omega

private theorem growing_ten_twelve_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p)
    (hL : 4 ≤ L) (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 10)
    (h1 : nextColumns p L 1 = 12) : False := by
  have hlow := carry_bounded p L ha.2.2.1 1 (by omega)
  have hhigh := carry_bounded p L ha.2.2.1 (L - 1) (Nat.sub_le L 1)
  have houter := next_column_overflow_outer p L ha.1 hg
  rw [h0] at houter
  have ht0 := (folded_carry_transition p L 0 ha.1 ha.2.2.2.1).2
  have hback : (p 0 + carry p (L - 1)) / 10 = 1 := by
    simpa only [Nat.sub_zero, hg] using ht0.symm
  obtain ⟨hp0, hlow1, hhigh1⟩ :=
    growing_outer_scalar (p 0) (carry p 1) (carry p (L - 1))
      (ha.2.2.1 0 ha.1) hlow hhigh houter hback
  have hdelay : extended p L (L - 1) = 0 := by
    simpa only [Nat.zero_add, Nat.sub_zero, hp0, hhigh1] using
      folded_delay_update p L 0 ha.1 ha.2.2.2.1
  have he1 := folded_emission_overflow p L 1 (by omega) hg
  rw [h1, hlow1, hdelay] at he1
  have hmod := Nat.mod_lt (p 1) (by decide : 0 < 10)
  omega

private theorem incoming_ten_twelve_eleven_nine
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 10) (h1 : nextColumns p L 1 = 12)
    (h2 : nextColumns p L 2 = 11) (h3 : nextColumns p L 3 = 9) :
    carry p L = 0 ∧ ∃ c : Nat, c ≤ 1 ∧
      c = carry p 4 ∧
      [p 0, p 1, p 2, p 3] = [5, 6, 5, 9+5*c] ∧
      [carry p 0, carry p 1, carry p 2, carry p 3, carry p 4] =
        [0, 0, 0, 0, c] ∧
      [carry p L, carry p (L-1), carry p (L-2),
        carry p (L-3), carry p (L-4)] = [0, 0, 0, 1, 1] := by
  have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
  have hng : carry p L = 0 := by
    by_cases hz : carry p L = 0
    · exact hz
    · have hg : carry p L = 1 := by omega
      exact False.elim (growing_ten_twelve_impossible p L ha hL hg h0 h1)
  have hc0 : carry p 0 = 0 := rfl
  obtain ⟨hp0, hl1, hh1⟩ := ng_0_0_10 (p 0) (carry p 1) (carry p (L-1))
    (ng_cell p L 0 0 0 10 ha (by omega) hng hc0
      (by simpa only [Nat.sub_zero] using hng) h0)
  obtain ⟨hp1, hl2, hh2⟩ := ng_0_0_12 (p 1) (carry p 2) (carry p (L-2))
    (ng_cell p L 1 0 0 12 ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2, hl3, hh3⟩ := ng_0_0_11 (p 2) (carry p 3) (carry p (L-3))
    (ng_cell p L 2 0 0 11 ha (by omega) hng hl2 hh2 h2)
  obtain ⟨hp3, hh4⟩ := ng_0_1_9 (p 3) (carry p 4) (carry p (L-4))
    (ng_cell p L 3 0 1 9 ha (by omega) hng hl3 hh3 h3)
  refine ⟨hng, carry p 4, carry_bounded p L ha.2.2.1 4 (by omega), rfl, ?_, ?_, ?_⟩
  · simp only [hp0, hp1, hp2, hp3]
  · simp only [hc0, hl1, hl2, hl3]
  · simp only [hng, hh1, hh2, hh3, hh4]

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

private theorem growing_head_five (x a b : Nat) (h : GrowingHead x a b 5) :
    x = 14 ∧ a = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _he, _ht⟩
  omega

private theorem growing_head_two (x a b : Nat) (h : GrowingHead x a b 2) :
    x = 11 ∧ a = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _he, _ht⟩
  omega

private theorem growing_head_one (x a b : Nat) (h : GrowingHead x a b 1) :
    x = 10 ∧ a = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _he, _ht⟩
  omega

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

private theorem ng_outer_one_impossible
    (x a b : Nat) (_hxpos : 0 < x) (h : NgCell x 0 0 1 a b) : False := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_0_5
    (x a b : Nat) (h : NgCell x 0 0 5 a b) :
    x = 2 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_1_6
    (x a b : Nat) (h : NgCell x 0 1 6 a b) :
    x = 13 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_1_0_5
    (x a b : Nat) (h : NgCell x 1 0 5 a b) :
    x = 2 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_0_2
    (x a b : Nat) (h : NgCell x 0 0 2 a b) :
    x = 1 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_0_13
    (x a b : Nat) (h : NgCell x 0 0 13 a b) :
    x = 6 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem growing_two_thirteen_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 2) (h1 : nextColumns p L 1 = 13) : False := by
  obtain ⟨hp0, hc1⟩ := growing_head_two
    (p 0) (carry p 1) (carry p (L-1)) (growing_head p L 2 ha hg h0)
  have hb := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have he := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1 + carry p 1)%10 + (p 0 + carry p (L-1))%10 at he
  rw [h1, hp0, hc1] at he
  have hm := Nat.mod_lt (p 1 + 1) (by decide : 0 < 10)
  omega

private theorem one_six_second_scalar
    (x a b c : Nat) (_hx : x ≤ 18) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (_hlow : a = (x+1)/10) (_hback : b = (x+c)/10)
    (_hout : (x+1)%10 + (10+b)%10 = 6) :
    (x = 5 ∧ a = 0) ∨ (x = 14 ∧ a = 1) := by
  have hb : b = 0 ∨ b = 1 := by omega
  have hc : c = 0 ∨ c = 1 := by omega
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · change 0 = x/10 at _hback
    change (x+1)%10 + 0 = 6 at _hout
    omega
  · change 0 = (x+1)/10 at _hback
    change (x+1)%10 + 0 = 6 at _hout
    omega
  · change 1 = x/10 at _hback
    change (x+1)%10 + 1 = 6 at _hout
    omega
  · change 1 = (x+1)/10 at _hback
    change (x+1)%10 + 1 = 6 at _hout
    omega


private theorem ng_0_0_returned_fourth
    (x a b c : Nat) (hc : c ≤ 1) (h : NgCell x 0 0 (9+5*c) a b) :
    x = 4+3*c ∧ a = 0 ∧ b = 1-c := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases hcCases with rfl | rfl <;> omega

private theorem ng_0_1_2
    (x a b : Nat) (h : NgCell x 0 1 2 a b) :
    x = 11 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_1_0_returned_fourth
    (x a b c : Nat) (hc : c ≤ 1) (h : NgCell x 1 0 (4+3*c) a b) :
    x = 1+2*c ∧ a = 0 ∧ b = 1-c := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases hcCases with rfl | rfl <;> omega

private theorem five_eleven_third_scalar
    (x b c : Nat) (_hx : x ≤ 18) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (_hback : b = (x+c)/10)
    (_hout : x%10 + (5+b)%10 = 11) :
    x = 6 ∨ x = 15 := by
  have hb : b = 0 ∨ b = 1 := by omega
  have hc : c = 0 ∨ c = 1 := by omega
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · change 0 = x/10 at _hback
    change x%10 + 5 = 11 at _hout
    omega
  · change 0 = (x+1)/10 at _hback
    change x%10 + 5 = 11 at _hout
    omega
  · change 1 = x/10 at _hback
    change x%10 + 6 = 11 at _hout
    omega
  · change 1 = (x+1)/10 at _hback
    change x%10 + 6 = 11 at _hout
    omega

private theorem fourteen_eleven_third_scalar
    (x b c : Nat) (_hx : x ≤ 18) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (_hback : b = (x+c)/10)
    (_hout : (x+1)%10 + (14+b)%10 = 11) :
    x = 6 ∨ x = 15 := by
  have hb : b = 0 ∨ b = 1 := by omega
  have hc : c = 0 ∨ c = 1 := by omega
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · change 0 = x/10 at _hback
    change (x+1)%10 + 4 = 11 at _hout
    omega
  · change 0 = (x+1)/10 at _hback
    change (x+1)%10 + 4 = 11 at _hout
    omega
  · change 1 = x/10 at _hback
    change (x+1)%10 + 5 = 11 at _hout
    omega
  · change 1 = (x+1)/10 at _hback
    change (x+1)%10 + 5 = 11 at _hout
    omega

private theorem six_or_fifteen_delay_lower
    (x b : Nat) (hx : x = 6 ∨ x = 15) (_hb : b ≤ 1) :
    5 ≤ (x+b)%10 := by
  rcases hx with rfl | rfl <;> omega
private theorem one_six_eleven_small_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 1) (h1 : nextColumns p L 1 = 6)
    (h2 : nextColumns p L 2 = 11) (h3 : nextColumns p L 3 ≤ 3) : False := by
  by_cases hng : carry p L = 0
  · have hhigh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
    exact ng_outer_one_impossible (p 0) (carry p 1) (carry p (L-1)) ha.2.1
      (ng_cell p L 0 0 0 1 ha ha.1 hng rfl hhigh0 h0)
  · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    obtain ⟨hp0, hc1⟩ := growing_head_one
      (p 0) (carry p 1) (carry p (L-1)) (growing_head p L 1 ha hg h0)
    have hb1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
    have hb2 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
    have hb3 := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
    have ht1 := high_transition p L 1 ha (by omega)
    have ht2 := high_transition p L 2 ha (by omega)
    have hl2 := (folded_carry_transition p L 1 (by omega) ha.2.2.2.1).1
    rw [hc1] at hl2
    have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
    change nextColumns p L 1 =
      (p 1 + carry p 1)%10 + (p 0 + carry p (L-1))%10 at he1
    rw [h1, hp0, hc1] at he1
    have hp1cases := one_six_second_scalar
      (p 1) (carry p 2) (carry p (L-1)) (carry p (L-2))
      (ha.2.2.1 1 (by omega)) hb1 hb2 hl2 ht1 he1.symm
    have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
    change nextColumns p L 2 =
      (p 2 + carry p 2)%10 + (p 1 + carry p (L-2))%10 at he2
    rw [h2] at he2
    have hthird : p 2 = 6 ∨ p 2 = 15 := by
      rcases hp1cases with ⟨hp1, hc2⟩ | ⟨hp1, hc2⟩
      · have hout : (p 2)%10 + (5 + carry p (L-2))%10 = 11 := by
          simpa only [hp1, hc2, Nat.add_zero] using he2.symm
        exact five_eleven_third_scalar
          (p 2) (carry p (L-2)) (carry p (L-3))
          (ha.2.2.1 2 (by omega)) hb2 hb3 ht2 hout
      · have hout : (p 2 + 1)%10 + (14 + carry p (L-2))%10 = 11 := by
          simpa only [hp1, hc2] using he2.symm
        exact fourteen_eleven_third_scalar
          (p 2) (carry p (L-2)) (carry p (L-3))
          (ha.2.2.1 2 (by omega)) hb2 hb3 ht2 hout
    have hdelay : 5 ≤ (p 2 + carry p (L-3))%10 :=
      six_or_fifteen_delay_lower (p 2) (carry p (L-3)) hthird hb3
    have he3 := growing_emission p L 3 ha (by decide) (by omega) hg
    change nextColumns p L 3 =
      (p 3 + carry p 3)%10 + (p 2 + carry p (L-3))%10 at he3
    omega


private theorem nongrowing_five_six_five_returned
    (p : Nat → Nat) (L c : Nat) (ha : Admissible L p)
    (hL : 4 ≤ L) (hc : c ≤ 1) (hng : carry p L = 0)
    (h0 : nextColumns p L 0 = 5) (h1 : nextColumns p L 1 = 6)
    (h2 : nextColumns p L 2 = 5) (h3 : nextColumns p L 3 = 9+5*c) :
    p 0 = 2 ∧ p 1 = 13 ∧ p 2 = 2 ∧ p 3 = 4+3*c := by
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0, hl1, hh1⟩ := ng_0_0_5
    (p 0) (carry p 1) (carry p (L-1))
    (ng_cell p L 0 0 0 5 ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1, hl2, hh2⟩ := ng_0_1_6
    (p 1) (carry p 2) (carry p (L-2))
    (ng_cell p L 1 0 1 6 ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2, hl3, hh3⟩ := ng_1_0_5
    (p 2) (carry p 3) (carry p (L-3))
    (ng_cell p L 2 1 0 5 ha (by omega) hng hl2 hh2 h2)
  obtain ⟨hp3, _hl4, _hh4⟩ := ng_0_0_returned_fourth
    (p 3) (carry p 4) (carry p (L-4)) c hc
    (ng_cell p L 3 0 0 (9+5*c) ha (by omega) hng hl3 hh3 h3)
  exact ⟨hp0, hp1, hp2, hp3⟩

private theorem incoming_two_thirteen_two_returned
    (p : Nat → Nat) (L c : Nat) (ha : Admissible L p)
    (hL : 4 ≤ L) (hc : c ≤ 1)
    (h0 : nextColumns p L 0 = 2) (h1 : nextColumns p L 1 = 13)
    (h2 : nextColumns p L 2 = 2) (h3 : nextColumns p L 3 = 4+3*c) :
    carry p L = 0 ∧ p 0 = 1 ∧ p 1 = 6 ∧ p 2 = 11 ∧ p 3 = 1+2*c := by
  by_cases hng : carry p L = 0
  · have hl0 : carry p 0 = 0 := rfl
    have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
    obtain ⟨hp0, hl1, hh1⟩ := ng_0_0_2
      (p 0) (carry p 1) (carry p (L-1))
      (ng_cell p L 0 0 0 2 ha (by omega) hng hl0 hh0 h0)
    obtain ⟨hp1, hl2, hh2⟩ := ng_0_0_13
      (p 1) (carry p 2) (carry p (L-2))
      (ng_cell p L 1 0 0 13 ha (by omega) hng hl1 hh1 h1)
    obtain ⟨hp2, hl3, hh3⟩ := ng_0_1_2
      (p 2) (carry p 3) (carry p (L-3))
      (ng_cell p L 2 0 1 2 ha (by omega) hng hl2 hh2 h2)
    obtain ⟨hp3, _hl4, _hh4⟩ := ng_1_0_returned_fourth
      (p 3) (carry p 4) (carry p (L-4)) c hc
      (ng_cell p L 3 1 0 (4+3*c) ha (by omega) hng hl3 hh3 h3)
    exact ⟨hng, hp0, hp1, hp2, hp3⟩
  · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    exact False.elim (growing_two_thirteen_impossible p L ha hL hg h0 h1)

private theorem actual_five_six_five_returned_growing_predecessor
    (k W c : Nat) (d : Nat → Nat)
    (hk : 3 ≤ k) (hc : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (hcbit : c ≤ 1)
    (h0 : columnSum d W 0 = 5) (h1 : columnSum d W 1 = 6)
    (h2 : columnSum d W 2 = 5) (h3 : columnSum d W 3 = 9+5*c) :
    ∃ a : Nat → Nat,
      Canonical (orbit 196 (k-1)) a (W-1) ∧
      Admissible (W-1) (columnSum a (W-1)) ∧
      4 ≤ W-1 ∧
      carry (columnSum a (W-1)) (W-1) = 1 ∧
      nextWidth (columnSum a (W-1)) (W-1) = W ∧
      ∀ i : Nat, i < W →
        nextColumns (columnSum a (W-1)) (W-1) i = columnSum d W i := by
  obtain ⟨a, L, hca, ha, hL, hw, he⟩ :=
    actual_predecessor k W d (by omega) hc hW
  have hnot : carry (columnSum a L) L ≠ 0 := by
    intro hng
    have hLW : L = W := by
      simpa only [nextWidth, if_pos hng] using hw
    subst L
    obtain ⟨hp0, hp1, hp2, hp3⟩ :=
      nongrowing_five_six_five_returned (columnSum a W) W c ha hL hcbit hng
        ((he 0 (by omega)).trans h0) ((he 1 (by omega)).trans h1)
        ((he 2 (by omega)).trans h2) ((he 3 (by omega)).trans h3)
    obtain ⟨a2, hca2, _ha2, _hg2, _hw2, _he2, hp20, hp21, hp22, hp23⟩ :=
      actual_nongrowing_pullback (k-1) W a 2 13 2 (4+3*c)
        (fun p _ => p 0 = 1 ∧ p 1 = 6 ∧ p 2 = 11 ∧ p 3 = 1+2*c)
        (by omega) hca hW hp0 hp1 hp2 hp3
        (fun p L hp hLp => incoming_two_thirteen_two_returned p L c hp hLp hcbit)
    obtain ⟨a3, L3, _hca3, ha3, hL3, _hw3, he3⟩ :=
      actual_predecessor (k-1-1) W a2 (by omega) hca2 hW
    have he30 := (he3 0 (by omega)).trans hp20
    have he31 := (he3 1 (by omega)).trans hp21
    have he32 := (he3 2 (by omega)).trans hp22
    have he33 : nextColumns (columnSum a3 L3) L3 3 ≤ 3 := by
      have heq := (he3 3 (by omega)).trans hp23
      omega
    exact one_six_eleven_small_impossible (columnSum a3 L3) L3 ha3 hL3
      he30 he31 he32 he33
  have hb := carry_bounded (columnSum a L) L ha.2.2.1 L (Nat.le_refl L)
  have hg : carry (columnSum a L) L = 1 := by omega
  have hLW : L+1 = W := by
    simpa only [nextWidth, if_neg hnot] using hw
  have hLvalue : L = W-1 := by omega
  subst L
  exact ⟨a, hca, ha, hL, hg, hw, he⟩
private theorem growing_six_second_scalar
    (x lo hi a b : Nat) (_hx : x ≤ 18) (_hlo : lo ≤ 1)
    (_hhi : hi ≤ 1) (_hb : b ≤ 1)
    (_hlow : a = (x+lo)/10) (_hback : hi = (x+b)/10)
    (_hout : (x+lo)%10 + (5+9*lo+hi)%10 = 6) :
    x = 1+9*hi ∧ a = hi := by
  have hloCases : lo = 0 ∨ lo = 1 := by omega
  have hhiCases : hi = 0 ∨ hi = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases hloCases with rfl | rfl <;>
    rcases hhiCases with rfl | rfl <;>
    rcases hbCases with rfl | rfl
  · change a = x/10 at _hlow
    change 0 = x/10 at _hback
    change x%10 + 5 = 6 at _hout
    change x = 1 ∧ a = 0
    omega
  · change a = x/10 at _hlow
    change 0 = (x+1)/10 at _hback
    change x%10 + 5 = 6 at _hout
    change x = 1 ∧ a = 0
    omega
  · change a = x/10 at _hlow
    change 1 = x/10 at _hback
    change x%10 + 6 = 6 at _hout
    change x = 10 ∧ a = 1
    omega
  · change a = x/10 at _hlow
    change 1 = (x+1)/10 at _hback
    change x%10 + 6 = 6 at _hout
    change x = 10 ∧ a = 1
    omega
  · change a = (x+1)/10 at _hlow
    change 0 = x/10 at _hback
    change (x+1)%10 + 4 = 6 at _hout
    change x = 1 ∧ a = 0
    omega
  · change a = (x+1)/10 at _hlow
    change 0 = (x+1)/10 at _hback
    change (x+1)%10 + 4 = 6 at _hout
    change x = 1 ∧ a = 0
    omega
  · change a = (x+1)/10 at _hlow
    change 1 = x/10 at _hback
    change (x+1)%10 + 5 = 6 at _hout
    change x = 10 ∧ a = 1
    omega
  · change a = (x+1)/10 at _hlow
    change 1 = (x+1)/10 at _hback
    change (x+1)%10 + 5 = 6 at _hout
    change x = 10 ∧ a = 1
    omega

private theorem growing_five_third_scalar
    (x lo hi a b : Nat) (_hx : x ≤ 18) (_hlo : lo ≤ 1)
    (_hhi : hi ≤ 1) (_hb : b ≤ 1)
    (_hlow : a = (x+lo)/10) (_hback : hi = (x+b)/10)
    (_hout : (x+lo)%10 + (1+9*lo+hi)%10 = 5) :
    x = 4+9*hi ∧ a = hi := by
  have hloCases : lo = 0 ∨ lo = 1 := by omega
  have hhiCases : hi = 0 ∨ hi = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases hloCases with rfl | rfl <;>
    rcases hhiCases with rfl | rfl <;>
    rcases hbCases with rfl | rfl
  · change a = x/10 at _hlow
    change 0 = x/10 at _hback
    change x%10 + 1 = 5 at _hout
    change x = 4 ∧ a = 0
    omega
  · change a = x/10 at _hlow
    change 0 = (x+1)/10 at _hback
    change x%10 + 1 = 5 at _hout
    change x = 4 ∧ a = 0
    omega
  · change a = x/10 at _hlow
    change 1 = x/10 at _hback
    change x%10 + 2 = 5 at _hout
    change x = 13 ∧ a = 1
    omega
  · change a = x/10 at _hlow
    change 1 = (x+1)/10 at _hback
    change x%10 + 2 = 5 at _hout
    change x = 13 ∧ a = 1
    omega
  · change a = (x+1)/10 at _hlow
    change 0 = x/10 at _hback
    change (x+1)%10 + 0 = 5 at _hout
    change x = 4 ∧ a = 0
    omega
  · change a = (x+1)/10 at _hlow
    change 0 = (x+1)/10 at _hback
    change (x+1)%10 + 0 = 5 at _hout
    change x = 4 ∧ a = 0
    omega
  · change a = (x+1)/10 at _hlow
    change 1 = x/10 at _hback
    change (x+1)%10 + 1 = 5 at _hout
    change x = 13 ∧ a = 1
    omega
  · change a = (x+1)/10 at _hlow
    change 1 = (x+1)/10 at _hback
    change (x+1)%10 + 1 = 5 at _hout
    change x = 13 ∧ a = 1
    omega

private theorem growing_nine_fourth_scalar
    (x lo hi a b : Nat) (_hx : x ≤ 18) (_hlo : lo ≤ 1)
    (_hhi : hi ≤ 1) (_hb : b ≤ 1)
    (_hlow : a = (x+lo)/10) (_hback : hi = (x+b)/10)
    (_hout : (x+lo)%10 + (4+9*lo+hi)%10 = 9) :
    x = 5+9*hi ∧ a = hi := by
  have hloCases : lo = 0 ∨ lo = 1 := by omega
  have hhiCases : hi = 0 ∨ hi = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases hloCases with rfl | rfl <;>
    rcases hhiCases with rfl | rfl <;>
    rcases hbCases with rfl | rfl
  · change a = x/10 at _hlow
    change 0 = x/10 at _hback
    change x%10 + 4 = 9 at _hout
    change x = 5 ∧ a = 0
    omega
  · change a = x/10 at _hlow
    change 0 = (x+1)/10 at _hback
    change x%10 + 4 = 9 at _hout
    change x = 5 ∧ a = 0
    omega
  · change a = x/10 at _hlow
    change 1 = x/10 at _hback
    change x%10 + 5 = 9 at _hout
    change x = 14 ∧ a = 1
    omega
  · change a = x/10 at _hlow
    change 1 = (x+1)/10 at _hback
    change x%10 + 5 = 9 at _hout
    change x = 14 ∧ a = 1
    omega
  · change a = (x+1)/10 at _hlow
    change 0 = x/10 at _hback
    change (x+1)%10 + 3 = 9 at _hout
    change x = 5 ∧ a = 0
    omega
  · change a = (x+1)/10 at _hlow
    change 0 = (x+1)/10 at _hback
    change (x+1)%10 + 3 = 9 at _hout
    change x = 5 ∧ a = 0
    omega
  · change a = (x+1)/10 at _hlow
    change 1 = x/10 at _hback
    change (x+1)%10 + 4 = 9 at _hout
    change x = 14 ∧ a = 1
    omega
  · change a = (x+1)/10 at _hlow
    change 1 = (x+1)/10 at _hback
    change (x+1)%10 + 4 = 9 at _hout
    change x = 14 ∧ a = 1
    omega

private theorem growing_fourteen_fourth_scalar
    (x lo hi a b : Nat) (_hx : x ≤ 18) (_hlo : lo ≤ 1)
    (_hhi : hi ≤ 1) (_hb : b ≤ 1)
    (_hlow : a = (x+lo)/10) (_hback : hi = (x+b)/10)
    (_hout : (x+lo)%10 + (4+9*lo+hi)%10 = 14) :
    lo = 0 ∧ x = 9 ∧ a = 0 ∧ hi = 1 ∧ b = 1 := by
  have hloCases : lo = 0 ∨ lo = 1 := by omega
  have hhiCases : hi = 0 ∨ hi = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases hloCases with rfl | rfl <;>
    rcases hhiCases with rfl | rfl <;>
    rcases hbCases with rfl | rfl
  · change a = x/10 at _hlow
    change 0 = x/10 at _hback
    change x%10 + 4 = 14 at _hout
    omega
  · change a = x/10 at _hlow
    change 0 = (x+1)/10 at _hback
    change x%10 + 4 = 14 at _hout
    omega
  · change a = x/10 at _hlow
    change 1 = x/10 at _hback
    change x%10 + 5 = 14 at _hout
    omega
  · change a = x/10 at _hlow
    change 1 = (x+1)/10 at _hback
    change x%10 + 5 = 14 at _hout
    omega
  · change a = (x+1)/10 at _hlow
    change 0 = x/10 at _hback
    change (x+1)%10 + 3 = 14 at _hout
    omega
  · change a = (x+1)/10 at _hlow
    change 0 = (x+1)/10 at _hback
    change (x+1)%10 + 3 = 14 at _hout
    omega
  · change a = (x+1)/10 at _hlow
    change 1 = x/10 at _hback
    change (x+1)%10 + 4 = 14 at _hout
    omega
  · change a = (x+1)/10 at _hlow
    change 1 = (x+1)/10 at _hback
    change (x+1)%10 + 4 = 14 at _hout
    omega


private theorem growing_five_six_five_prefix
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p)
    (hL : 4 ≤ L) (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 5) (h1 : nextColumns p L 1 = 6)
    (h2 : nextColumns p L 2 = 5) :
    p 0 = 14 ∧ carry p 1 = 1 ∧
    p 1 = 1+9*carry p 2 ∧ p 2 = 4+9*carry p 3 ∧
    carry p (L-1) = carry p 2 ∧ carry p (L-2) = carry p 3 := by
  obtain ⟨hp0, hl1⟩ := growing_head_five
    (p 0) (carry p 1) (carry p (L-1)) (growing_head p L 5 ha hg h0)
  have hb1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hb2 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hb3 := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have ht1 := high_transition p L 1 ha (by omega)
  have hl2 := (folded_carry_transition p L 1 (by omega) ha.2.2.2.1).1
  rw [hl1] at hl2
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1 + carry p 1)%10 + (p 0 + carry p (L-1))%10 at he1
  rw [h1, hp0, hl1] at he1
  obtain ⟨hp1, hl2high⟩ := growing_six_second_scalar
    (p 1) 1 (carry p (L-1)) (carry p 2) (carry p (L-2))
    (ha.2.2.1 1 (by omega)) (by decide) hb1 hb2 hl2 ht1 he1.symm
  have hp1low : p 1 = 1+9*carry p 2 := by
    rw [hl2high]
    exact hp1
  have ht2 := high_transition p L 2 ha (by omega)
  have hl3 := (folded_carry_transition p L 2 (by omega) ha.2.2.2.1).1
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 =
    (p 2 + carry p 2)%10 + (p 1 + carry p (L-2))%10 at he2
  rw [h2, hp1low] at he2
  obtain ⟨hp2, hl3high⟩ := growing_five_third_scalar
    (p 2) (carry p 2) (carry p (L-2)) (carry p 3) (carry p (L-3))
    (ha.2.2.1 2 (by omega)) (carry_bounded p L ha.2.2.1 2 (by omega))
    hb2 hb3 hl3 ht2 he2.symm
  have hp2low : p 2 = 4+9*carry p 3 := by
    rw [hl3high]
    exact hp2
  exact ⟨hp0, hl1, hp1low, hp2low, hl2high.symm, hl3high.symm⟩

private theorem growing_five_six_five_fourteen_upper_four_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p)
    (hL : 4 ≤ L) (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 5) (h1 : nextColumns p L 1 = 6)
    (h2 : nextColumns p L 2 = 5) (h3 : nextColumns p L 3 = 14)
    (hu : carry (nextColumns p L) ((L+1)-4) = 1) : False := by
  obtain ⟨_hp0, _hl1, _hp1, hp2, _hh1, _hh2⟩ :=
    growing_five_six_five_prefix p L ha hL hg h0 h1 h2
  have ht3 := high_transition p L 3 ha (by omega)
  have hl4 := (folded_carry_transition p L 3 (by omega) ha.2.2.2.1).1
  have he3 := growing_emission p L 3 ha (by decide) (by omega) hg
  change nextColumns p L 3 =
    (p 3 + carry p 3)%10 + (p 2 + carry p (L-3))%10 at he3
  rw [h3, hp2] at he3
  obtain ⟨_hl3, hp3, hl4zero, _hh3, hh4⟩ := growing_fourteen_fourth_scalar
    (p 3) (carry p 3) (carry p (L-3)) (carry p 4) (carry p (L-4))
    (ha.2.2.1 3 (by omega)) (carry_bounded p L ha.2.2.1 3 (by omega))
    (carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3))
    (carry_bounded p L ha.2.2.1 (L-4) (Nat.sub_le L 4))
    hl4 ht3 he3.symm
  have hz :=
    GrowingNineUpperCutBoundary.growing_nine_zero_low_upper_one_forces_next_upper_zero
      p L ha hg 3 (by omega) hp3 hl4zero hh4
  change carry (nextColumns p L) ((L+1)-4) = 0 at hz
  omega

private theorem growing_five_six_five_nine_profile
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p)
    (hL : 4 ≤ L) (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 5) (h1 : nextColumns p L 1 = 6)
    (h2 : nextColumns p L 2 = 5) (h3 : nextColumns p L 3 = 9) :
    ∃ b c e f : Nat, b ≤ 1 ∧ c ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1 ∧
      b = carry p 2 ∧ c = carry p 3 ∧ e = carry p 4 ∧ f = carry p (L-4) ∧
      [p 0, p 1, p 2, p 3] = [14, 1+9*b, 4+9*c, 5+9*e] ∧
      [carry p 0, carry p 1, carry p 2, carry p 3, carry p 4] =
        [0, 1, b, c, e] ∧
      [carry p L, carry p (L-1), carry p (L-2), carry p (L-3), carry p (L-4)] =
        [1, b, c, e, f] := by
  obtain ⟨hp0, hl1, hp1, hp2, hh1, hh2⟩ :=
    growing_five_six_five_prefix p L ha hL hg h0 h1 h2
  have ht3 := high_transition p L 3 ha (by omega)
  have hl4 := (folded_carry_transition p L 3 (by omega) ha.2.2.2.1).1
  have he3 := growing_emission p L 3 ha (by decide) (by omega) hg
  change nextColumns p L 3 =
    (p 3 + carry p 3)%10 + (p 2 + carry p (L-3))%10 at he3
  rw [h3, hp2] at he3
  obtain ⟨hp3, hl4high⟩ := growing_nine_fourth_scalar
    (p 3) (carry p 3) (carry p (L-3)) (carry p 4) (carry p (L-4))
    (ha.2.2.1 3 (by omega)) (carry_bounded p L ha.2.2.1 3 (by omega))
    (carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3))
    (carry_bounded p L ha.2.2.1 (L-4) (Nat.sub_le L 4))
    hl4 ht3 he3.symm
  have hp3low : p 3 = 5+9*carry p 4 := by
    rw [hl4high]
    exact hp3
  have hl0 : carry p 0 = 0 := rfl
  refine ⟨carry p 2, carry p 3, carry p 4, carry p (L-4),
    carry_bounded p L ha.2.2.1 2 (by omega),
    carry_bounded p L ha.2.2.1 3 (by omega),
    carry_bounded p L ha.2.2.1 4 (by omega),
    carry_bounded p L ha.2.2.1 (L-4) (Nat.sub_le L 4),
    rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp only [hp0, hp1, hp2, hp3low]
  · simp only [hl0, hl1]
  · simp only [hg, hh1, hh2, hl4high]


/-- The growing outer coefficient is at most ten, using its actual low carry. -/
private theorem growing_outer_at_most_ten
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p)
    (hg : carry p L = 1) : nextColumns p L 0 ≤ 10 := by
  have he := next_column_overflow_outer p L ha.1 hg
  have ht := (folded_carry_transition p L 0 ha.1 ha.2.2.2.1).1
  have hz : carry p 0 = 0 := rfl
  simp only [hz, Nat.add_zero] at ht
  omega

private theorem ng_0_0_fourteen (x a h : Nat)
    (hc : NgCell x 0 0 14 a h) : x = 7 ∧ a = 0 ∧ h = 0 := by
  rcases hc with ⟨hx, ha, hh, hl, hu, he⟩
  omega

private theorem ng_fourteen_second (x a h b : Nat) (hb : b ≤ 1)
    (hc : NgCell x 0 0 (1+9*b) a h) :
    x = 5*b ∧ a = 0 ∧ h = 1-b := by
  rcases hc with ⟨hx, ha, hh, hl, hu, he⟩
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases hb' with rfl | rfl <;> omega

private theorem ng_fourteen_third (x a h b c : Nat)
    (hb : b ≤ 1) (hc : c ≤ 1)
    (hn : NgCell x 0 (1-b) (4+9*c) a h) :
    x = 12-10*b+4*c ∧ a = 1-b ∧ h = c := by
  rcases hn with ⟨hx, ha, hh, hl, hu, he⟩
  have hb' : b = 0 ∨ b = 1 := by omega
  have hc' : c = 0 ∨ c = 1 := by omega
  rcases hb' with rfl | rfl <;>
    rcases hc' with rfl | rfl <;> omega

private theorem ng_fourteen_fourth (x a h b c e : Nat)
    (hb : b ≤ 1) (hc : c ≤ 1) (he : e ≤ 1)
    (hn : NgCell x (1-b) c (5+9*e) a h) :
    x = 2+10*c+(4+b)*e ∧ a = c ∧ h = (b+e)%2 := by
  rcases hn with ⟨hx, ha, hh, hl, hu, hy⟩
  have hb' : b = 0 ∨ b = 1 := by omega
  have hc' : c = 0 ∨ c = 1 := by omega
  have he' : e = 0 ∨ e = 1 := by omega
  rcases hb' with rfl | rfl <;>
    rcases hc' with rfl | rfl <;>
    rcases he' with rfl | rfl <;> omega

private theorem growing_head_seven (x a h : Nat)
    (hg : GrowingHead x a h 7) : x = 16 ∧ a = 1 := by
  rcases hg with ⟨hx, ha, hh, he, hu⟩
  omega

private theorem growing_seven_small_second_impossible
    (p : Nat → Nat) (L b : Nat) (ha : Admissible L p)
    (hL : 4 ≤ L) (hb : b ≤ 1) (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 7) (h1 : nextColumns p L 1 = 5*b) : False := by
  obtain ⟨hp0, hl1⟩ :=
    growing_head_seven (p 0) (carry p 1) (carry p (L-1))
      (growing_head p L 7 ha hg h0)
  have he := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1 + carry p 1)%10 + (p 0 + carry p (L-1))%10 at he
  rw [h1, hp0, hl1] at he
  have hh := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  omega

private theorem ng_0_0_seven (x a h : Nat)
    (hc : NgCell x 0 0 7 a h) : x = 3 ∧ a = 0 ∧ h = 1 := by
  rcases hc with ⟨hx, ha, hh, hl, hu, he⟩
  omega

private theorem ng_seven_second (x a h b : Nat) (hb : b ≤ 1)
    (hn : NgCell x 0 1 (5*b) a h) :
    x = 10+2*b ∧ a = 1 ∧ h = b := by
  rcases hn with ⟨hx, ha, hh, hl, hu, he⟩
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases hb' with rfl | rfl <;> omega

private theorem ng_seven_third (x a h b c : Nat)
    (hb : b ≤ 1) (hc : c ≤ 1)
    (hn : NgCell x 1 b (12-10*b+4*c) a h) :
    x = 5+5*b+2*c ∧ a = b ∧ h = 1 := by
  rcases hn with ⟨hx, ha, hh, hl, hu, he⟩
  have hb' : b = 0 ∨ b = 1 := by omega
  have hc' : c = 0 ∨ c = 1 := by omega
  rcases hb' with rfl | rfl <;>
    rcases hc' with rfl | rfl <;> omega

private theorem ng_seven_fourth (x a h b c e : Nat)
    (hb : b ≤ 1) (hc : c ≤ 1) (he : e ≤ 1)
    (hn : NgCell x b 1 (2+10*c+(4+b)*e) a h) :
    x = 11-b+5*c+(2+b)*e ∧ a = 1 ∧ h = b*(1-e) := by
  rcases hn with ⟨hx, ha, hh, hl, hu, hy⟩
  have hb' : b = 0 ∨ b = 1 := by omega
  have hc' : c = 0 ∨ c = 1 := by omega
  have he' : e = 0 ∨ e = 1 := by omega
  rcases hb' with rfl | rfl <;>
    rcases hc' with rfl | rfl <;>
    rcases he' with rfl | rfl <;> omega

private theorem ng_0_0_three (x a h : Nat)
    (hc : NgCell x 0 0 3 a h) : x = 1 ∧ a = 0 ∧ h = 1 := by
  rcases hc with ⟨hx, ha, hh, hl, hu, he⟩
  omega

private theorem ng_three_second (x a h b : Nat) (hb : b ≤ 1)
    (hn : NgCell x 0 1 (10+2*b) a h) :
    x = 15+b ∧ a = 1 ∧ h = 0 := by
  rcases hn with ⟨hx, ha, hh, hl, hu, he⟩
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases hb' with rfl | rfl <;> omega

private theorem growing_head_three (x a h : Nat)
    (hg : GrowingHead x a h 3) : x = 12 ∧ a = 1 := by
  rcases hg with ⟨hx, ha, hh, he, hu⟩
  omega

/-- The high first cut remains explicit; the second column does not fix it alone. -/
private theorem growing_three_second_scalar
    (x a h j b : Nat)
    (hx : x ≤ 18) (ha : a ≤ 1) (hh : h ≤ 1) (hj : j ≤ 1) (hb : b ≤ 1)
    (hl : a = (x+1)/10) (hu : h = (x+j)/10)
    (he : (x+1)%10 + (12+h)%10 = 10+2*b) :
    x = 7+2*b+9*h ∧ a = h ∧ b ≤ h := by
  have hb' : b = 0 ∨ b = 1 := by omega
  have hh' : h = 0 ∨ h = 1 := by omega
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hb' with rfl | rfl <;>
    rcases hh' with rfl | rfl <;>
    rcases hj' with rfl | rfl <;> omega

private theorem growing_three_third_bzero_scalar
    (x h j z c : Nat)
    (hx : x ≤ 18) (hh : h ≤ 1) (hj : j ≤ 1) (hz : z ≤ 1) (hc : c ≤ 1)
    (hu : j = (x+z)/10)
    (he : (x+h)%10 + (7+9*h+j)%10 = 5+2*c) :
    c = 1 ∧ (x+z)%10 ≤ 1 := by
  have hh' : h = 0 ∨ h = 1 := by omega
  have hj' : j = 0 ∨ j = 1 := by omega
  have hz' : z = 0 ∨ z = 1 := by omega
  have hc' : c = 0 ∨ c = 1 := by omega
  rcases hh' with rfl | rfl <;>
    rcases hj' with rfl | rfl <;>
    rcases hz' with rfl | rfl <;>
    rcases hc' with rfl | rfl <;> omega

private theorem growing_three_third_bone_scalar
    (x j z c : Nat)
    (hx : x ≤ 18) (hj : j ≤ 1) (hz : z ≤ 1) (hc : c ≤ 1)
    (hu : j = (x+z)/10)
    (he : (x+1)%10 + (18+j)%10 = 10+2*c) :
    (x+z)%10 ≤ 2+2*c := by
  have hj' : j = 0 ∨ j = 1 := by omega
  have hz' : z = 0 ∨ z = 1 := by omega
  have hc' : c = 0 ∨ c = 1 := by omega
  rcases hj' with rfl | rfl <;>
    rcases hz' with rfl | rfl <;>
    rcases hc' with rfl | rfl <;> omega

private theorem incoming_fourteen_affine
    (p : Nat → Nat) (L b c e : Nat) (ha : Admissible L p)
    (hL : 4 ≤ L) (hb : b ≤ 1) (hc : c ≤ 1) (he : e ≤ 1)
    (h0 : nextColumns p L 0 = 14)
    (h1 : nextColumns p L 1 = 1+9*b)
    (h2 : nextColumns p L 2 = 4+9*c)
    (h3 : nextColumns p L 3 = 5+9*e) :
    carry p L = 0 ∧ p 0 = 7 ∧ p 1 = 5*b ∧
      p 2 = 12-10*b+4*c ∧ p 3 = 2+10*c+(4+b)*e ∧
      [carry p 0, carry p 1, carry p 2, carry p 3, carry p 4] =
        [0, 0, 0, 1-b, c] ∧
      [carry p L, carry p (L-1), carry p (L-2), carry p (L-3), carry p (L-4)] =
        [0, 0, 1-b, c, (b+e)%2] := by
  have hng : carry p L = 0 := by
    by_cases hz : carry p L = 0
    · exact hz
    · have hg : carry p L = 1 := by
        have hbit := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
        omega
      have hout := growing_outer_at_most_ten p L ha hg
      omega
  have hl0 : carry p 0 = 0 := rfl
  obtain ⟨hp0, hl1, hh1⟩ := ng_0_0_fourteen _ _ _
    (ng_cell p L 0 0 0 14 ha (by omega) hng hl0
      (by simpa only [Nat.sub_zero] using hng) h0)
  obtain ⟨hp1, hl2, hh2⟩ := ng_fourteen_second _ _ _ b hb
    (ng_cell p L 1 0 0 (1+9*b) ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2, hl3, hh3⟩ := ng_fourteen_third _ _ _ b c hb hc
    (ng_cell p L 2 0 (1-b) (4+9*c) ha (by omega) hng hl2 hh2 h2)
  obtain ⟨hp3, hl4, hh4⟩ := ng_fourteen_fourth _ _ _ b c e hb hc he
    (ng_cell p L 3 (1-b) c (5+9*e) ha (by omega) hng hl3 hh3 h3)
  refine ⟨hng, hp0, hp1, hp2, hp3, ?_, ?_⟩
  · simp only [hl0, hl1, hl2, hl3, hl4]
  · simp only [hng, hh1, hh2, hh3, hh4]

private theorem incoming_seven_affine
    (p : Nat → Nat) (L b c e : Nat) (ha : Admissible L p)
    (hL : 4 ≤ L) (hb : b ≤ 1) (hc : c ≤ 1) (he : e ≤ 1)
    (h0 : nextColumns p L 0 = 7)
    (h1 : nextColumns p L 1 = 5*b)
    (h2 : nextColumns p L 2 = 12-10*b+4*c)
    (h3 : nextColumns p L 3 = 2+10*c+(4+b)*e) :
    carry p L = 0 ∧ p 0 = 3 ∧ p 1 = 10+2*b ∧
      p 2 = 5+5*b+2*c ∧ p 3 = 11-b+5*c+(2+b)*e ∧
      [carry p 0, carry p 1, carry p 2, carry p 3, carry p 4] =
        [0, 0, 1, b, 1] ∧
      [carry p L, carry p (L-1), carry p (L-2), carry p (L-3), carry p (L-4)] =
        [0, 1, b, 1, b*(1-e)] := by
  have hng : carry p L = 0 := by
    by_cases hz : carry p L = 0
    · exact hz
    · have hg : carry p L = 1 := by
        have hbit := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
        omega
      exact False.elim
        (growing_seven_small_second_impossible p L b ha hL hb hg h0 h1)
  have hl0 : carry p 0 = 0 := rfl
  obtain ⟨hp0, hl1, hh1⟩ := ng_0_0_seven _ _ _
    (ng_cell p L 0 0 0 7 ha (by omega) hng hl0
      (by simpa only [Nat.sub_zero] using hng) h0)
  obtain ⟨hp1, hl2, hh2⟩ := ng_seven_second _ _ _ b hb
    (ng_cell p L 1 0 1 (5*b) ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2, hl3, hh3⟩ := ng_seven_third _ _ _ b c hb hc
    (ng_cell p L 2 1 b (12-10*b+4*c) ha (by omega) hng hl2 hh2 h2)
  obtain ⟨hp3, hl4, hh4⟩ := ng_seven_fourth _ _ _ b c e hb hc he
    (ng_cell p L 3 b 1 (2+10*c+(4+b)*e) ha (by omega) hng hl3 hh3 h3)
  refine ⟨hng, hp0, hp1, hp2, hp3, ?_, ?_⟩
  · simp only [hl0, hl1, hl2, hl3, hl4]
  · simp only [hng, hh1, hh2, hh3, hh4]

private theorem nongrowing_three_large_second
    (p : Nat → Nat) (L b : Nat) (ha : Admissible L p)
    (hL : 4 ≤ L) (hb : b ≤ 1) (hng : carry p L = 0)
    (h0 : nextColumns p L 0 = 3)
    (h1 : nextColumns p L 1 = 10+2*b) :
    p 0 = 1 ∧ p 1 = 15+b := by
  have hl0 : carry p 0 = 0 := rfl
  obtain ⟨hp0, hl1, hh1⟩ := ng_0_0_three _ _ _
    (ng_cell p L 0 0 0 3 ha (by omega) hng hl0
      (by simpa only [Nat.sub_zero] using hng) h0)
  obtain ⟨hp1, _hl2, _hh2⟩ := ng_three_second _ _ _ b hb
    (ng_cell p L 1 0 1 (10+2*b) ha (by omega) hng hl1 hh1 h1)
  exact ⟨hp0, hp1⟩

private theorem growing_three_affine_selects_bits
    (p : Nat → Nat) (L b c e : Nat) (ha : Admissible L p)
    (hL : 4 ≤ L) (hb : b ≤ 1) (hc : c ≤ 1) (_he : e ≤ 1)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 3)
    (h1 : nextColumns p L 1 = 10+2*b)
    (h2 : nextColumns p L 2 = 5+5*b+2*c)
    (h3 : nextColumns p L 3 = 11-b+5*c+(2+b)*e) :
    b = 1 ∧ c = 0 ∧ e = 0 := by
  obtain ⟨hp0, hl1⟩ :=
    growing_head_three (p 0) (carry p 1) (carry p (L-1))
      (growing_head p L 3 ha hg h0)
  have hh1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hh2 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hh3 := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have ht1 := high_transition p L 1 ha (by omega)
  have ht2 := high_transition p L 2 ha (by omega)
  have htLow := (folded_carry_transition p L 1 (by omega) ha.2.2.2.1).1
  change carry p 2 = (p 1 + carry p 1)/10 at htLow
  rw [hl1] at htLow
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1 + carry p 1)%10 + (p 0 + carry p (L-1))%10 at he1
  rw [h1, hp0, hl1] at he1
  obtain ⟨hp1, hl2, hbCut⟩ := growing_three_second_scalar
    (p 1) (carry p 2) (carry p (L-1)) (carry p (L-2)) b
    (ha.2.2.1 1 (by omega)) (carry_bounded p L ha.2.2.1 2 (by omega))
    hh1 hh2 hb htLow ht1 he1.symm
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 =
    (p 2 + carry p 2)%10 + (p 1 + carry p (L-2))%10 at he2
  rw [h2, hl2, hp1] at he2
  have he3 := growing_emission p L 3 ha (by decide) (by omega) hg
  change nextColumns p L 3 =
    (p 3 + carry p 3)%10 + (p 2 + carry p (L-3))%10 at he3
  rw [h3] at he3
  have hloBound : (p 3 + carry p 3)%10 ≤ 9 := by omega
  by_cases hb0 : b = 0
  · have he2zero :
        (p 2 + carry p (L-1))%10 +
          (7+9*carry p (L-1)+carry p (L-2))%10 = 5+2*c := by
      simpa only [hb0, Nat.mul_zero, Nat.add_zero] using he2.symm
    obtain ⟨hc1, hdelay⟩ := growing_three_third_bzero_scalar
      (p 2) (carry p (L-1)) (carry p (L-2)) (carry p (L-3)) c
      (ha.2.2.1 2 (by omega)) hh1 hh2 hh3 hc ht2 he2zero
    have he3zero :
        11+5*c+2*e =
          (p 3 + carry p 3)%10 + (p 2 + carry p (L-3))%10 := by
      simpa only [hb0, Nat.sub_zero, Nat.add_zero] using he3
    omega
  · have hb1 : b = 1 := by omega
    have hhi1 : carry p (L-1) = 1 := by omega
    have he2one :
        (p 2+1)%10 + (18+carry p (L-2))%10 = 10+2*c := by
      simpa only [hb1, hhi1] using he2.symm
    have hdelay := growing_three_third_bone_scalar
      (p 2) (carry p (L-2)) (carry p (L-3)) c
      (ha.2.2.1 2 (by omega)) hh2 hh3 hc ht2 he2one
    have he3one :
        10+5*c+3*e =
          (p 3 + carry p 3)%10 + (p 2 + carry p (L-3))%10 := by
      simpa only [hb1] using he3
    exact ⟨hb1, by omega, by omega⟩

private theorem actual_fourteen_affine_bits
    (k W b c e : Nat) (d : Nat → Nat)
    (hk : 3 ≤ k) (hc : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (hb : b ≤ 1) (hcBit : c ≤ 1) (heBit : e ≤ 1)
    (h0 : columnSum d W 0 = 14)
    (h1 : columnSum d W 1 = 1+9*b)
    (h2 : columnSum d W 2 = 4+9*c)
    (h3 : columnSum d W 3 = 5+9*e) :
    b = 1 ∧ c = 0 ∧ e = 0 := by
  obtain ⟨s, hcs, _hs, _hsng, _hws, _hes,
      hs0, hs1, hs2, hs3, _hsl, _hsh⟩ :=
    actual_nongrowing_pullback k W d 14 (1+9*b) (4+9*c) (5+9*e)
      (fun p L => p 0 = 7 ∧ p 1 = 5*b ∧
        p 2 = 12-10*b+4*c ∧ p 3 = 2+10*c+(4+b)*e ∧
        [carry p 0, carry p 1, carry p 2, carry p 3, carry p 4] =
          [0, 0, 0, 1-b, c] ∧
        [carry p L, carry p (L-1), carry p (L-2), carry p (L-3), carry p (L-4)] =
          [0, 0, 1-b, c, (b+e)%2])
      (by omega) hc hW h0 h1 h2 h3
      (fun p L ha hL hp0 hp1 hp2 hp3 =>
        incoming_fourteen_affine p L b c e ha hL hb hcBit heBit hp0 hp1 hp2 hp3)
  obtain ⟨t, hct, _ht, _htng, _hwt, _het,
      ht0, ht1, ht2, ht3, _htl, _hth⟩ :=
    actual_nongrowing_pullback (k-1) W s 7 (5*b) (12-10*b+4*c)
      (2+10*c+(4+b)*e)
      (fun p L => p 0 = 3 ∧ p 1 = 10+2*b ∧
        p 2 = 5+5*b+2*c ∧ p 3 = 11-b+5*c+(2+b)*e ∧
        [carry p 0, carry p 1, carry p 2, carry p 3, carry p 4] =
          [0, 0, 1, b, 1] ∧
        [carry p L, carry p (L-1), carry p (L-2), carry p (L-3), carry p (L-4)] =
          [0, 1, b, 1, b*(1-e)])
      (by omega) hcs hW hs0 hs1 hs2 hs3
      (fun p L ha hL hp0 hp1 hp2 hp3 =>
        incoming_seven_affine p L b c e ha hL hb hcBit heBit hp0 hp1 hp2 hp3)
  obtain ⟨u, L, hcu, hu, hL, _hwu, heu⟩ :=
    actual_predecessor ((k-1)-1) W t (by omega) hct hW
  have hu0 := (heu 0 (by omega)).trans ht0
  have hu1 := (heu 1 (by omega)).trans ht1
  have hu2 := (heu 2 (by omega)).trans ht2
  have hu3 := (heu 3 (by omega)).trans ht3
  by_cases hng : carry (columnSum u L) L = 0
  · obtain ⟨huHead, huSecond⟩ :=
      nongrowing_three_large_second (columnSum u L) L b hu hL hb hng hu0 hu1
    have hactual :=
      P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal.actual196_outer_one_tail
        (((k-1)-1)-1) u L hcu huHead
    have hbound := hactual.1
    omega
  · have hg : carry (columnSum u L) L = 1 := by
      have hbit := carry_bounded (columnSum u L) L hu.2.2.1 L (Nat.le_refl L)
      omega
    exact growing_three_affine_selects_bits
      (columnSum u L) L b c e hu hL hb hcBit heBit hg hu0 hu1 hu2 hu3

private theorem fourteen_affine_width_at_least_five
    (d : Nat → Nat) (L b c : Nat) (hL : 4 ≤ L)
    (h1 : columnSum d L 1 = 1+9*b)
    (h2 : columnSum d L 2 = 4+9*c) : 5 ≤ L := by
  by_cases hfit : 5 ≤ L
  · exact hfit
  · have hL4 : L = 4 := by omega
    have hsym := columnSum_symmetric d L 1 (by omega)
    have hind : L-1-1 = 2 := by omega
    rw [hind, h1, h2] at hsym
    omega

private theorem growing_selected_third_scalar
    (x a b c : Nat) (_hx : x ≤ 18) (_ha : a ≤ 1)
    (hb : b ≤ 1) (hc : c ≤ 1)
    (hl : a = (x+1)/10) (hu : b = (x+c)/10)
    (hout : (x+1)%10 + (18+b)%10 = 10) :
    x = 1+9*b ∧ a = b := by
  have hb' : b = 0 ∨ b = 1 := by omega
  have hc' : c = 0 ∨ c = 1 := by omega
  refine ⟨?_, ?_⟩ <;>
    rcases hb' with rfl | rfl <;>
    rcases hc' with rfl | rfl <;>
    simp only [Nat.zero_add, Nat.add_zero, Nat.reduceAdd,
      Nat.reduceMul, Nat.reduceMod] at hl hu hout <;> omega

private theorem growing_selected_fourth_scalar
    (x a b c f : Nat) (_hx : x ≤ 18) (_ha : a ≤ 1)
    (hb : b ≤ 1) (hc : c ≤ 1) (hf : f ≤ 1)
    (hl : a = (x+b)/10) (hu : c = (x+f)/10)
    (hout : (x+b)%10 + (1+9*b+c)%10 = 10) :
    x = 9+9*c ∧ a = c ∧ b ≤ c ∧ f ≤ c := by
  have hb' : b = 0 ∨ b = 1 := by omega
  have hc' : c = 0 ∨ c = 1 := by omega
  have hf' : f = 0 ∨ f = 1 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rcases hb' with rfl | rfl <;>
    rcases hc' with rfl | rfl <;>
    rcases hf' with rfl | rfl <;>
    simp only [Nat.zero_add, Nat.add_zero, Nat.reduceAdd,
      Nat.reduceMul, Nat.reduceMod] at hl hu hout <;> omega

private theorem ng_0_0_eighteen
    (x a b : Nat) (h : NgCell x 0 0 18 a b) :
    x = 9 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  exact ⟨by omega, by omega, by omega⟩

private theorem ng_0_1_eighteen_impossible
    (x a b : Nat) (h : NgCell x 0 1 18 a b) : False := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem twelve_eighteen_one_eighteen_no_image
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 12) (h1 : nextColumns p L 1 = 18)
    (h2 : nextColumns p L 2 = 1) (h3 : nextColumns p L 3 = 18) : False := by
  have hng : carry p L = 0 := by
    by_cases hz : carry p L = 0
    · exact hz
    · have hg : carry p L = 1 := by
        have hbit := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
        omega
      have hout := growing_outer_at_most_ten p L ha hg
      omega
  have hl0 : carry p 0 = 0 := rfl
  obtain ⟨_hp0, hl1, hh1⟩ := ng_0_0_12 _ _ _
    (ng_cell p L 0 0 0 12 ha (by omega) hng hl0
      (by simpa only [Nat.sub_zero] using hng) h0)
  obtain ⟨_hp1, hl2, hh2⟩ := ng_0_0_eighteen _ _ _
    (ng_cell p L 1 0 0 18 ha (by omega) hng hl1 hh1 h1)
  obtain ⟨_hp2, hl3, hh3⟩ := ng_fourteen_second _ _ _ 0 (by decide)
    (ng_cell p L 2 0 0 1 ha (by omega) hng hl2 hh2 h2)
  exact ng_0_1_eighteen_impossible _ _ _
    (ng_cell p L 3 0 1 18 ha (by omega) hng hl3 hh3 h3)

private theorem twelve_nine_affine_width_at_least_five
    (d : Nat → Nat) (L c : Nat) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 12)
    (h3 : columnSum d L 3 = 9+9*c) : 5 ≤ L := by
  by_cases hfit : 5 ≤ L
  · exact hfit
  · have hL4 : L = 4 := by omega
    have hsym := columnSum_symmetric d L 0 (by omega)
    have hind : L-1-0 = 3 := by omega
    rw [hind, h0, h3] at hsym
    omega

private theorem growing_three_twelve_ten_ten_profile
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p)
    (hL : 4 ≤ L) (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 3) (h1 : nextColumns p L 1 = 12)
    (h2 : nextColumns p L 2 = 10) (h3 : nextColumns p L 3 = 10) :
    ∃ b c f : Nat, b ≤ 1 ∧ c ≤ 1 ∧ f ≤ 1 ∧ b ≤ c ∧ f ≤ c ∧
      b = carry p 3 ∧ c = carry p 4 ∧ f = carry p (L-4) ∧
      [p 0, p 1, p 2, p 3] = [12, 18, 1+9*b, 9+9*c] ∧
      [carry p 0, carry p 1, carry p 2, carry p 3, carry p 4] =
        [0, 1, 1, b, c] ∧
      [carry p L, carry p (L-1), carry p (L-2), carry p (L-3), carry p (L-4)] =
        [1, 1, b, c, f] := by
  obtain ⟨hp0, hl1⟩ :=
    growing_head_three (p 0) (carry p 1) (carry p (L-1))
      (growing_head p L 3 ha hg h0)
  have hh1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hh2 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hh3 := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have hh4 := carry_bounded p L ha.2.2.1 (L-4) (Nat.sub_le L 4)
  have ht1 := high_transition p L 1 ha (by omega)
  have htLow2 := (folded_carry_transition p L 1 (by omega) ha.2.2.2.1).1
  change carry p 2 = (p 1 + carry p 1)/10 at htLow2
  rw [hl1] at htLow2
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1 + carry p 1)%10 + (p 0 + carry p (L-1))%10 at he1
  rw [h1, hp0, hl1] at he1
  obtain ⟨hp1Raw, hl2Raw, hhighOne⟩ := growing_three_second_scalar
    (p 1) (carry p 2) (carry p (L-1)) (carry p (L-2)) 1
    (ha.2.2.1 1 (by omega)) (carry_bounded p L ha.2.2.1 2 (by omega))
    hh1 hh2 (by decide) htLow2 ht1 he1.symm
  have hhi1 : carry p (L-1) = 1 := by omega
  have hp1 : p 1 = 18 := by simpa only [hhi1] using hp1Raw
  have hl2 : carry p 2 = 1 := hl2Raw.trans hhi1
  have ht2 := high_transition p L 2 ha (by omega)
  have htLow3 := (folded_carry_transition p L 2 (by omega) ha.2.2.2.1).1
  change carry p 3 = (p 2 + carry p 2)/10 at htLow3
  rw [hl2] at htLow3
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 =
    (p 2 + carry p 2)%10 + (p 1 + carry p (L-2))%10 at he2
  rw [h2, hp1, hl2] at he2
  obtain ⟨hp2, hl3⟩ := growing_selected_third_scalar
    (p 2) (carry p 3) (carry p (L-2)) (carry p (L-3))
    (ha.2.2.1 2 (by omega)) (carry_bounded p L ha.2.2.1 3 (by omega))
    hh2 hh3 htLow3 ht2 he2.symm
  have ht3 := high_transition p L 3 ha (by omega)
  have htLow4 := (folded_carry_transition p L 3 (by omega) ha.2.2.2.1).1
  change carry p 4 = (p 3 + carry p 3)/10 at htLow4
  rw [hl3] at htLow4
  have he3 := growing_emission p L 3 ha (by decide) (by omega) hg
  change nextColumns p L 3 =
    (p 3 + carry p 3)%10 + (p 2 + carry p (L-3))%10 at he3
  rw [h3, hp2, hl3] at he3
  obtain ⟨hp3, hl4, hbc, hfc⟩ := growing_selected_fourth_scalar
    (p 3) (carry p 4) (carry p (L-2)) (carry p (L-3)) (carry p (L-4))
    (ha.2.2.1 3 (by omega)) (carry_bounded p L ha.2.2.1 4 (by omega))
    hh2 hh3 hh4 htLow4 ht3 he3.symm
  have hl0 : carry p 0 = 0 := rfl
  refine ⟨carry p (L-2), carry p (L-3), carry p (L-4),
    hh2, hh3, hh4, hbc, hfc, hl3.symm, hl4.symm, rfl, ?_, ?_, ?_⟩
  · simp only [hp0, hp1, hp2, hp3]
  · simp only [hl0, hl1, hl2, hl3, hl4]
  · simp only [hg, hhi1]

private theorem actual_selected_fourteen_three_predecessor_profile
    (k W : Nat) (d : Nat → Nat)
    (hk : 4 ≤ k) (hc : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 14) (h1 : columnSum d W 1 = 10)
    (h2 : columnSum d W 2 = 4) (h3 : columnSum d W 3 = 5) :
    ∃ t u : Nat → Nat, ∃ b f : Nat,
      6 ≤ W ∧
      Canonical (orbit 196 (k-2)) t W ∧
      Canonical (orbit 196 (k-3)) u (W-1) ∧
      Admissible W (columnSum t W) ∧
      Admissible (W-1) (columnSum u (W-1)) ∧
      5 ≤ W-1 ∧ b ≤ 1 ∧ f ≤ b ∧
      carry (columnSum t W) W = 0 ∧
      carry (columnSum u (W-1)) (W-1) = 1 ∧
      nextWidth (columnSum t W) W = W ∧
      nextWidth (columnSum u (W-1)) (W-1) = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum u (W-1)) (W-1) i = columnSum t W i) ∧
      [columnSum t W 0, columnSum t W 1, columnSum t W 2, columnSum t W 3] =
        [3, 12, 10, 10] ∧
      [carry (columnSum t W) 0, carry (columnSum t W) 1,
        carry (columnSum t W) 2, carry (columnSum t W) 3,
        carry (columnSum t W) 4] = [0, 0, 1, 1, 1] ∧
      [carry (columnSum t W) W, carry (columnSum t W) (W-1),
        carry (columnSum t W) (W-2), carry (columnSum t W) (W-3),
        carry (columnSum t W) (W-4)] = [0, 1, 1, 1, 1] ∧
      b = carry (columnSum u (W-1)) 3 ∧
      b = carry (columnSum u (W-1)) 4 ∧
      f = carry (columnSum u (W-1)) ((W-1)-4) ∧
      [columnSum u (W-1) 0, columnSum u (W-1) 1,
        columnSum u (W-1) 2, columnSum u (W-1) 3] =
        [12, 18, 1+9*b, 9+9*b] ∧
      [carry (columnSum u (W-1)) 0, carry (columnSum u (W-1)) 1,
        carry (columnSum u (W-1)) 2, carry (columnSum u (W-1)) 3,
        carry (columnSum u (W-1)) 4] = [0, 1, 1, b, b] ∧
      [carry (columnSum u (W-1)) (W-1),
        carry (columnSum u (W-1)) ((W-1)-1),
        carry (columnSum u (W-1)) ((W-1)-2),
        carry (columnSum u (W-1)) ((W-1)-3),
        carry (columnSum u (W-1)) ((W-1)-4)] = [1, 1, b, b, f] := by
  obtain ⟨s, hcs, _hs, _hsng, _hws, _hes,
      hs0, hs1, hs2, hs3, _hsl, _hsh⟩ :=
    actual_nongrowing_pullback k W d 14 10 4 5
      (fun p L => p 0 = 7 ∧ p 1 = 5 ∧ p 2 = 2 ∧ p 3 = 2 ∧
        [carry p 0, carry p 1, carry p 2, carry p 3, carry p 4] =
          [0, 0, 0, 0, 0] ∧
        [carry p L, carry p (L-1), carry p (L-2), carry p (L-3), carry p (L-4)] =
          [0, 0, 0, 0, 1])
      (by omega) hc hW h0 h1 h2 h3
      (fun p L ha hL hp0 hp1 hp2 hp3 => by
        simpa only using incoming_fourteen_affine p L 1 0 0 ha hL
          (by decide) (by decide) (by decide) hp0 hp1 hp2 hp3)
  obtain ⟨t, hctRaw, ht, htng, hwt, _het,
      ht0, ht1, ht2, ht3, htl, hth⟩ :=
    actual_nongrowing_pullback (k-1) W s 7 5 2 2
      (fun p L => p 0 = 3 ∧ p 1 = 12 ∧ p 2 = 10 ∧ p 3 = 10 ∧
        [carry p 0, carry p 1, carry p 2, carry p 3, carry p 4] =
          [0, 0, 1, 1, 1] ∧
        [carry p L, carry p (L-1), carry p (L-2), carry p (L-3), carry p (L-4)] =
          [0, 1, 1, 1, 1])
      (by omega) hcs hW hs0 hs1 hs2 hs3
      (fun p L ha hL hp0 hp1 hp2 hp3 => by
        simpa only using incoming_seven_affine p L 1 0 0 ha hL
          (by decide) (by decide) (by decide) hp0 hp1 hp2 hp3)
  have htimeT : k-1-1 = k-2 := by omega
  have hct : Canonical (orbit 196 (k-2)) t W := by
    simpa only [htimeT] using hctRaw
  obtain ⟨u, L, hcuRaw, hu, hL, hwu, heu⟩ :=
    actual_predecessor (k-2) W t (by omega) hct hW
  have hu0 := (heu 0 (by omega)).trans ht0
  have hu1 := (heu 1 (by omega)).trans ht1
  have hu2 := (heu 2 (by omega)).trans ht2
  have hu3 := (heu 3 (by omega)).trans ht3
  have hg : carry (columnSum u L) L = 1 := by
    by_cases hng : carry (columnSum u L) L = 0
    · obtain ⟨huHead, huSecond⟩ :=
        nongrowing_three_large_second (columnSum u L) L 1 hu hL (by decide)
          hng hu0 hu1
      have hactual :=
        P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal.actual196_outer_one_tail
          ((k-2)-1) u L hcuRaw huHead
      have hbound := hactual.1
      omega
    · have hbit := carry_bounded (columnSum u L) L hu.2.2.1 L (Nat.le_refl L)
      omega
  obtain ⟨b, c, f, hb, hcBit, _hf, hbc, hfc, hbCut, hcCut, hfCut,
      hup, hul, huh⟩ :=
    growing_three_twelve_ten_ten_profile (columnSum u L) L hu hL hg
      hu0 hu1 hu2 hu3
  rcases List.cons.inj hup with ⟨hup0, hupTail1⟩
  rcases List.cons.inj hupTail1 with ⟨hup1, hupTail2⟩
  rcases List.cons.inj hupTail2 with ⟨hup2, hupTail3⟩
  have hup3 := (List.cons.inj hupTail3).1
  have hL5 : 5 ≤ L :=
    twelve_nine_affine_width_at_least_five u L c hL hup0 hup3
  have htimeU : k-2-1 = k-3 := by omega
  have hcu : Canonical (orbit 196 (k-3)) u L := by
    simpa only [htimeU] using hcuRaw
  have hbcEq : b = c := by
    by_cases heq : b = c
    · exact heq
    · have hb0 : b = 0 := by omega
      have hc1 : c = 1 := by omega
      obtain ⟨v, K, _hcv, hv, hK, _hwv, hev⟩ :=
        actual_predecessor (k-3) L u (by omega) hcu hL5
      have hv0 := (hev 0 (by omega)).trans hup0
      have hv1 := (hev 1 (by omega)).trans hup1
      have hv2 : nextColumns (columnSum v K) K 2 = 1 := by
        simpa only [hb0] using (hev 2 (by omega)).trans hup2
      have hv3 : nextColumns (columnSum v K) K 3 = 18 := by
        simpa only [hc1] using (hev 3 (by omega)).trans hup3
      exact False.elim (twelve_eighteen_one_eighteen_no_image
        (columnSum v K) K hv hK hv0 hv1 hv2 hv3)
  rw [← hbcEq] at hcCut hup hul huh
  have hfLe : f ≤ b := by omega
  have hnonzero : carry (columnSum u L) L ≠ 0 := by omega
  have hLW : L+1 = W := by
    simpa only [nextWidth, if_neg hnonzero] using hwu
  have hLwidth : L = W-1 := by omega
  subst L
  refine ⟨t, u, b, f, by omega, hct, hcu, ht, hu, hL5, hb, hfLe,
    htng, hg, hwt, hwu, heu, ?_, htl, hth, hbCut, hcCut, hfCut, hup, hul, huh⟩
  simp only [ht0, ht1, ht2, ht3]

/-- A necessary first incoming edge, with both actual fourth-carry cases retained. -/
theorem actual196_ten_twelve_eleven_nine_first_incoming_profile
    (k W : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hc : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 12)
    (h2 : columnSum d W 2 = 11) (h3 : columnSum d W 3 = 9) :
    ∃ a : Nat → Nat, ∃ c : Nat,
      Canonical (orbit 196 (k-1)) a W ∧
      Admissible W (columnSum a W) ∧
      carry (columnSum a W) W = 0 ∧
      nextWidth (columnSum a W) W = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum a W) W i = columnSum d W i) ∧
      c ≤ 1 ∧ c = carry (columnSum a W) 4 ∧
      [columnSum a W 0, columnSum a W 1, columnSum a W 2, columnSum a W 3] =
        [5, 6, 5, 9+5*c] ∧
      [carry (columnSum a W) 0, carry (columnSum a W) 1,
        carry (columnSum a W) 2, carry (columnSum a W) 3,
        carry (columnSum a W) 4] = [0, 0, 0, 0, c] ∧
      [carry (columnSum a W) W, carry (columnSum a W) (W-1),
        carry (columnSum a W) (W-2), carry (columnSum a W) (W-3),
        carry (columnSum a W) (W-4)] = [0, 0, 0, 1, 1] := by
  obtain ⟨a, hca, ha, hng, hwidth, he, c, hc1, hc4, hp, hl, hh⟩ :=
    actual_nongrowing_pullback k W d 10 12 11 9
      (fun p L => ∃ c : Nat, c ≤ 1 ∧ c = carry p 4 ∧
        [p 0, p 1, p 2, p 3] = [5, 6, 5, 9+5*c] ∧
        [carry p 0, carry p 1, carry p 2, carry p 3, carry p 4] =
          [0, 0, 0, 0, c] ∧
        [carry p L, carry p (L-1), carry p (L-2),
          carry p (L-3), carry p (L-4)] = [0, 0, 0, 1, 1])
      hk hc hW h0 h1 h2 h3 incoming_ten_twelve_eleven_nine
  exact ⟨a, c, hca, ha, hng, hwidth, he, hc1, hc4, hp, hl, hh⟩

/-- A necessary two-predecessor profile; the fourth14 alternative is excluded
using the accepted growing-nine boundary on the SAME growing predecessor. -/
theorem actual196_ten_twelve_eleven_nine_two_predecessor_profile
    (k W : Nat) (d : Nat → Nat)
    (hk : 4 ≤ k) (hc : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 12)
    (h2 : columnSum d W 2 = 11) (h3 : columnSum d W 3 = 9) :
    ∃ a r : Nat → Nat, ∃ b c e f : Nat,
      Canonical (orbit 196 (k-1)) a W ∧
      Canonical (orbit 196 (k-2)) r (W-1) ∧
      Admissible W (columnSum a W) ∧
      Admissible (W-1) (columnSum r (W-1)) ∧
      4 ≤ W-1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1 ∧
      carry (columnSum a W) W = 0 ∧
      carry (columnSum r (W-1)) (W-1) = 1 ∧
      nextWidth (columnSum a W) W = W ∧
      nextWidth (columnSum r (W-1)) (W-1) = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum a W) W i = columnSum d W i) ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum r (W-1)) (W-1) i = columnSum a W i) ∧
      [columnSum a W 0, columnSum a W 1, columnSum a W 2, columnSum a W 3] =
        [5, 6, 5, 9] ∧
      [carry (columnSum a W) 0, carry (columnSum a W) 1,
        carry (columnSum a W) 2, carry (columnSum a W) 3,
        carry (columnSum a W) 4] = [0, 0, 0, 0, 0] ∧
      [carry (columnSum a W) W, carry (columnSum a W) (W-1),
        carry (columnSum a W) (W-2), carry (columnSum a W) (W-3),
        carry (columnSum a W) (W-4)] = [0, 0, 0, 1, 1] ∧
      b = carry (columnSum r (W-1)) 2 ∧
      c = carry (columnSum r (W-1)) 3 ∧
      e = carry (columnSum r (W-1)) 4 ∧
      f = carry (columnSum r (W-1)) ((W-1)-4) ∧
      [columnSum r (W-1) 0, columnSum r (W-1) 1,
        columnSum r (W-1) 2, columnSum r (W-1) 3] =
        [14, 1+9*b, 4+9*c, 5+9*e] ∧
      [carry (columnSum r (W-1)) 0, carry (columnSum r (W-1)) 1,
        carry (columnSum r (W-1)) 2, carry (columnSum r (W-1)) 3,
        carry (columnSum r (W-1)) 4] = [0, 1, b, c, e] ∧
      [carry (columnSum r (W-1)) (W-1),
        carry (columnSum r (W-1)) ((W-1)-1),
        carry (columnSum r (W-1)) ((W-1)-2),
        carry (columnSum r (W-1)) ((W-1)-3),
        carry (columnSum r (W-1)) ((W-1)-4)] = [1, b, c, e, f] := by
  obtain ⟨a, c0, hca, ha, hng, hwa, hea, hcbit, _hc4, hp, hl, hh⟩ :=
    actual196_ten_twelve_eleven_nine_first_incoming_profile
      k W d (by omega) hc hW h0 h1 h2 h3
  rcases List.cons.inj hp with ⟨hp0, hpTail1⟩
  rcases List.cons.inj hpTail1 with ⟨hp1, hpTail2⟩
  rcases List.cons.inj hpTail2 with ⟨hp2, hpTail3⟩
  have hp3 := (List.cons.inj hpTail3).1
  have hh4 : carry (columnSum a W) (W-4) = 1 :=
    (List.cons.inj (List.cons.inj (List.cons.inj
      (List.cons.inj (List.cons.inj hh).2).2).2).2).1
  obtain ⟨r, hcrRaw, hr, hR, hgr, hwr, her⟩ :=
    actual_five_six_five_returned_growing_predecessor
      (k-1) W c0 a (by omega) hca hW hcbit hp0 hp1 hp2 hp3
  have hRwidth : (W-1)+1 = W := by omega
  have hupperNext : carry (nextColumns (columnSum r (W-1)) (W-1))
      (((W-1)+1)-4) = 1 := by
    rw [hRwidth]
    exact (carry_congr_upto
      (nextColumns (columnSum r (W-1)) (W-1)) (columnSum a W) W her
      (W-4) (Nat.sub_le W 4)).trans hh4
  have hcZero : c0 = 0 := by
    by_cases hz : c0 = 0
    · exact hz
    · have hcOne : c0 = 1 := by omega
      have hr3 : nextColumns (columnSum r (W-1)) (W-1) 3 = 14 := by
        simpa only [hcOne] using (her 3 (by omega)).trans hp3
      exact False.elim (growing_five_six_five_fourteen_upper_four_impossible
        (columnSum r (W-1)) (W-1) hr hR hgr
        ((her 0 (by omega)).trans hp0) ((her 1 (by omega)).trans hp1)
        ((her 2 (by omega)).trans hp2) hr3 hupperNext)
  have hp3nine : columnSum a W 3 = 9 := by
    simpa only [hcZero] using hp3
  obtain ⟨b, c, e, f, hb, hc', he, hf, hbc, hcc, hec, hfc, hrp, hrl, hrh⟩ :=
    growing_five_six_five_nine_profile (columnSum r (W-1)) (W-1) hr hR hgr
      ((her 0 (by omega)).trans hp0) ((her 1 (by omega)).trans hp1)
      ((her 2 (by omega)).trans hp2) ((her 3 (by omega)).trans hp3nine)
  have htime : k-1-1 = k-2 := by omega
  have hcr : Canonical (orbit 196 (k-2)) r (W-1) := by
    simpa only [htime] using hcrRaw
  refine ⟨a, r, b, c, e, f, hca, hcr, ha, hr, hR, hb, hc', he, hf,
    hng, hgr, hwa, hwr, hea, her, ?_, ?_, hh, hbc, hcc, hec, hfc,
    hrp, hrl, hrh⟩
  · simp only [hp0, hp1, hp2, hp3nine]
  · simpa only [hcZero] using hl

/-- Three more actual predecessors select the unique surviving affine port.
This is a necessary profile; no occurrence or total branch exclusion is asserted. -/
theorem actual196_ten_twelve_eleven_nine_selected_two_predecessor_profile
    (k W : Nat) (d : Nat → Nat)
    (hk : 5 ≤ k) (hc : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 12)
    (h2 : columnSum d W 2 = 11) (h3 : columnSum d W 3 = 9) :
    ∃ a r : Nat → Nat, ∃ f : Nat,
      6 ≤ W ∧
      Canonical (orbit 196 (k-1)) a W ∧
      Canonical (orbit 196 (k-2)) r (W-1) ∧
      Admissible W (columnSum a W) ∧
      Admissible (W-1) (columnSum r (W-1)) ∧
      5 ≤ W-1 ∧ f ≤ 1 ∧
      carry (columnSum a W) W = 0 ∧
      carry (columnSum r (W-1)) (W-1) = 1 ∧
      nextWidth (columnSum a W) W = W ∧
      nextWidth (columnSum r (W-1)) (W-1) = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum a W) W i = columnSum d W i) ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum r (W-1)) (W-1) i = columnSum a W i) ∧
      [columnSum a W 0, columnSum a W 1, columnSum a W 2, columnSum a W 3] =
        [5, 6, 5, 9] ∧
      [carry (columnSum a W) 0, carry (columnSum a W) 1,
        carry (columnSum a W) 2, carry (columnSum a W) 3,
        carry (columnSum a W) 4] = [0, 0, 0, 0, 0] ∧
      [carry (columnSum a W) W, carry (columnSum a W) (W-1),
        carry (columnSum a W) (W-2), carry (columnSum a W) (W-3),
        carry (columnSum a W) (W-4)] = [0, 0, 0, 1, 1] ∧
      f = carry (columnSum r (W-1)) ((W-1)-4) ∧
      [columnSum r (W-1) 0, columnSum r (W-1) 1,
        columnSum r (W-1) 2, columnSum r (W-1) 3] = [14, 10, 4, 5] ∧
      [carry (columnSum r (W-1)) 0, carry (columnSum r (W-1)) 1,
        carry (columnSum r (W-1)) 2, carry (columnSum r (W-1)) 3,
        carry (columnSum r (W-1)) 4] = [0, 1, 1, 0, 0] ∧
      [carry (columnSum r (W-1)) (W-1),
        carry (columnSum r (W-1)) ((W-1)-1),
        carry (columnSum r (W-1)) ((W-1)-2),
        carry (columnSum r (W-1)) ((W-1)-3),
        carry (columnSum r (W-1)) ((W-1)-4)] = [1, 1, 0, 0, f] := by
  obtain ⟨a, r, b, c, e, f, hca, hcr, ha, hr, hR, hb, hcBit, heBit, hf,
      hng, hgr, hwa, hwr, hea, her, hpa, hla, hha, _hbc, _hcc, _hec, hfc,
      hrp, hrl, hrh⟩ :=
    actual196_ten_twelve_eleven_nine_two_predecessor_profile
      k W d (by omega) hc hW h0 h1 h2 h3
  rcases List.cons.inj hrp with ⟨hr0, hrTail1⟩
  rcases List.cons.inj hrTail1 with ⟨hr1, hrTail2⟩
  rcases List.cons.inj hrTail2 with ⟨hr2, hrTail3⟩
  have hr3 := (List.cons.inj hrTail3).1
  have hR5 : 5 ≤ W-1 :=
    fourteen_affine_width_at_least_five r (W-1) b c hR hr1 hr2
  obtain ⟨hb1, hc0, he0⟩ :=
    actual_fourteen_affine_bits (k-2) (W-1) b c e r
      (by omega) hcr hR5 hb hcBit heBit hr0 hr1 hr2 hr3
  rw [hb1, hc0, he0] at hrp hrl hrh
  refine ⟨a, r, f, by omega, hca, hcr, ha, hr, hR5, hf,
    hng, hgr, hwa, hwr, hea, her, hpa, hla, hha, hfc, ?_, ?_, ?_⟩
  · simpa only using hrp
  · simpa only using hrl
  · simpa only using hrh

/-- A further positive-time predecessor removes the mixed third/fourth carry arm.
Both remaining correlated growing profiles are retained. -/
theorem actual196_ten_twelve_eleven_nine_fifth_predecessor_profile
    (k W : Nat) (d : Nat → Nat)
    (hk : 6 ≤ k) (hc : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 12)
    (h2 : columnSum d W 2 = 11) (h3 : columnSum d W 3 = 9) :
    ∃ t u : Nat → Nat, ∃ b f : Nat,
      7 ≤ W ∧
      Canonical (orbit 196 (k-4)) t (W-1) ∧
      Canonical (orbit 196 (k-5)) u (W-2) ∧
      Admissible (W-1) (columnSum t (W-1)) ∧
      Admissible (W-2) (columnSum u (W-2)) ∧
      5 ≤ W-2 ∧ b ≤ 1 ∧ f ≤ b ∧
      carry (columnSum t (W-1)) (W-1) = 0 ∧
      carry (columnSum u (W-2)) (W-2) = 1 ∧
      nextWidth (columnSum t (W-1)) (W-1) = W-1 ∧
      nextWidth (columnSum u (W-2)) (W-2) = W-1 ∧
      (∀ i : Nat, i < W-1 →
        nextColumns (columnSum u (W-2)) (W-2) i = columnSum t (W-1) i) ∧
      [columnSum t (W-1) 0, columnSum t (W-1) 1,
        columnSum t (W-1) 2, columnSum t (W-1) 3] = [3, 12, 10, 10] ∧
      [carry (columnSum t (W-1)) 0, carry (columnSum t (W-1)) 1,
        carry (columnSum t (W-1)) 2, carry (columnSum t (W-1)) 3,
        carry (columnSum t (W-1)) 4] = [0, 0, 1, 1, 1] ∧
      [carry (columnSum t (W-1)) (W-1),
        carry (columnSum t (W-1)) ((W-1)-1),
        carry (columnSum t (W-1)) ((W-1)-2),
        carry (columnSum t (W-1)) ((W-1)-3),
        carry (columnSum t (W-1)) ((W-1)-4)] = [0, 1, 1, 1, 1] ∧
      b = carry (columnSum u (W-2)) 3 ∧
      b = carry (columnSum u (W-2)) 4 ∧
      f = carry (columnSum u (W-2)) ((W-2)-4) ∧
      [columnSum u (W-2) 0, columnSum u (W-2) 1,
        columnSum u (W-2) 2, columnSum u (W-2) 3] =
        [12, 18, 1+9*b, 9+9*b] ∧
      [carry (columnSum u (W-2)) 0, carry (columnSum u (W-2)) 1,
        carry (columnSum u (W-2)) 2, carry (columnSum u (W-2)) 3,
        carry (columnSum u (W-2)) 4] = [0, 1, 1, b, b] ∧
      [carry (columnSum u (W-2)) (W-2),
        carry (columnSum u (W-2)) ((W-2)-1),
        carry (columnSum u (W-2)) ((W-2)-2),
        carry (columnSum u (W-2)) ((W-2)-3),
        carry (columnSum u (W-2)) ((W-2)-4)] = [1, 1, b, b, f] := by
  obtain ⟨_a, r, _fR, _hW6, _hca, hcr, _ha, _hr, hR5, _hfR,
      _hng, _hgr, _hwa, _hwr, _hea, _her, _hpa, _hla, _hha, _hfc,
      hrp, _hrl, _hrh⟩ :=
    actual196_ten_twelve_eleven_nine_selected_two_predecessor_profile
      k W d (by omega) hc hW h0 h1 h2 h3
  rcases List.cons.inj hrp with ⟨hr0, hrTail1⟩
  rcases List.cons.inj hrTail1 with ⟨hr1, hrTail2⟩
  rcases List.cons.inj hrTail2 with ⟨hr2, hrTail3⟩
  have hr3 := (List.cons.inj hrTail3).1
  obtain ⟨t, u, b, f, hR6, hrest⟩ :=
    actual_selected_fourteen_three_predecessor_profile
      (k-2) (W-1) r (by omega) hcr hR5 hr0 hr1 hr2 hr3
  have htimeT : k-2-2 = k-4 := by omega
  have htimeU : k-2-3 = k-5 := by omega
  have hwidthU : W-1-1 = W-2 := by omega
  refine ⟨t, u, b, f, by omega, ?_⟩
  simpa only [htimeT, htimeU, hwidthU] using hrest

#print axioms P196.Actual196NongrowthAdjacency.TenTwelveElevenNineIncomingProfile.actual196_ten_twelve_eleven_nine_first_incoming_profile
#print axioms P196.Actual196NongrowthAdjacency.TenTwelveElevenNineIncomingProfile.actual196_ten_twelve_eleven_nine_two_predecessor_profile

#print axioms P196.Actual196NongrowthAdjacency.TenTwelveElevenNineIncomingProfile.actual196_ten_twelve_eleven_nine_selected_two_predecessor_profile

#print axioms P196.Actual196NongrowthAdjacency.TenTwelveElevenNineIncomingProfile.actual196_ten_twelve_eleven_nine_fifth_predecessor_profile

end P196.Actual196NongrowthAdjacency.TenTwelveElevenNineIncomingProfile
