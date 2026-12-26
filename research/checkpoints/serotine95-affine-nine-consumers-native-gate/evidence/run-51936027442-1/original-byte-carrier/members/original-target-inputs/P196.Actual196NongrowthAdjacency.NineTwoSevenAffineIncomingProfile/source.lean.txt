import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.NineTwoSevenAffineIncomingProfile
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! Necessary SAME-row predecessor of the remaining eighteen-headed return.
The source retains all original bits and both actual carry arrays.
Nine shared declarations are reused verbatim from the accepted returned-nine
source. Only the second/third/fourth scalar transitions, small second-output
obstruction and their new canonical composition are new.
Source-only until strict native compilation, replay and full imported audit.
No actual occurrence, complete branch exclusion or P196 resolution is claimed. -/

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

private theorem ng_0_0_9
    (x a b : Nat) (h : NgCell x 0 0 9 a b) :
    x = 4 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem growing_head_nine
    (x a b : Nat) (h : GrowingHead x a b 9) :
    x = 18 ∧ a = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _he, _ht⟩
  omega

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

private theorem ng_two_seven_second
    (x a z b : Nat) (hb : b ≤ 1)
    (h : NgCell x 0 1 (2+5*b) a z) :
    x = 11+2*b ∧ a = 1 ∧ z = b := by
  rcases h with ⟨_hx, _ha, _hz, _hl, _hh, _he⟩
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases hbCases with rfl | rfl <;>
    simp only [Nat.zero_add, Nat.add_zero, Nat.reduceMul,
      Nat.reduceAdd, Nat.reduceSub] at * <;> omega

private theorem ng_two_seven_third
    (x a z b c : Nat) (hb : b ≤ 1) (hc : c ≤ 1)
    (h : NgCell x 1 b (2+10*(1-b)+5*c) a z) :
    x = 5+5*b+3*c ∧ a = b ∧ z = 1-c := by
  rcases h with ⟨_hx, _ha, _hz, _hl, _hh, _he⟩
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases hbCases with rfl | rfl <;> rcases hcCases with rfl | rfl <;>
    simp only [Nat.zero_add, Nat.add_zero, Nat.reduceMul,
      Nat.reduceAdd, Nat.reduceSub] at * <;> omega

private theorem ng_two_seven_fourth
    (x a z b c e : Nat) (hb : b ≤ 1) (hc : c ≤ 1) (he : e ≤ 1)
    (h : NgCell x b (1-c) (2+b+10*(1-c)+(5-b)*e) a z) :
    x = 1+15*(1-c)+2*e ∧ a = 1-c ∧ z = e*(1-b) := by
  rcases h with ⟨_hx, _ha, _hz, _hl, _hh, _he⟩
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  have heCases : e = 0 ∨ e = 1 := by omega
  rcases hbCases with rfl | rfl <;> rcases hcCases with rfl | rfl <;>
    rcases heCases with rfl | rfl <;>
    simp only [Nat.zero_add, Nat.add_zero, Nat.reduceMul,
      Nat.reduceAdd, Nat.reduceSub] at * <;> omega

private theorem growing_nine_small_second_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 2 ≤ L)
    (hg : carry p L = 1) (h0 : nextColumns p L 0 = 9)
    (h1 : nextColumns p L 1 ≤ 7) : False := by
  obtain ⟨hp0, hl1⟩ := growing_head_nine
    (p 0) (carry p 1) (carry p (L-1)) (growing_head p L 9 ha hg h0)
  have hb := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have he := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1 + carry p 1)%10 + (p 0 + carry p (L-1))%10 at he
  rw [hp0, hl1] at he
  have hbCases : carry p (L-1) = 0 ∨ carry p (L-1) = 1 := by omega
  rcases hbCases with hzero | hone
  · rw [hzero] at he
    simp only [Nat.add_zero, Nat.reduceMod] at he
    omega
  · rw [hone] at he
    simp only [Nat.reduceAdd, Nat.reduceMod] at he
    omega

private theorem nongrowing_profile
    (p : Nat → Nat) (L b c e : Nat)
    (ha : Admissible L p) (hL : 4 ≤ L)
    (hb : b ≤ 1) (hc : c ≤ 1) (he : e ≤ 1)
    (hng : carry p L = 0)
    (h0 : nextColumns p L 0 = 9) (h1 : nextColumns p L 1 = 2+5*b)
    (h2 : nextColumns p L 2 = 2+10*(1-b)+5*c)
    (h3 : nextColumns p L 3 = 2+b+10*(1-c)+(5-b)*e) :
    [p 0, p 1, p 2, p 3] = [4,11+2*b,5+5*b+3*c,1+15*(1-c)+2*e] ∧
    [carry p 0, carry p 1, carry p 2, carry p 3, carry p 4] =
      [0,0,1,b,1-c] ∧
    [carry p L, carry p (L-1), carry p (L-2), carry p (L-3), carry p (L-4)] =
      [0,1,b,1-c,e*(1-b)] := by
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0, hl1, hh1⟩ := ng_0_0_9
    (p 0) (carry p 1) (carry p (L-1))
    (ng_cell p L 0 0 0 9 ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1, hl2, hh2⟩ := ng_two_seven_second
    (p 1) (carry p 2) (carry p (L-2)) b hb
    (ng_cell p L 1 0 1 (2+5*b) ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2, hl3, hh3⟩ := ng_two_seven_third
    (p 2) (carry p 3) (carry p (L-3)) b c hb hc
    (ng_cell p L 2 1 b (2+10*(1-b)+5*c) ha (by omega) hng hl2 hh2 h2)
  obtain ⟨hp3, hl4, hh4⟩ := ng_two_seven_fourth
    (p 3) (carry p 4) (carry p (L-4)) b c e hb hc he
    (ng_cell p L 3 b (1-c) (2+b+10*(1-c)+(5-b)*e)
      ha (by omega) hng hl3 hh3 h3)
  exact ⟨by simp only [hp0, hp1, hp2, hp3],
    by simp only [hl0, hl1, hl2, hl3, hl4],
    by simp only [hng, hh1, hh2, hh3, hh4]⟩

/-- The SAME canonical predecessor is nongrowing and has both complete cuts. -/
theorem actual196_nine_two_seven_affine_incoming_profile
    (k W b c e : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (hb : b ≤ 1) (hc : c ≤ 1) (he : e ≤ 1)
    (h0 : columnSum d W 0 = 9) (h1 : columnSum d W 1 = 2+5*b)
    (h2 : columnSum d W 2 = 2+10*(1-b)+5*c)
    (h3 : columnSum d W 3 = 2+b+10*(1-c)+(5-b)*e) :
    ∃ a : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) a L ∧
      Admissible L (columnSum a L) ∧ 4 ≤ L ∧
      nextWidth (columnSum a L) L = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum a L) L i = columnSum d W i) ∧
      carry (columnSum a L) L = 0 ∧ L = W ∧
      [(columnSum a L) 0, (columnSum a L) 1, (columnSum a L) 2, (columnSum a L) 3] =
        [4,11+2*b,5+5*b+3*c,1+15*(1-c)+2*e] ∧
      [carry (columnSum a L) 0, carry (columnSum a L) 1, carry (columnSum a L) 2,
        carry (columnSum a L) 3, carry (columnSum a L) 4] = [0,0,1,b,1-c] ∧
      [carry (columnSum a L) L, carry (columnSum a L) (L-1), carry (columnSum a L) (L-2),
        carry (columnSum a L) (L-3), carry (columnSum a L) (L-4)] = [0,1,b,1-c,e*(1-b)] := by
  obtain ⟨a, L, hprev, ha, hL, hstep, hcols⟩ :=
    actual_predecessor k W d hk hcanon hW
  have ht0 : nextColumns (columnSum a L) L 0 = 9 :=
    (hcols 0 (by omega)).trans h0
  have ht1 : nextColumns (columnSum a L) L 1 = 2+5*b :=
    (hcols 1 (by omega)).trans h1
  have ht2 : nextColumns (columnSum a L) L 2 = 2+10*(1-b)+5*c :=
    (hcols 2 (by omega)).trans h2
  have ht3 : nextColumns (columnSum a L) L 3 = 2+b+10*(1-c)+(5-b)*e :=
    (hcols 3 (by omega)).trans h3
  have hng : carry (columnSum a L) L = 0 := by
    apply Decidable.byContradiction
    intro hn
    have hbound := carry_bounded (columnSum a L) L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry (columnSum a L) L = 1 := by omega
    have hsmall : nextColumns (columnSum a L) L 1 ≤ 7 := by omega
    exact growing_nine_small_second_impossible
      (columnSum a L) L ha (by omega) hg ht0 hsmall
  have hwidth : L = W := by
    simpa only [nextWidth, if_pos hng] using hstep
  exact ⟨a, L, hprev, ha, hL, hstep, hcols, hng, hwidth,
    nongrowing_profile (columnSum a L) L b c e ha hL hb hc he hng ht0 ht1 ht2 ht3⟩

#print axioms P196.Actual196NongrowthAdjacency.NineTwoSevenAffineIncomingProfile.actual196_nine_two_seven_affine_incoming_profile
end P196.Actual196NongrowthAdjacency.NineTwoSevenAffineIncomingProfile
