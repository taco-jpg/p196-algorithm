import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.ReturnedNineFourteenIncomingProfile

open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! Necessary incoming profiles for the SAME actual196 canonical row.
The fourteen retained helpers and five scalar proofs are preserved from
the root's saved partial source. The complete NG/G constructions and actual
wrapper retain all width, whole-column, and low/reflected-cut correlations.
Source-only until actual native verification; no occurrence or exclusion claim. -/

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

private theorem ng_0_0_9
    (x a b : Nat) (h : NgCell x 0 0 9 a b) :
    x = 4 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_1_14
    (x a b : Nat) (h : NgCell x 0 1 14 a b) :
    x = 17 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem growing_head_nine
    (x a b : Nat) (h : GrowingHead x a b 9) :
    x = 18 ∧ a = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _he, _ht⟩
  omega

private theorem growing_fourteen_second
    (x b c : Nat) (_hx : x ≤ 18) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (_hback : b = (x+c)/10)
    (_hout : (x+1)%10 + (18+b)%10 = 14) :
    x = 5+9*b := by
  have hb : b = 0 ∨ b = 1 := by omega
  have hc : c = 0 ∨ c = 1 := by omega
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · change 0 = x/10 at _hback
    change (x+1)%10 + 8 = 14 at _hout
    omega
  · change 0 = (x+1)/10 at _hback
    change (x+1)%10 + 8 = 14 at _hout
    omega
  · change 1 = x/10 at _hback
    change (x+1)%10 + 9 = 14 at _hout
    omega
  · change 1 = (x+1)/10 at _hback
    change (x+1)%10 + 9 = 14 at _hout
    omega

private theorem growing_ten_third
    (x b c d : Nat) (_hx : x ≤ 18)
    (_hb : b ≤ 1) (_hc : c ≤ 1) (_hd : d ≤ 1)
    (_hback : c = (x+d)/10)
    (_hout : (x+b)%10 + (5+9*b+c)%10 = 10) :
    x = 5+9*c := by
  have hb : b = 0 ∨ b = 1 := by omega
  have hc : c = 0 ∨ c = 1 := by omega
  have hd : d = 0 ∨ d = 1 := by omega
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;>
    simp only [Nat.zero_add, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd,
      Nat.reduceMod] at _hback _hout ⊢ <;> omega

private theorem five_nine_low_carry
    (b c : Nat) (hb : b ≤ 1) (hc : c ≤ 1) :
    (5+9*b+c)/10 = b := by
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases hbCases with rfl | rfl <;> rcases hcCases with rfl | rfl <;> decide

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

private theorem ng_returned_third
    (x a b v : Nat) (hv : v ≤ 1) (h : NgCell x 1 0 (1+9*v) a b) :
    x = 4*v ∧ a = 0 ∧ b = v := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  have hvCases : v = 0 ∨ v = 1 := by omega
  rcases hvCases with rfl | rfl <;>
    simp only [Nat.zero_add, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd] at * <;>
    omega

private theorem ng_returned_fourth
    (x a b v w : Nat) (hv : v ≤ 1) (hw : w ≤ 1)
    (h : NgCell x 0 v (2+9*w) a b) :
    x = 1+10*v+4*w ∧ a = v ∧ b = w := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  have hvCases : v = 0 ∨ v = 1 := by omega
  have hwCases : w = 0 ∨ w = 1 := by omega
  rcases hvCases with rfl | rfl <;> rcases hwCases with rfl | rfl <;>
    simp only [Nat.zero_add, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd] at * <;>
    omega

private theorem small_growing_output_impossible
    (x b c y : Nat) (hb : b ≤ 1) (hc : c ≤ 1) (hy : y ≤ 2)
    (hout : (x+b)%10 + (5+9*b+c)%10 = y) : False := by
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases hbCases with rfl | rfl <;> rcases hcCases with rfl | rfl <;>
    simp only [Nat.zero_add, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd,
      Nat.reduceMod] at hout <;> omega

private theorem growing_eleven_fourth
    (x c d e : Nat) (_hx : x ≤ 18)
    (_hc : c ≤ 1) (_hd : d ≤ 1) (_he : e ≤ 1)
    (_hback : d = (x+e)/10)
    (_hout : (x+c)%10 + (5+9*c+d)%10 = 11) :
    x = 6+9*d := by
  have hc : c = 0 ∨ c = 1 := by omega
  have hd : d = 0 ∨ d = 1 := by omega
  have he : e = 0 ∨ e = 1 := by omega
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    rcases he with rfl | rfl <;>
    simp only [Nat.zero_add, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd,
      Nat.reduceMod] at _hback _hout ⊢ <;> omega

private theorem six_nine_low_carry
    (b c : Nat) (hb : b ≤ 1) (hc : c ≤ 1) :
    (6+9*b+c)/10 = b := by
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases hbCases with rfl | rfl <;> rcases hcCases with rfl | rfl <;> decide

private theorem nongrowing_profile
    (p : Nat → Nat) (L v w : Nat)
    (ha : Admissible L p) (hL : 4 ≤ L) (hv : v ≤ 1) (hw : w ≤ 1)
    (hng : carry p L = 0)
    (h0 : nextColumns p L 0 = 9) (h1 : nextColumns p L 1 = 14)
    (h2 : nextColumns p L 2 = 1+9*v) (h3 : nextColumns p L 3 = 2+9*w) :
    [p 0, p 1, p 2, p 3] = [4, 17, 4*v, 1+10*v+4*w] ∧
    [carry p 0, carry p 1, carry p 2, carry p 3, carry p 4] = [0, 0, 1, 0, v] ∧
    [carry p L, carry p (L-1), carry p (L-2), carry p (L-3), carry p (L-4)] = [0, 1, 0, v, w] := by
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0, hl1, hh1⟩ := ng_0_0_9
    (p 0) (carry p 1) (carry p (L-1))
    (ng_cell p L 0 0 0 9 ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1, hl2, hh2⟩ := ng_0_1_14
    (p 1) (carry p 2) (carry p (L-2))
    (ng_cell p L 1 0 1 14 ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2, hl3, hh3⟩ := ng_returned_third
    (p 2) (carry p 3) (carry p (L-3)) v hv
    (ng_cell p L 2 1 0 (1+9*v) ha (by omega) hng hl2 hh2 h2)
  obtain ⟨hp3, hl4, hh4⟩ := ng_returned_fourth
    (p 3) (carry p 4) (carry p (L-4)) v w hv hw
    (ng_cell p L 3 0 v (2+9*w) ha (by omega) hng hl3 hh3 h3)
  exact ⟨by simp only [hp0, hp1, hp2, hp3],
    by simp only [hl0, hl1, hl2, hl3, hl4],
    by simp only [hng, hh1, hh2, hh3, hh4]⟩

private theorem growing_profile
    (p : Nat → Nat) (L v w : Nat)
    (ha : Admissible L p) (hL : 4 ≤ L) (hv : v ≤ 1) (hw : w ≤ 1)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 9) (h1 : nextColumns p L 1 = 14)
    (h2 : nextColumns p L 2 = 1+9*v) (h3 : nextColumns p L 3 = 2+9*w) :
    v = 1 ∧ w = 1 ∧
    ∃ b c e f : Nat, b ≤ 1 ∧ c ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1 ∧
      [p 0, p 1, p 2, p 3] = [18, 5+9*b, 5+9*c, 6+9*e] ∧
      [carry p 0, carry p 1, carry p 2, carry p 3, carry p 4] = [0, 1, b, c, e] ∧
      [carry p L, carry p (L-1), carry p (L-2), carry p (L-3), carry p (L-4)] = [1, b, c, e, f] := by
  have hl0 : carry p 0 = 0 := rfl
  obtain ⟨hp0, hl1⟩ := growing_head_nine
    (p 0) (carry p 1) (carry p (L-1)) (growing_head p L 9 ha hg h0)
  have hb := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hc := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hd := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have he := carry_bounded p L ha.2.2.1 (L-4) (Nat.sub_le L 4)
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1 + carry p 1)%10 + (p 0 + carry p (L-1))%10 at he1
  rw [h1, hp0, hl1] at he1
  have hp1 := growing_fourteen_second
    (p 1) (carry p (L-1)) (carry p (L-2))
    (ha.2.2.1 1 (by omega)) hb hc
    (high_transition p L 1 ha (by omega)) he1.symm
  have hl2 : carry p 2 = carry p (L-1) := by
    have ht := (folded_carry_transition p L 1 (by omega) ha.2.2.2.1).1
    rw [hp1, hl1] at ht
    exact ht.trans (five_nine_low_carry (carry p (L-1)) 1 hb (by decide))
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 =
    (p 2 + carry p 2)%10 + (p 1 + carry p (L-2))%10 at he2
  rw [h2, hp1, hl2] at he2
  have hv1 : v = 1 := by
    by_cases hv0 : v = 0
    · have hout :
          (p 2 + carry p (L-1))%10 +
            (5+9*carry p (L-1)+carry p (L-2))%10 = 1 := by
        simpa only [hv0, Nat.mul_zero, Nat.add_zero] using he2.symm
      exact False.elim (small_growing_output_impossible
        (p 2) (carry p (L-1)) (carry p (L-2)) 1 hb hc (by decide) hout)
    · omega
  have he2ten :
      (p 2 + carry p (L-1))%10 +
        (5+9*carry p (L-1)+carry p (L-2))%10 = 10 := by
    simpa only [hv1, Nat.mul_one] using he2.symm
  have hp2 := growing_ten_third
    (p 2) (carry p (L-1)) (carry p (L-2)) (carry p (L-3))
    (ha.2.2.1 2 (by omega)) hb hc hd
    (high_transition p L 2 ha (by omega)) he2ten
  have hl3 : carry p 3 = carry p (L-2) := by
    have ht := (folded_carry_transition p L 2 (by omega) ha.2.2.2.1).1
    rw [hp2, hl2] at ht
    exact ht.trans (five_nine_low_carry (carry p (L-2)) (carry p (L-1)) hc hb)
  have he3 := growing_emission p L 3 ha (by decide) (by omega) hg
  change nextColumns p L 3 =
    (p 3 + carry p 3)%10 + (p 2 + carry p (L-3))%10 at he3
  rw [h3, hp2, hl3] at he3
  have hw1 : w = 1 := by
    by_cases hw0 : w = 0
    · have hout :
          (p 3 + carry p (L-2))%10 +
            (5+9*carry p (L-2)+carry p (L-3))%10 = 2 := by
        simpa only [hw0, Nat.mul_zero, Nat.add_zero] using he3.symm
      exact False.elim (small_growing_output_impossible
        (p 3) (carry p (L-2)) (carry p (L-3)) 2 hc hd (by decide) hout)
    · omega
  have he3eleven :
      (p 3 + carry p (L-2))%10 +
        (5+9*carry p (L-2)+carry p (L-3))%10 = 11 := by
    simpa only [hw1, Nat.mul_one] using he3.symm
  have hp3 := growing_eleven_fourth
    (p 3) (carry p (L-2)) (carry p (L-3)) (carry p (L-4))
    (ha.2.2.1 3 (by omega)) hc hd he
    (high_transition p L 3 ha (by omega)) he3eleven
  have hl4 : carry p 4 = carry p (L-3) := by
    have ht := (folded_carry_transition p L 3 (by omega) ha.2.2.2.1).1
    rw [hp3, hl3] at ht
    exact ht.trans (six_nine_low_carry (carry p (L-3)) (carry p (L-2)) hd hc)
  exact ⟨hv1, hw1,
    carry p (L-1), carry p (L-2), carry p (L-3), carry p (L-4),
    hb, hc, hd, he,
    by simp only [hp0, hp1, hp2, hp3],
    by simp only [hl0, hl1, hl2, hl3, hl4],
    by simp only [hg]⟩

/-- Exact one-edge incoming cover of the SAME returned [9,14,1+9*v,2+9*w] row. -/
theorem actual196_returned_nine_fourteen_incoming_profile
    (k W v w : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hc : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (hv : v ≤ 1) (hw : w ≤ 1)
    (h0 : columnSum d W 0 = 9) (h1 : columnSum d W 1 = 14)
    (h2 : columnSum d W 2 = 1+9*v) (h3 : columnSum d W 3 = 2+9*w) :
    ∃ a : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) a L ∧
      Admissible L (columnSum a L) ∧ 4 ≤ L ∧
      nextWidth (columnSum a L) L = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum a L) L i = columnSum d W i) ∧
      ((carry (columnSum a L) L = 0 ∧ L = W ∧
        [(columnSum a L) 0, (columnSum a L) 1, (columnSum a L) 2, (columnSum a L) 3] = [4, 17, 4*v, 1+10*v+4*w] ∧
        [carry (columnSum a L) 0, carry (columnSum a L) 1, carry (columnSum a L) 2, carry (columnSum a L) 3, carry (columnSum a L) 4] = [0, 0, 1, 0, v] ∧
        [carry (columnSum a L) L, carry (columnSum a L) (L-1), carry (columnSum a L) (L-2), carry (columnSum a L) (L-3), carry (columnSum a L) (L-4)] = [0, 1, 0, v, w]) ∨
       (carry (columnSum a L) L = 1 ∧ L+1 = W ∧ v = 1 ∧ w = 1 ∧
        ∃ b c e f : Nat, b ≤ 1 ∧ c ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1 ∧
          [(columnSum a L) 0, (columnSum a L) 1, (columnSum a L) 2, (columnSum a L) 3] = [18, 5+9*b, 5+9*c, 6+9*e] ∧
          [carry (columnSum a L) 0, carry (columnSum a L) 1, carry (columnSum a L) 2, carry (columnSum a L) 3, carry (columnSum a L) 4] = [0, 1, b, c, e] ∧
          [carry (columnSum a L) L, carry (columnSum a L) (L-1), carry (columnSum a L) (L-2), carry (columnSum a L) (L-3), carry (columnSum a L) (L-4)] = [1, b, c, e, f])) := by
  obtain ⟨a, L, hprev, ha, hL, hstep, he⟩ :=
    actual_predecessor k W d hk hc hW
  have ht0 : nextColumns (columnSum a L) L 0 = 9 :=
    (he 0 (by omega)).trans h0
  have ht1 : nextColumns (columnSum a L) L 1 = 14 :=
    (he 1 (by omega)).trans h1
  have ht2 : nextColumns (columnSum a L) L 2 = 1+9*v :=
    (he 2 (by omega)).trans h2
  have ht3 : nextColumns (columnSum a L) L 3 = 2+9*w :=
    (he 3 (by omega)).trans h3
  refine ⟨a, L, hprev, ha, hL, hstep, he, ?_⟩
  by_cases hng : carry (columnSum a L) L = 0
  · have hwidth : L = W := by
      simpa only [nextWidth, if_pos hng] using hstep
    exact Or.inl ⟨hng, hwidth,
      nongrowing_profile (columnSum a L) L v w ha hL hv hw hng ht0 ht1 ht2 ht3⟩
  · have hb := carry_bounded (columnSum a L) L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry (columnSum a L) L = 1 := by omega
    have hwidth : L+1 = W := by
      simpa only [nextWidth, if_neg hng] using hstep
    exact Or.inr ⟨hg, hwidth,
      growing_profile (columnSum a L) L v w ha hL hv hw hg ht0 ht1 ht2 ht3⟩

#print axioms P196.Actual196NongrowthAdjacency.ReturnedNineFourteenIncomingProfile.actual196_returned_nine_fourteen_incoming_profile

end P196.Actual196NongrowthAdjacency.ReturnedNineFourteenIncomingProfile
