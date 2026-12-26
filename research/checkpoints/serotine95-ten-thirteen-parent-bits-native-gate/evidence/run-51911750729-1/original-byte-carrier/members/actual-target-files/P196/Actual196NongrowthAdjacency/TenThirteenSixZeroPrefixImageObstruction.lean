import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.TenThirteenSixZeroPrefixImageObstruction

open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! The exact folded prefix [10, 13, 6, 0] cannot be an admissible
one-step image. The public results retain one supplied canonical
original196 row. The affine-bit consumer excludes only u = 1, v = 0;
no first-hit selector or other branch is assumed. -/

private theorem nongrowing_outer_scalar
    (x b : Nat) (_hb : b ≤ 1)
    (_hback : (x + b) / 10 = 0)
    (_hout : x % 10 + (x + b) % 10 = 10) :
    x = 5 ∧ b = 0 := by
  omega

private theorem nongrowing_second_scalar
    (x b : Nat) (_hb : b ≤ 1)
    (_hback : (x + b) / 10 = 0)
    (_hout : x % 10 + (x + b) % 10 = 13) :
    x = 6 ∧ b = 1 := by
  omega

private theorem nongrowing_third_scalar
    (x b : Nat) (_hb : b ≤ 1)
    (_hback : (x + b) / 10 = 1)
    (_hout : x % 10 + (x + b) % 10 = 6) :
    x = 13 ∧ b = 0 := by
  omega

private theorem growing_outer_scalar
    (x a b : Nat) (_hx : x ≤ 18) (_ha : a ≤ 1) (_hb : b ≤ 1)
    (_hout : 10 + 10 * a = x + 1)
    (_hback : (x + b) / 10 = 1) :
    x = 9 ∧ a = 0 ∧ b = 1 := by
  omega

private theorem nongrowing_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p)
    (hL : 4 ≤ L) (hng : carry p L = 0)
    (h0 : nextColumns p L 0 = 10)
    (h1 : nextColumns p L 1 = 13)
    (h2 : nextColumns p L 2 = 6)
    (h3 : nextColumns p L 3 = 0) : False := by
  have hc0 : carry p 0 = 0 := rfl
  have hb1 := carry_bounded p L ha.2.2.1 (L - 1) (Nat.sub_le L 1)
  have ht0 := folded_carry_transition p L 0 ha.1 ha.2.2.2.1
  have he0 := folded_emission_no_overflow p L 0 ha.1 ha.2.2.2.1 hng
  have hback0 : (p 0 + carry p (L - 1)) / 10 = 0 := by
    simpa only [Nat.sub_zero, hng] using ht0.2.symm
  have hout0 : p 0 % 10 + (p 0 + carry p (L - 1)) % 10 = 10 := by
    simpa only [Nat.sub_zero, hc0, Nat.add_zero] using he0.symm.trans h0
  obtain ⟨hp0, hhigh1⟩ :=
    nongrowing_outer_scalar (p 0) (carry p (L - 1)) hb1 hback0 hout0
  have hlow1 : carry p 1 = 0 := by
    have h := ht0.1
    rw [hp0, hc0] at h
    exact h

  have hb2 := carry_bounded p L ha.2.2.1 (L - 2) (Nat.sub_le L 2)
  have hi1 : L - 1 - 1 = L - 2 := by omega
  have ht1 := folded_carry_transition p L 1 (by omega) ha.2.2.2.1
  have he1 := folded_emission_no_overflow p L 1 (by omega) ha.2.2.2.1 hng
  have hback1 : (p 1 + carry p (L - 2)) / 10 = 0 := by
    simpa only [hi1, hhigh1] using ht1.2.symm
  have hout1 : p 1 % 10 + (p 1 + carry p (L - 2)) % 10 = 13 := by
    simpa only [hi1, hlow1, Nat.add_zero] using he1.symm.trans h1
  obtain ⟨hp1, hhigh2⟩ :=
    nongrowing_second_scalar (p 1) (carry p (L - 2)) hb2 hback1 hout1
  have hlow2 : carry p 2 = 0 := by
    have h := ht1.1
    rw [hp1, hlow1] at h
    exact h

  have hb3 := carry_bounded p L ha.2.2.1 (L - 3) (Nat.sub_le L 3)
  have hi2 : L - 1 - 2 = L - 3 := by omega
  have ht2 := folded_carry_transition p L 2 (by omega) ha.2.2.2.1
  have he2 := folded_emission_no_overflow p L 2 (by omega) ha.2.2.2.1 hng
  have hback2 : (p 2 + carry p (L - 3)) / 10 = 1 := by
    simpa only [hi2, hhigh2] using ht2.2.symm
  have hout2 : p 2 % 10 + (p 2 + carry p (L - 3)) % 10 = 6 := by
    simpa only [hi2, hlow2, Nat.add_zero] using he2.symm.trans h2
  obtain ⟨hp2, hhigh3⟩ :=
    nongrowing_third_scalar (p 2) (carry p (L - 3)) hb3 hback2 hout2
  have hlow3 : carry p 3 = 1 := by
    have h := ht2.1
    rw [hp2, hlow2] at h
    exact h

  obtain ⟨hzlow, hzback⟩ :=
    DecimalZeroGap.next_zero_no_overflow p L 3 hng h3
  have hswap := DecimalZeroGap.simultaneous_zero_carries
    p L 3 ha (by omega) hzlow hzback
  have hlow4 : carry p 4 = 0 := by
    simpa only [DecimalZeroGap.backCarry, hhigh3] using hswap.1
  have hcolumn := column_equation p 3
  rw [hzlow, hlow4, hlow3] at hcolumn
  omega

private theorem growing_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p)
    (hL : 4 ≤ L) (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 10)
    (h1 : nextColumns p L 1 = 13) : False := by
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

private theorem forbidden_next_prefix
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p)
    (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 10)
    (h1 : nextColumns p L 1 = 13)
    (h2 : nextColumns p L 2 = 6)
    (h3 : nextColumns p L 3 = 0) : False := by
  have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
  by_cases hng : carry p L = 0
  · exact nongrowing_impossible p L ha hL hng h0 h1 h2 h3
  · have hg : carry p L = 1 := by omega
    exact growing_impossible p L ha hL hg h0 h1

private theorem same_canonical_columns
    (n : Nat) (d e : Nat → Nat) (L : Nat)
    (hd : Canonical n d L) (he : Canonical n e L) :
    ∀ i : Nat, i < L → columnSum d L i = columnSum e L i := by
  have heq := value_injective d e L hd.2.1 he.2.1
    (hd.2.2.2.trans he.2.2.2.symm)
  intro i hi
  have hm : L - 1 - i < L := by omega
  simp only [columnSum, reflected, heq i hi, heq (L - 1 - i) hm]

/-- A positive-time original196 canonical row of width at least five
cannot have the four folded coefficients [10, 13, 6, 0]. -/
theorem actual196_row_cannot_have_ten_thirteen_six_zero_prefix
    (k W : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hc : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 13)
    (h2 : columnSum d W 2 = 6) (h3 : columnSum d W 3 = 0) : False := by
  cases k with
  | zero => omega
  | succ k =>
    have hpos := DecimalDigits.orbit_positive 196 (by decide) k
    obtain ⟨e, L, hprev⟩ := canonical_exists (orbit 196 k) hpos
    let p : Nat → Nat := columnSum e L
    have ha : Admissible L p :=
      NormalizationBridge.canonical_admissible (orbit 196 k) e L hprev
    obtain ⟨f, hf, hcols⟩ :=
      representation_next (orbit 196 k) e p L hprev (fun _ _ => rfl)
    have hcur : Canonical (step (orbit 196 k)) d W := hc
    have hwidth : W = nextWidth p L :=
      (DecimalQuantitativeMass.decimalLength_of_canonical
        (step (orbit 196 k)) d W hcur).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical
        (step (orbit 196 k)) f (nextWidth p L) hf)
    subst W
    have hmax : nextWidth p L ≤ L + 1 := by
      unfold nextWidth
      split <;> omega
    have hL : 4 ≤ L := by omega
    have hstep : ∀ i : Nat, i < 4 →
        nextColumns p L i = columnSum d (nextWidth p L) i := by
      intro i hi
      have hfit : i < nextWidth p L := by omega
      have heq := same_canonical_columns (step (orbit 196 k)) d f
        (nextWidth p L) hcur hf i hfit
      exact (hcols i hfit).symm.trans heq.symm
    exact forbidden_next_prefix p L ha hL
      ((hstep 0 (by decide)).trans h0) ((hstep 1 (by decide)).trans h1)
      ((hstep 2 (by decide)).trans h2) ((hstep 3 (by decide)).trans h3)

/-- The SAME actual canonical parent with affine first four coefficients
and the retained bit constraints must satisfy u ≤ v. -/
theorem actual196_affine_parent_bits_order
    (k W u v w : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hc : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (hu : u ≤ 1) (_hv : v ≤ 1) (_hw : w ≤ 1) (hwv : w ≤ v)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 4 + 9 * u)
    (h2 : columnSum d W 2 = 6 + 9 * v)
    (h3 : columnSum d W 3 = 9 * w) : u ≤ v := by
  by_cases horder : u ≤ v
  · exact horder
  · have hu1 : u = 1 := by omega
    have hv0 : v = 0 := by omega
    have hw0 : w = 0 := by omega
    have h13 : columnSum d W 1 = 13 := by simpa only [hu1] using h1
    have h6 : columnSum d W 2 = 6 := by simpa only [hv0] using h2
    have hzero : columnSum d W 3 = 0 := by simpa only [hw0] using h3
    exact False.elim
      (actual196_row_cannot_have_ten_thirteen_six_zero_prefix
        k W d hk hc hW h0 h13 h6 hzero)

#print axioms P196.Actual196NongrowthAdjacency.TenThirteenSixZeroPrefixImageObstruction.actual196_row_cannot_have_ten_thirteen_six_zero_prefix
#print axioms P196.Actual196NongrowthAdjacency.TenThirteenSixZeroPrefixImageObstruction.actual196_affine_parent_bits_order

end P196.Actual196NongrowthAdjacency.TenThirteenSixZeroPrefixImageObstruction
