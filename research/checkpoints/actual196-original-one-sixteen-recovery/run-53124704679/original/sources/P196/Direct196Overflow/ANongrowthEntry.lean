import P196.Direct196Overflow.ZeroGapBSecondActual
import P196.Direct196Overflow.ZeroGapASecondActual

/-! A complete actual history cannot enter paired prefix [7,7] without
overflow once the incoming source has two earlier ordinary images.
This is an entrance restriction, not the final-palindrome nongrowth branch.
All carry ports below belong to the same actual paired row. -/
namespace Direct196Overflow.ANongrowthEntry
open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge CarryHistory
set_option Elab.async false

private theorem nongrowth_front_equations (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 2 ≤ L)
    (hg : DecimalDigits.carry q L = 0) :
    nextColumns q L 0 = 2 * q 0 + DecimalDigits.carry q (L - 1) ∧
      nextColumns q L 1 +
          10 * (q 1 / 10 + DecimalDigits.carry q (L - 1)) =
        2 * q 1 + DecimalDigits.carry q (L - 2) ∧
      DecimalDigits.carry q (L - 1) =
        (q 1 + DecimalDigits.carry q (L - 2)) / 10 := by
  have hc0 : DecimalDigits.carry q 0 = 0 := rfl
  have htop := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero, hg] at htop
  have hc1 : DecimalDigits.carry q 1 = 0 := by
    change (q 0 + 0) / 10 = 0
    omega
  have hc2 : DecimalDigits.carry q 2 = q 1 / 10 := by
    change (q 1 + DecimalDigits.carry q 1) / 10 = q 1 / 10
    rw [hc1, Nat.add_zero]
  have he0 := next_column_no_overflow q L 0 ha.1 ha.2.2.2.1 hg
  simp only [Nat.zero_add, Nat.sub_zero, hc0, hc1, hg,
    Nat.add_zero, Nat.mul_zero] at he0
  have he1 := next_column_no_overflow q L 1 (by omega) ha.2.2.2.1 hg
  have hp1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  have hind : L - 1 - 1 = L - 2 := by omega
  simp only [Nat.reduceAdd, hc1, hc2, hind, Nat.add_zero] at he1 hp1
  exact ⟨he0, he1, hp1⟩

private theorem nongrowth_head_lower (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 2 ≤ L)
    (hg : DecimalDigits.carry q L = 0) :
    2 ≤ nextColumns q L 0 := by
  have h := (nongrowth_front_equations q L ha hL hg).1
  have hpositive := ha.2.1
  omega

/-- The zero-carry inverse of the two emitted sevens has forced prefix
[3,13], with the actual backward port retained by the scalar equations. -/
theorem nongrowth_sevens_source (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 2 ≤ L)
    (hg : DecimalDigits.carry q L = 0)
    (hzero : nextColumns q L 0 = 7)
    (hone : nextColumns q L 1 = 7) :
    q 0 = 3 ∧ q 1 = 13 := by
  obtain ⟨he0, he1, hp1⟩ := nongrowth_front_equations q L ha hL hg
  have hb0 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have hb1 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  have hq1 := ha.2.2.1 1 (by omega)
  omega

/-- The zero-carry inverse of prefix [3,13] has forced prefix [1,16]. -/
theorem nongrowth_three_thirteen_source (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 2 ≤ L)
    (hg : DecimalDigits.carry q L = 0)
    (hzero : nextColumns q L 0 = 3)
    (hone : nextColumns q L 1 = 13) :
    q 0 = 1 ∧ q 1 = 16 := by
  obtain ⟨he0, he1, hp1⟩ := nongrowth_front_equations q L ha hL hg
  have hb0 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have hb1 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  have hq1 := ha.2.2.1 1 (by omega)
  omega

/-- After one actual ordinary image, prefix [1,16] is impossible.
The width guard ensures both predecessor columns are inside its word. -/
theorem actual_one_sixteen_impossible (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 3 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hzero : columnSum d L 0 = 1)
    (hone : columnSum d L 1 = 16) : False := by
  obtain ⟨e, K, he, hW, hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hcan
  let q := columnSum e K
  change nextWidth q K = L at hW
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax := Agent124.PrefixK.nextWidth_le_succ q K
  have hK : 2 ≤ K := by omega
  have he0 : nextColumns q K 0 = 1 := (hcols 0 (by omega)).trans hzero
  have he1 : nextColumns q K 1 = 16 := (hcols 1 (by omega)).trans hone
  have hg := ZeroGapBSecondActual.front_jump_no_overflow q K ha hK (by omega)
  have hlower := nongrowth_head_lower q K ha hK hg
  omega

/-- After two actual ordinary images, prefix [3,13] is impossible. -/
theorem actual_three_thirteen_impossible (t L : Nat) (d : Nat → Nat)
    (ht : 1 < t) (hL : 3 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hzero : columnSum d L 0 = 3)
    (hone : columnSum d L 1 = 13) : False := by
  obtain ⟨e, K, he, hW, hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hcan
  let q := columnSum e K
  change nextWidth q K = L at hW
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax := Agent124.PrefixK.nextWidth_le_succ q K
  have hK : 2 ≤ K := by omega
  have he0 : nextColumns q K 0 = 3 := (hcols 0 (by omega)).trans hzero
  have he1 : nextColumns q K 1 = 13 := (hcols 1 (by omega)).trans hone
  have hg := ZeroGapBSecondActual.front_jump_no_overflow q K ha hK (by omega)
  have hKL : K = L := by simpa [nextWidth, hg] using hW
  obtain ⟨hs0, hs1⟩ := nongrowth_three_thirteen_source q K ha hK hg he0 he1
  exact actual_one_sixteen_impossible (t - 1) K e (by omega)
    (by omega) he hs0 hs1

/-- On the same actual source row at time t>1, a successor beginning
[7,7] has actual final carry one. -/
theorem actual_sevens_successor_overflow (t L : Nat) (d : Nat → Nat)
    (ht : 1 < t) (hL : 3 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hzero : nextColumns (columnSum d L) L 0 = 7)
    (hone : nextColumns (columnSum d L) L 1 = 7) :
    DecimalDigits.carry (columnSum d L) L = 1 := by
  have ha := canonical_admissible _ _ _ hcan
  by_cases hg : DecimalDigits.carry (columnSum d L) L = 0
  · obtain ⟨hs0, hs1⟩ :=
      nongrowth_sevens_source (columnSum d L) L ha (by omega) hg hzero hone
    exact False.elim (actual_three_thirteen_impossible t L d ht hL hcan hs0 hs1)
  · have hb := DecimalDigits.carry_bounded (columnSum d L) L ha.2.2.1 L
      (Nat.le_refl L)
    omega

/-- A canonical target [7,7] at time t+1 forces overflow in its SAME
canonical ordinary source at time t. No independent column ports or
predecessor occurrence assumptions are introduced. -/
theorem canonical_sevens_incoming_overflow (t K L : Nat)
    (f d : Nat → Nat) (ht : 1 < t) (hL : 3 ≤ L)
    (hsource : Canonical (orbit 196 t) f K)
    (htarget : Canonical (orbit 196 (t + 1)) d L)
    (hzero : columnSum d L 0 = 7)
    (hone : columnSum d L 1 = 7) :
    DecimalDigits.carry (columnSum f K) K = 1 := by
  let q := columnSum f K
  have ha : Admissible K q := canonical_admissible _ _ _ hsource
  by_cases hg : DecimalDigits.carry q K = 0
  · obtain ⟨e, hnext, hrep⟩ :=
      representation_next (orbit 196 t) f q K hsource (fun _ _ => rfl)
    change Canonical (orbit 196 (t + 1)) e (nextWidth q K) at hnext
    obtain ⟨hW, hdigits⟩ :=
      SevenColumnKernel.PalindromeBridge.canonical_unique hnext htarget
    have hKL : K = L := by simpa [nextWidth, hg] using hW
    rw [hW] at hrep hdigits
    have hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i := by
      intro i hi
      rw [← hrep i hi]
      simp only [columnSum, reflected]
      rw [hdigits i hi, hdigits (L - 1 - i) (by omega)]
    have he0 : nextColumns q K 0 = 7 := (hcols 0 (by omega)).trans hzero
    have he1 : nextColumns q K 1 = 7 := (hcols 1 (by omega)).trans hone
    have honecarry := actual_sevens_successor_overflow t K f ht (by omega)
      hsource he0 he1
    exact honecarry
  · change DecimalDigits.carry q K = 1
    have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    omega

#print axioms nongrowth_sevens_source
#print axioms nongrowth_three_thirteen_source
#print axioms actual_one_sixteen_impossible
#print axioms actual_three_thirteen_impossible
#print axioms actual_sevens_successor_overflow
#print axioms canonical_sevens_incoming_overflow

end Direct196Overflow.ANongrowthEntry
