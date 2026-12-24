import P196.Actual196NongrowthAdjacency.Profiles
import P196.Direct196Nongrowth.TripleProfiles
import P196.Direct196Nongrowth.TripleProductConstraints
import P196.Direct196Nongrowth.ActualFour

/-!
One complete physical profile and its literal first two nongrowth
successors realize the three-track product. Adjacent edges share all three
actual carry states. Both exterior states are zero; all widths are allowed.
The ordinary196 consumer uses the accepted public iff theorems directly.
-/
namespace Direct196Nongrowth.TripleProductProfiles

open Lychrel196 DecimalDigits FoldedDecimal
open P196.Agent9.InverseFibers
open P196.Actual196NongrowthAdjacency (carryState actual_column_local)
open Direct196Nongrowth.TripleProduct

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem next_bound (q : Nat → Nat) (L : Nat)
    (hc : carry q L = 0) : ∀ i, i < L → nextColumns q L i ≤ 18 := by
  intro i hi
  simp only [nextColumns, hc, if_true]
  exact columnSum_bounded (DecimalDigits.output q) L
    (fun j _ => output_bounded q j) i hi

private theorem next_sym (q : Nat → Nat) (L : Nat)
    (hc : carry q L = 0) :
    ∀ i, i < L → nextColumns q L i = nextColumns q L (L - 1 - i) := by
  intro i hi
  simp only [nextColumns, hc, if_true]
  exact columnSum_symmetric (DecimalDigits.output q) L i hi

/-- Three existing actual carry states at the same physical boundary. -/
def profileState3 (q : Nat → Nat) (L : Nat)
    (hq : ∀ j, j < L → q j ≤ 18)
    (hc0 : carry q L = 0)
    (hc1 : carry (nextColumns q L) L = 0)
    (i : Nat) (hi : i ≤ L) : ProductState :=
  pack3 (carryState q L hq i hi)
    (carryState (nextColumns q L) L (next_bound q L hc0) i hi)
    (carryState (nextColumns (nextColumns q L) L) L
      (next_bound (nextColumns q L) L hc1) i hi)

private theorem carryState_left (q : Nat → Nat) (L : Nat)
    (hq : ∀ j, j < L → q j ≤ 18) (hc : carry q L = 0) :
    carryState q L hq 0 (Nat.zero_le L) = (0 : State) := by
  apply Fin.ext
  change 2 * carry q 0 + carry q (L - 0) = 0
  simp only [Nat.sub_zero, hc, carry, Nat.mul_zero, Nat.zero_add]

private theorem carryState_right (q : Nat → Nat) (L : Nat)
    (hq : ∀ j, j < L → q j ≤ 18) (hc : carry q L = 0) :
    carryState q L hq L (Nat.le_refl L) = (0 : State) := by
  apply Fin.ext
  change 2 * carry q L + carry q (L - L) = 0
  simp only [Nat.sub_self, hc, carry, Nat.mul_zero, Nat.zero_add]

/-- Each true terminal zero joins its initial zero at the left exterior. -/
theorem profileState3_left (q : Nat → Nat) (L : Nat)
    (hq : ∀ j, j < L → q j ≤ 18)
    (hc0 : carry q L = 0)
    (hc1 : carry (nextColumns q L) L = 0)
    (hc2 : carry (nextColumns (nextColumns q L) L) L = 0) :
    profileState3 q L hq hc0 hc1 0 (Nat.zero_le L) = 0 := by
  unfold profileState3
  rw [carryState_left q L hq hc0,
    carryState_left (nextColumns q L) L (next_bound q L hc0) hc1,
    carryState_left (nextColumns (nextColumns q L) L) L
      (next_bound (nextColumns q L) L hc1) hc2]
  rfl

/-- The same three complete scans end at zero at the right exterior. -/
theorem profileState3_right (q : Nat → Nat) (L : Nat)
    (hq : ∀ j, j < L → q j ≤ 18)
    (hc0 : carry q L = 0)
    (hc1 : carry (nextColumns q L) L = 0)
    (hc2 : carry (nextColumns (nextColumns q L) L) L = 0) :
    profileState3 q L hq hc0 hc1 L (Nat.le_refl L) = 0 := by
  unfold profileState3
  rw [carryState_right q L hq hc0,
    carryState_right (nextColumns q L) L (next_bound q L hc0) hc1,
    carryState_right (nextColumns (nextColumns q L) L) L
      (next_bound (nextColumns q L) L hc1) hc2]
  rfl

/-- One full-word position supplies the three SAME accepted Local rows.
The original Local theorem is reused for each temporal layer. -/
theorem profile_edgeB (q : Nat → Nat) (L : Nat)
    (hq : ∀ j, j < L → q j ≤ 18)
    (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc0 : carry q L = 0)
    (hc1 : carry (nextColumns q L) L = 0)
    (hc2 : carry (nextColumns (nextColumns q L) L) L = 0)
    (i : Nat) (hi : i < L)
    (hsmall : nextColumns (nextColumns (nextColumns q L) L) L i ≤ 9) :
    edgeB ⟨q i, by have h := hq i hi; omega⟩
      (profileState3 q L hq hc0 hc1 i (by omega))
      (profileState3 q L hq hc0 hc1 (i + 1) (by omega)) = true := by
  exact edgeB_of_local _ _ _ _ _ _ _ _ _ _
    (actual_column_local q L hq hs hc0 i hi)
    (actual_column_local (nextColumns q L) L (next_bound q L hc0)
      (next_sym q L hc0) hc1 i hi)
    (actual_column_local (nextColumns (nextColumns q L) L) L
      (next_bound (nextColumns q L) L hc1)
      (next_sym (nextColumns q L) L hc1) hc2 i hi) hsmall

/-- One boundary-state function realizes the entire complete word. -/
theorem three_nongrowth_product_path (q : Nat → Nat) (L : Nat)
    (hq : ∀ j, j < L → q j ≤ 18)
    (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc0 : carry q L = 0)
    (hc1 : carry (nextColumns q L) L = 0)
    (hc2 : carry (nextColumns (nextColumns q L) L) L = 0)
    (hsmall : ∀ i, i < L →
      nextColumns (nextColumns (nextColumns q L) L) L i ≤ 9) :
    ∃ s : Nat → ProductState, s 0 = 0 ∧ s L = 0 ∧
      ∀ (i : Nat) (hi : i < L),
        edgeB ⟨q i, by have h := hq i hi; omega⟩ (s i) (s (i + 1)) = true := by
  let s : Nat → ProductState := fun i =>
    if hi : i ≤ L then profileState3 q L hq hc0 hc1 i hi else 0
  refine ⟨s, ?_, ?_, ?_⟩
  · simpa only [s, dif_pos (Nat.zero_le L)] using
      profileState3_left q L hq hc0 hc1 hc2
  · simpa only [s, dif_pos (Nat.le_refl L)] using
      profileState3_right q L hq hc0 hc1 hc2
  · intro i hi
    simpa only [s, dif_pos (show i ≤ L by omega),
      dif_pos (show i + 1 ≤ L by omega)] using
      profile_edgeB q L hq hs hc0 hc1 hc2 i hi (hsmall i hi)

/-- Root label one forces the second source coefficient to be at most
three. The two edge restrictions consume the SAME state at boundary one. -/
theorem three_nongrowth_second_small (q : Nat → Nat) (L : Nat)
    (hq : ∀ j, j < L → q j ≤ 18)
    (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc0 : carry q L = 0)
    (hc1 : carry (nextColumns q L) L = 0)
    (hc2 : carry (nextColumns (nextColumns q L) L) L = 0)
    (hsmall : ∀ i, i < L →
      nextColumns (nextColumns (nextColumns q L) L) L i ≤ 9)
    (hL : 1 < L) (houter : q 0 = 1) : q 1 ≤ 3 := by
  obtain ⟨s, hleft, _, hedge⟩ :=
    three_nongrowth_product_path q L hq hs hc0 hc1 hc2 hsmall
  have hroot : edgeB (1 : Symbol) (0 : ProductState) (s 1) = true := by
    simpa only [houter, hleft] using hedge 0 (by omega)
  have hstate : s 1 = 0 ∨ s 1 = 16 := one_target (s 1) hroot
  exact zero_or_sixteen_label_small (s 1) (s (1 + 1))
    ⟨q 1, by have h := hq 1 hL; omega⟩ hstate (hedge 1 hL)

/-- Both repeated-label obstructions hold at every pair of adjacent
physical columns, including a central pair. -/
theorem three_nongrowth_adjacent_exclusions (q : Nat → Nat) (L : Nat)
    (hq : ∀ j, j < L → q j ≤ 18)
    (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc0 : carry q L = 0)
    (hc1 : carry (nextColumns q L) L = 0)
    (hc2 : carry (nextColumns (nextColumns q L) L) L = 0)
    (hsmall : ∀ j, j < L →
      nextColumns (nextColumns (nextColumns q L) L) L j ≤ 9)
    (i : Nat) (hi : i + 1 < L) :
    ¬ (q i = 6 ∧ q (i + 1) = 6) ∧
      ¬ (q i = 18 ∧ q (i + 1) = 18) := by
  obtain ⟨s, _, _, hedge⟩ :=
    three_nongrowth_product_path q L hq hs hc0 hc1 hc2 hsmall
  have h0 := hedge i (by omega)
  have h1 := hedge (i + 1) hi
  constructor
  · rintro ⟨ha, hb⟩
    have he0 : edgeB (6 : Symbol) (s i) (s (i + 1)) = true := by
      simpa only [ha] using h0
    have he1 : edgeB (6 : Symbol) (s (i + 1)) (s (i + 1 + 1)) = true := by
      simpa only [hb] using h1
    exact TripleProductConstraints.no_six_six (s i) (s (i + 1))
      (s (i + 1 + 1)) he0 he1
  · rintro ⟨ha, hb⟩
    have he0 : edgeB (18 : Symbol) (s i) (s (i + 1)) = true := by
      simpa only [ha] using h0
    have he1 : edgeB (18 : Symbol) (s (i + 1)) (s (i + 1 + 1)) = true := by
      simpa only [hb] using h1
    exact TripleProductConstraints.no_eighteen_eighteen (s i) (s (i + 1))
      (s (i + 1 + 1)) he0 he1

private theorem actual196_four_small (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hc3 : carry
      (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L = 0)
    (hpal : Palindrome (orbit 196 (t + 4))) :
    ∀ i, i < L →
      nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L i ≤ 9 := by
  exact (three_nongrowth_small_iff (columnSum d L) L
    (columnSum_bounded d L hcan.2.1) (columnSum_symmetric d L)
    hc0 hc1 hc2).mpr
    ((ActualFour.four_nongrowth_palindrome_iff t L d hcan
      hc0 hc1 hc2 hc3).mp hpal)

/-- A closed product path on the actual canonical196 source whose fourth
ordinary successor is the supplied palindrome. -/
theorem actual196_four_nongrowth_product_path (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hc3 : carry
      (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L = 0)
    (hpal : Palindrome (orbit 196 (t + 4))) :
    ∃ s : Nat → ProductState, s 0 = 0 ∧ s L = 0 ∧
      ∀ (i : Nat) (hi : i < L),
        edgeB ⟨columnSum d L i,
          by have h := columnSum_bounded d L hcan.2.1 i hi; omega⟩
          (s i) (s (i + 1)) = true := by
  exact three_nongrowth_product_path (columnSum d L) L
    (columnSum_bounded d L hcan.2.1) (columnSum_symmetric d L) hc0 hc1 hc2
    (actual196_four_small t L d hcan hc0 hc1 hc2 hc3 hpal)

/-- Conditional outer-one consumer. The separate FourEntry theorem may
supply the outer coefficient for an actual four-addition last block. -/
theorem actual196_four_nongrowth_second_small (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hc3 : carry
      (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L = 0)
    (hpal : Palindrome (orbit 196 (t + 4)))
    (hL : 1 < L) (houter : columnSum d L 0 = 1) : columnSum d L 1 ≤ 3 := by
  exact three_nongrowth_second_small (columnSum d L) L
    (columnSum_bounded d L hcan.2.1) (columnSum_symmetric d L) hc0 hc1 hc2
    (actual196_four_small t L d hcan hc0 hc1 hc2 hc3 hpal) hL houter

/-- Both adjacent exclusions retain one ordinary196 history and the same
intermediate state at each shared physical boundary. -/
theorem actual196_four_nongrowth_adjacent_exclusions
    (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hc3 : carry
      (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L = 0)
    (hpal : Palindrome (orbit 196 (t + 4)))
    (i : Nat) (hi : i + 1 < L) :
    ¬ (columnSum d L i = 6 ∧ columnSum d L (i + 1) = 6) ∧
      ¬ (columnSum d L i = 18 ∧ columnSum d L (i + 1) = 18) := by
  exact three_nongrowth_adjacent_exclusions (columnSum d L) L
    (columnSum_bounded d L hcan.2.1) (columnSum_symmetric d L) hc0 hc1 hc2
    (actual196_four_small t L d hcan hc0 hc1 hc2 hc3 hpal) i hi

#print axioms profileState3_left
#print axioms profileState3_right
#print axioms profile_edgeB
#print axioms three_nongrowth_product_path
#print axioms three_nongrowth_second_small
#print axioms three_nongrowth_adjacent_exclusions
#print axioms actual196_four_nongrowth_product_path
#print axioms actual196_four_nongrowth_second_small
#print axioms actual196_four_nongrowth_adjacent_exclusions

end Direct196Nongrowth.TripleProductProfiles
