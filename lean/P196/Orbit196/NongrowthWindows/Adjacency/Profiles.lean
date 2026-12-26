import P196.Dynamics.Predecessors.ProtectedOverflow.TwoHistories.WordBridge
import P196.Foundations.LychrelDigitSums
import P196.Orbit196.NongrowthWindows.Adjacency.Basic

namespace P196.Actual196NongrowthAdjacency

open DecimalDigits FoldedDecimal Lychrel196
open P196.Agent9.InverseFibers

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem next_bounded (q : Nat → Nat) (L : Nat)
    (hc : carry q L = 0) : ∀ i, i < L → nextColumns q L i ≤ 18 := by
  intro i hi
  simp only [nextColumns, hc, if_true]
  exact columnSum_bounded (DecimalDigits.output q) L (fun j _ => output_bounded q j) i hi

private theorem next_symmetric (q : Nat → Nat) (L : Nat)
    (hc : carry q L = 0) :
    ∀ i, i < L → nextColumns q L i = nextColumns q L (L - 1 - i) := by
  intro i hi
  simp only [nextColumns, hc, if_true]
  exact columnSum_symmetric (DecimalDigits.output q) L i hi

/-- The two actual carries bounding the same mirrored column position. -/
def carryState (q : Nat → Nat) (L : Nat)
    (hq : ∀ j, j < L → q j ≤ 18) (i : Nat) (hi : i ≤ L) : State :=
  mkState (carry q i) (carry q (L - i))
    (by have h := carry_bounded q L hq i hi; omega)
    (by have h := carry_bounded q L hq (L - i) (by omega); omega)

private theorem carryState_low (q : Nat → Nat) (L : Nat)
    (hq : ∀ j, j < L → q j ≤ 18) (i : Nat) (hi : i ≤ L) :
    low (carryState q L hq i hi) = carry q i := by
  unfold carryState
  exact low_mkState _ _ _ _

private theorem carryState_high (q : Nat → Nat) (L : Nat)
    (hq : ∀ j, j < L → q j ≤ 18) (i : Nat) (hi : i ≤ L) :
    high (carryState q L hq i hi) = carry q (L - i) := by
  unfold carryState
  exact high_mkState _ _ _ _

/-- Every genuine nongrowth column supplies the original Local relation.
No parity assumption is imposed on the complete width. -/
theorem actual_column_local (q : Nat → Nat) (L : Nat)
    (hq : ∀ j, j < L → q j ≤ 18)
    (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 0) (i : Nat) (hi : i < L) :
    Local ⟨nextColumns q L i, by have h := next_bounded q L hc i hi; omega⟩
      (carryState q L hq i (by omega))
      (carryState q L hq (i + 1) (by omega)) (q i) := by
  refine ⟨by have h := hq i hi; omega, ?_, ?_, ?_⟩
  · rw [carryState_low, carryState_low]
    rfl
  · rw [carryState_high, carryState_high]
    have hindex : L - (i + 1) = L - 1 - i := by omega
    have hsuccessor : L - i = (L - 1 - i) + 1 := by omega
    rw [hindex, hsuccessor, carry, ← hs i hi]
  · rw [carryState_low, carryState_high]
    have hindex : L - (i + 1) = L - 1 - i := by omega
    change (q i + carry q i) % 10 + (q i + carry q (L - (i + 1))) % 10 =
      nextColumns q L i
    simp only [nextColumns, hc, if_true, columnSum, reflected, DecimalDigits.output]
    rw [hindex, ← hs i hi]

/-- Product states use both actual scans of the same two successive rows. -/
def profileState (q : Nat → Nat) (L : Nat)
    (hq : ∀ j, j < L → q j ≤ 18) (hc : carry q L = 0)
    (i : Nat) (hi : i ≤ L) : ProductState :=
  pack (carryState q L hq i hi)
    (carryState (nextColumns q L) L (next_bounded q L hc) i hi)

/-- One actual full-word position supplies the checked two-track edge.
The states at neighboring positions are shared in both temporal layers. -/
theorem profile_edgeB (q : Nat → Nat) (L : Nat)
    (hq : ∀ j, j < L → q j ≤ 18)
    (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc0 : carry q L = 0) (hc1 : carry (nextColumns q L) L = 0)
    (i : Nat) (hi : i < L)
    (hsmall : nextColumns (nextColumns q L) L i ≤ 9) :
    edgeB ⟨q i, by have h := hq i hi; omega⟩
      (profileState q L hq hc0 i (by omega))
      (profileState q L hq hc0 (i + 1) (by omega)) = true := by
  exact edgeB_of_local _ _ _ _ _ _ _
    (actual_column_local q L hq hs hc0 i hi)
    (actual_column_local (nextColumns q L) L (next_bounded q L hc0)
      (next_symmetric q L hc0) hc1 i hi) hsmall

/-- Necessary adjacent-pair restriction on every full physical column.
The width may be even or odd, and the final row is the actual second update. -/
theorem two_nongrowth_profile_adjacent (q : Nat → Nat) (L : Nat)
    (hq : ∀ j, j < L → q j ≤ 18)
    (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc0 : carry q L = 0) (hc1 : carry (nextColumns q L) L = 0)
    (hsmall : ∀ j, j < L → nextColumns (nextColumns q L) L j ≤ 9)
    (i : Nat) (hi : i + 1 < L) : Compatible (q i) (q (i + 1)) := by
  exact adjacent_local_compatible
    (actual_column_local q L hq hs hc0 i (by omega))
    (actual_column_local (nextColumns q L) L (next_bounded q L hc0)
      (next_symmetric q L hc0) hc1 i (by omega))
    (hsmall i (by omega))
    (actual_column_local q L hq hs hc0 (i + 1) hi)
    (actual_column_local (nextColumns q L) L (next_bounded q L hc0)
      (next_symmetric q L hc0) hc1 (i + 1) hi)
    (hsmall (i + 1) hi)

/-- Canonical ordinary arithmetic supplies the small final coefficient row.
All three terminal carries belong to the same successive decimal words. -/
theorem canonical_three_nongrowth_small (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hpal : Palindrome (step (step (step n)))) :
    ∀ j, j < L → nextColumns (nextColumns (columnSum d L) L) L j ≤ 9 := by
  let d1 := DecimalDigits.output (columnSum d L)
  have hcan1 : Canonical (step n) d1 L :=
    canonical_next_no_overflow n d L hcan hc0
  have hq1 : nextColumns (columnSum d L) L = columnSum d1 L := by
    funext j
    simp only [nextColumns, hc0, if_true, d1]
  have hc1' : carry (columnSum d1 L) L = 0 := by
    rw [← hq1]
    exact hc1
  let d2 := DecimalDigits.output (columnSum d1 L)
  have hcan2 : Canonical (step (step n)) d2 L :=
    canonical_next_no_overflow (step n) d1 L hcan1 hc1'
  have hq2 : nextColumns (nextColumns (columnSum d L) L) L = columnSum d2 L := by
    rw [hq1]
    funext j
    simp only [nextColumns, hc1', if_true, d2]
  have hc2' : carry (columnSum d2 L) L = 0 := by
    rw [← hq2]
    exact hc2
  have hpal' : Palindrome (step (value d2 L)) := by
    rw [hcan2.2.2.2]
    exact hpal
  have hsmall' := (step_palindrome_iff_no_overflow d2 L hcan2.1
    hcan2.2.1 hcan2.2.2.1 hc2').mp hpal'
  rw [hq2]
  exact hsmall'

/-- The adjacent consequence reuses the canonical small-row bridge. -/
theorem canonical_three_nongrowth_adjacent (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hpal : Palindrome (step (step (step n))))
    (i : Nat) (hi : i + 1 < L) :
    Compatible (columnSum d L i) (columnSum d L (i + 1)) := by
  exact two_nongrowth_profile_adjacent (columnSum d L) L
    (columnSum_bounded d L hcan.2.1) (columnSum_symmetric d L)
    hc0 hc1 (canonical_three_nongrowth_small n d L hcan hc0 hc1 hc2 hpal) i hi

/-- Direct actual196 consumer: any three consecutive nongrowth steps
ending at a palindrome obey the restriction in their earliest complete row. -/
theorem actual196_three_nongrowth_adjacent (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hpal : Palindrome (orbit 196 (t + 3)))
    (i : Nat) (hi : i + 1 < L) :
    Compatible (columnSum d L i) (columnSum d L (i + 1)) := by
  apply canonical_three_nongrowth_adjacent (orbit 196 t) d L hcan hc0 hc1 hc2
    ?_ i hi
  simpa only [show t + 3 = ((t + 1) + 1) + 1 by omega, orbit] using hpal

#print axioms actual_column_local
#print axioms profile_edgeB
#print axioms two_nongrowth_profile_adjacent
#print axioms canonical_three_nongrowth_small
#print axioms canonical_three_nongrowth_adjacent
#print axioms actual196_three_nongrowth_adjacent

end P196.Actual196NongrowthAdjacency
