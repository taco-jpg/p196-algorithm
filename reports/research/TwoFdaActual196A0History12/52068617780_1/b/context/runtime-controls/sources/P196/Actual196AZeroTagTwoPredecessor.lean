import P196.Actual196AZeroEarlierInverse

/-!
The genuine predecessor of the tag-two ninth row.
Both [11,5,2] and [11,5,11] force the same canonical width and no
overflow. Their predecessors are respectively [5,12,10] and [5,12,15],
with the two mirrored third carries retained.

The actual_ports and zero_emissions helpers are exact attributed reuse
from EarlierInverse and its accepted AOddSourceHistory ancestry.
This module supplies no finite-state transition table or branch exclusion.
-/

namespace Actual196AZeroTagTwoPredecessor

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge CarryHistory
open SevenColumnProjection Direct196Overflow
open Actual196AZeroEarlierInverse

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def TenthPorts (q : Nat → Nat) (L z : Nat) : Prop :=
  q 0 = 5 ∧ q 1 = 12 ∧
    DecimalDigits.carry q 1 = 0 ∧ DecimalDigits.carry q 2 = 1 ∧
    DecimalDigits.carry q 3 = 1 ∧
    DecimalDigits.carry q (L - 1) = 1 ∧
    DecimalDigits.carry q (L - 2) = 1 ∧
    ((z = 2 ∧ q 2 = 10 ∧ DecimalDigits.carry q (L - 3) = 1) ∨
      (z = 11 ∧ q 2 = 15 ∧ DecimalDigits.carry q (L - 3) = 0))

private theorem actual_ports (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L) :
    DecimalDigits.carry q 1 = q 0 / 10 ∧
      DecimalDigits.carry q 2 = (q 1 + DecimalDigits.carry q 1) / 10 ∧
      DecimalDigits.carry q 3 = (q 2 + DecimalDigits.carry q 2) / 10 ∧
      DecimalDigits.carry q L =
        (q 0 + DecimalDigits.carry q (L - 1)) / 10 ∧
      DecimalDigits.carry q (L - 1) =
        (q 1 + DecimalDigits.carry q (L - 2)) / 10 ∧
      DecimalDigits.carry q (L - 2) =
        (q 2 + DecimalDigits.carry q (L - 3)) / 10 := by
  have hp0 := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  have hp1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  have hp2 := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
  simp only [Nat.sub_zero] at hp0
  rw [show L - 1 - 1 = L - 2 by omega] at hp1
  rw [show L - 1 - 2 = L - 3 by omega] at hp2
  refine ⟨?_,rfl,rfl,hp0,hp1,hp2⟩
  change (q 0 + 0) / 10 = q 0 / 10
  rw [Nat.add_zero]

private theorem zero_emissions (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hg : DecimalDigits.carry q L = 0) :
    nextColumns q L 0 + 10 * DecimalDigits.carry q 1 =
        2 * q 0 + DecimalDigits.carry q (L - 1) ∧
      nextColumns q L 1 + 10 *
          (DecimalDigits.carry q 2 + DecimalDigits.carry q (L - 1)) =
        2 * q 1 + DecimalDigits.carry q 1 + DecimalDigits.carry q (L - 2) ∧
      nextColumns q L 2 + 10 *
          (DecimalDigits.carry q 3 + DecimalDigits.carry q (L - 2)) =
        2 * q 2 + DecimalDigits.carry q 2 + DecimalDigits.carry q (L - 3) := by
  have h0 := next_column_no_overflow q L 0 ha.1 ha.2.2.2.1 hg
  have h1 := next_column_no_overflow q L 1 (by omega) ha.2.2.2.1 hg
  have h2 := next_column_no_overflow q L 2 (by omega) ha.2.2.2.1 hg
  have hc0 : DecimalDigits.carry q 0 = 0 := rfl
  simp only [Nat.zero_add,Nat.sub_zero,hg,hc0,Nat.add_zero] at h0
  simp only [Nat.reduceAdd,show L - 1 - 1 = L - 2 by omega] at h1
  simp only [Nat.reduceAdd,show L - 1 - 2 = L - 3 by omega] at h2
  exact ⟨h0,h1,h2⟩

private theorem overflow_eleven_impossible (a c : Nat)
    (_ha : a ≤ 18) (hc : c = a / 10)
    (he : 11 + 10 * c = a + 1) : False := by
  omega

private theorem outer_eleven_zero (a c r : Nat)
    (_ha : a ≤ 18) (hr : r ≤ 1)
    (hc : c = a / 10) (hg : (a + r) / 10 = 0)
    (he : 11 + 10 * c = 2 * a + r) :
    a = 5 ∧ c = 0 ∧ r = 1 := by
  omega

private theorem middle_five (a c r : Nat)
    (_ha : a ≤ 18) (_hcbit : c ≤ 1) (hrbit : r ≤ 1)
    (hc : c = a / 10) (hr : 1 = (a + r) / 10)
    (he : 5 + 10 * (c + 1) = 2 * a + r) :
    a = 12 ∧ c = 1 ∧ r = 1 := by
  omega

private theorem third_two_or_eleven (z a c r : Nat)
    (hz : z = 2 ∨ z = 11)
    (_ha : a ≤ 18) (_hcbit : c ≤ 1) (hrbit : r ≤ 1)
    (hc : c = (a + 1) / 10) (hr : 1 = (a + r) / 10)
    (he : z + 10 * (c + 1) = 2 * a + 1 + r) :
    c = 1 ∧ ((z = 2 ∧ a = 10 ∧ r = 1) ∨
      (z = 11 ∧ a = 15 ∧ r = 0)) := by
  rcases hz with h2 | h11
  · refine ⟨?_,Or.inl ⟨h2,?_,?_⟩⟩ <;> omega
  · refine ⟨?_,Or.inr ⟨h11,?_,?_⟩⟩ <;> omega

/-- The same complete source row supplies every carry in the conclusion.
The third output coefficient distinguishes the two retained predecessors. -/
theorem tag_two_predecessor_ports (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hp : NinthPrefix 2 (nextColumns q L)) :
    DecimalDigits.carry q L = 0 ∧
      TenthPorts q L (nextColumns q L 2) := by
  change nextColumns q L 0 = 11 ∧ nextColumns q L 1 = 5 ∧
    (nextColumns q L 2 = 2 ∨ nextColumns q L 2 = 11) at hp
  obtain ⟨hl1,hl2,hl3,hr0,hr1,hr2⟩ := actual_ports q L ha hL
  have hq0 := ha.2.2.1 0 ha.1
  have hq1 := ha.2.2.1 1 (by omega)
  have hq2 := ha.2.2.1 2 (by omega)
  have hglobal := DecimalDigits.carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hc2 := DecimalDigits.carry_bounded q L ha.2.2.1 2 (by omega)
  have hc3 := DecimalDigits.carry_bounded q L ha.2.2.1 3 hL
  have hrb1 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have hrb2 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  have hrb3 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 3) (by omega)
  by_cases hg : DecimalDigits.carry q L = 0
  · obtain ⟨he0,he1,he2⟩ := zero_emissions q L ha hL hg
    rw [hp.1] at he0
    obtain ⟨h05,hc10,hr11⟩ :=
      outer_eleven_zero (q 0) (DecimalDigits.carry q 1)
        (DecimalDigits.carry q (L - 1)) hq0 hrb1 hl1
        (hr0.symm.trans hg) he0
    rw [hc10,Nat.add_zero] at hl2
    rw [hr11] at hr1
    rw [hp.2.1,hr11,hc10,Nat.add_zero] at he1
    obtain ⟨h112,hc21,hr21⟩ :=
      middle_five (q 1) (DecimalDigits.carry q 2)
        (DecimalDigits.carry q (L - 2)) hq1 hc2 hrb2 hl2 hr1 he1
    rw [hc21] at hl3
    rw [hr21] at hr2
    rw [hc21,hr21] at he2
    obtain ⟨hc31,hthird⟩ :=
      third_two_or_eleven (nextColumns q L 2) (q 2)
        (DecimalDigits.carry q 3) (DecimalDigits.carry q (L - 3))
        hp.2.2 hq2 hc3 hrb3 hl3 hr2 he2
    exact ⟨hg,h05,h112,hc10,hc21,hc31,hr11,hr21,hthird⟩
  · have hone : DecimalDigits.carry q L = 1 := by omega
    have he := next_column_overflow_outer q L ha.1 hone
    rw [hp.1] at he
    exact False.elim (overflow_eleven_impossible (q 0)
      (DecimalDigits.carry q 1) hq0 hl1 he)

/-- Apply the port restriction to the actual ordinary predecessor of
the selected tag-two row, preserving its canonical width and every
nextColumns equality. No new local realization is substituted. -/
theorem actual_tag_two_tenth (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 4 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : NinthPrefix 2 (columnSum d L)) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e L ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      TenthPorts (columnSum e L) L (columnSum d L 2) ∧
      (∀ i, i < L →
        nextColumns (columnSum e L) L i = columnSum d L i) := by
  obtain ⟨e,K,he,hW,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hcan
  let q := columnSum e K
  change nextWidth q K = L at hW
  change (∀ i, i < L → nextColumns q K i = columnSum d L i) at hcols
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax := Agent124.PrefixK.nextWidth_le_succ q K
  have hK : 3 ≤ K := by omega
  have hp' : NinthPrefix 2 (nextColumns q K) := by
    change nextColumns q K 0 = 11 ∧ nextColumns q K 1 = 5 ∧
      (nextColumns q K 2 = 2 ∨ nextColumns q K 2 = 11)
    rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega)]
    exact hp
  obtain ⟨hg,hports⟩ := tag_two_predecessor_ports q K ha hK hp'
  have hKL : K = L := by simpa only [nextWidth,hg,if_true] using hW
  subst K
  rw [hcols 2 (by omega)] at hports
  exact ⟨e,he,hg,hports,hcols⟩

#print axioms tag_two_predecessor_ports
#print axioms actual_tag_two_tenth

end Actual196AZeroTagTwoPredecessor
