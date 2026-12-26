import P196.Foundations.LychrelDigitSums

/-!
# A mixed nine-port cannot occur across two genuine folded rows

This is a whole-row physical carry obstruction. The later A0 consumer
supplies the same actual fourth and third predecessors for r and q.
No spatial substring is identified with a separate orbit value.
-/

namespace Actual196OverflowSkewNine

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

private theorem skew_step
    (r q : Nat → Nat) (M i : Nat)
    (hr : Admissible M r) (hq : Admissible (M + 1) q)
    (hcr : carry r M = 1)
    (hrow : ∀ j, j < M + 1 → nextColumns r M j = q j)
    (hi : i + 1 < M)
    (hv : r i = 9)
    (hrl : carry r (i + 1) = 0)
    (hrh : carry r (M - i) = 1)
    (hql : carry q (i + 1) = 1)
    (hqh : carry q (M - i) = 1) :
    r (i + 1) = 9 ∧
      carry r (i + 1 + 1) = 0 ∧
      carry r (M - (i + 1)) = 1 ∧
      carry q (i + 1 + 1) = 1 ∧
      carry q (M - (i + 1)) = 1 := by
  have hprev := (folded_carry_transition r M i (by omega) hr.2.2.2.1).2
  have hrlow := (folded_carry_transition r M (i + 1) hi hr.2.2.2.1).1
  have hqt := folded_carry_transition q (M + 1) (i + 1)
    (by omega) hq.2.2.2.1
  have he := next_column_overflow_interior r M (i + 1)
    (by omega) hi hr.2.2.2.1 hcr
  have hbr := carry_bounded r M hr.2.2.1 (M - 1 - i) (by omega)
  have hbq := carry_bounded q (M + 1) hq.2.2.1
    (M - (i + 1)) (by omega)
  have hx := hr.2.2.1 (i + 1) hi
  rw [hv,hrh] at hprev
  rw [hrl] at hrlow
  rw [show M + 1 - (i + 1) = M - i by omega,
    show M + 1 - 1 - (i + 1) = M - (i + 1) by omega,
    hql,hqh] at hqt
  rw [show i + 1 - 1 = i by omega,
    show M - (i + 1) + 1 = M - i by omega,
    hv,hrl,hrh,hrow (i + 1) (by omega)] at he
  have hrin : carry r (M - (i + 1)) = 1 := by
    have hsame : M - (i + 1) = M - 1 - i := by omega
    rw [hsame]
    omega
  rw [hrin] at he
  have hqv : q (i + 1) = 9 := by omega
  have hrv : r (i + 1) = 9 := by omega
  have hrl' : carry r (i + 1 + 1) = 0 := by omega
  have hql' : carry q (i + 1 + 1) = 1 := by omega
  have hqh' : carry q (M - (i + 1)) = 1 := by omega
  exact ⟨hrv,hrl',hrin,hql',hqh'⟩

/-- The same reflected carry sequence must reach its true terminal
boundary. A skew nine-port cannot be continued by a complete overflowing
source whose next folded row has the indicated actual carries. -/
theorem skew_nine_impossible
    (r q : Nat → Nat) (M i : Nat)
    (hr : Admissible M r) (hq : Admissible (M + 1) q)
    (hcr : carry r M = 1)
    (hrow : ∀ j, j < M + 1 → nextColumns r M j = q j)
    (hi : i < M)
    (hv : r i = 9)
    (hrl : carry r (i + 1) = 0)
    (hrh : carry r (M - i) = 1)
    (hql : carry q (i + 1) = 1)
    (hqh : carry q (M - i) = 1) : False := by
  have hrun : ∀ n, i + n < M →
      r (i + n) = 9 ∧
        carry r (i + n + 1) = 0 ∧
        carry r (M - (i + n)) = 1 ∧
        carry q (i + n + 1) = 1 ∧
        carry q (M - (i + n)) = 1 := by
    intro n
    induction n with
    | zero =>
        intro _hn
        simpa only [Nat.add_zero] using
          (show r i = 9 ∧ carry r (i + 1) = 0 ∧
            carry r (M - i) = 1 ∧ carry q (i + 1) = 1 ∧
            carry q (M - i) = 1 from ⟨hv,hrl,hrh,hql,hqh⟩)
    | succ n ih =>
        intro hn
        obtain ⟨hv',hrl',hrh',hql',hqh'⟩ := ih (by omega)
        have hs := skew_step r q M (i + n) hr hq hcr hrow
          (by omega) hv' hrl' hrh' hql' hqh'
        simpa only [Nat.add_assoc] using hs
  have hlast := hrun (M - 1 - i) (by omega)
  have hindex : i + (M - 1 - i) + 1 = M := by omega
  rw [hindex,hcr] at hlast
  omega

#print axioms skew_nine_impossible

end Actual196OverflowSkewNine
