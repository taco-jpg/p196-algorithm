import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core
import P196.SevenColumnCertificates.Common.PalindromeBridge

/-!
Exact equality of the complete original symbolic successor from equality
of the full coefficient values. Input widths may differ. Canonical
uniqueness is applied only to ordinary output digits, never to the
non-normalized input coefficient representations.

Source-only draft: no Lean execution or kernel admission is claimed.
-/
namespace P196.OriginalArithmeticGuard.ValueImageBridge

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate

set_option autoImplicit false
set_option Elab.async false

/-- Equal full coefficient values give the same output width and every
output coefficient, with both original overflow branches retained. -/
theorem next_columns_eq_of_value_eq
    (L M : Nat) (q r : Nat → Nat)
    (hq : Admissible L q) (hr : Admissible M r)
    (hv : value q L = value r M) :
    nextWidth q L = nextWidth r M ∧
      ∀ i, i < nextWidth q L →
        nextColumns q L i = nextColumns r M i := by
  obtain ⟨n, d, _, hd, hqd⟩ := valid_word_realizable q L
    hq.1 hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2
  obtain ⟨m, c, _, hc, hrc⟩ := valid_word_realizable r M
    hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2
  obtain ⟨e, he, hqe⟩ := representation_next n d q L hd hqd
  obtain ⟨f, hf, hrf⟩ := representation_next m c r M hc hrc
  have he' : Canonical (value q L) e (nextWidth q L) := by
    rw [← step_eq_word_value n d q L hd hqd]
    exact he
  have hf' : Canonical (value q L) f (nextWidth r M) := by
    rw [hv, ← step_eq_word_value m c r M hc hrc]
    exact hf
  obtain ⟨hw, heq⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique he' hf'
  refine ⟨hw, ?_⟩
  intro i hi
  have hi' : i < nextWidth r M := by
    rw [← hw]
    exact hi
  rw [← hqe i hi, ← hrf i hi']
  unfold columnSum reflected
  rw [← hw, heq i hi, heq (nextWidth q L - 1 - i) (by omega)]

/-- Literal folded output equality, including its actual optional center. -/
theorem next_fold_eq_of_value_eq
    (L M : Nat) (q r : Nat → Nat)
    (hq : Admissible L q) (hr : Admissible M r)
    (hv : value q L = value r M) :
    foldPrefix (nextWidth q L) (nextColumns q L) =
      foldPrefix (nextWidth r M) (nextColumns r M) := by
  obtain ⟨hw, hcols⟩ := next_columns_eq_of_value_eq L M q r hq hr hv
  calc
    foldPrefix (nextWidth q L) (nextColumns q L) =
        foldPrefix (nextWidth q L) (nextColumns r M) :=
      foldPrefix_congr (nextWidth q L) _ _ hcols
    _ = foldPrefix (nextWidth r M) (nextColumns r M) :=
      congrArg (fun K => foldPrefix K (nextColumns r M)) hw

/-- Ready words with equal full coefficient values have exactly the same
original stepWord. This asserts no equality of their input words. -/
theorem stepWord_eq_of_value_eq
    (w z : Word) (hw : Ready w) (hz : Ready z)
    (hv : value (columns w) (width w) = value (columns z) (width z)) :
    stepWord w = stepWord z := by
  exact next_fold_eq_of_value_eq (width w) (width z)
    (columns w) (columns z) (ready_admissible hw) (ready_admissible hz) hv

#print axioms next_columns_eq_of_value_eq
#print axioms next_fold_eq_of_value_eq
#print axioms stepWord_eq_of_value_eq

end P196.OriginalArithmeticGuard.ValueImageBridge
