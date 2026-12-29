import Inserted18Columns
import P196.Agent1Pr104Repair.DecimalSafeRuns

/-! A semantic obstruction to a bounded-time letter18 insertion family.
The run persistence theorem is reused from DecimalSafeRuns. These results
connect a literal insertion in the folded representation to the ordinary
decimal orbit of every realization; no witness syntax is assumed. -/
namespace Fusion196.Inserted18
open Lychrel196 DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open DecimalSafeRuns

set_option autoImplicit false
set_option Elab.async false

theorem inserted_hasRun18 (pre suf : List Nat) (center : Option Nat) (m : Nat) :
    HasRun18 (columns (inserted pre suf center m))
      (width (inserted pre suf center m)) m := by
  exact ⟨pre.length, inserted_width_bound pre suf center m,
    fun i hlo hhi => inserted_columns_eighteen pre suf center m i hlo hhi⟩

/-- Every realization of an inserted run of at least `1+2*R` copies of18
avoids palindromes at positive times1 through `R+1`. The original prefix,
complete suffix, center, and inserted length remain unchanged. -/
theorem realization_safe_prefix (pre suf : List Nat) (center : Option Nat)
    (m R n : Nat) (d : Nat → Nat)
    (hc : Canonical n d (width (inserted pre suf center m)))
    (hr : ∀ i, i < width (inserted pre suf center m) →
      columnSum d (width (inserted pre suf center m)) i =
        columns (inserted pre suf center m) i)
    (hsize : 1 + 2 * R ≤ m) :
    ∀ t, t ≤ R → ¬ Palindrome (orbit n (t + 1)) := by
  intro t ht
  apply iter_not_palindrome_of_run n d
    (columns (inserted pre suf center m))
    (width (inserted pre suf center m)) t hc hr
  · exact NormalizationBridge.admissible_congr _ _ _
      (NormalizationBridge.canonical_admissible _ _ _ hc) hr
  · refine ⟨pre.length, ?_, ?_⟩
    · have hb := inserted_width_bound pre suf center m
      omega
    · intro i hlo hhi
      exact inserted_columns_eighteen pre suf center m i hlo (by omega)

/-- A positive-time palindrome after a literal inserted run needs enough
steps to erode that run: an unsafe offset `t` requires `m ≤ 2*t`. -/
theorem palindrome_requires_short_run (pre suf : List Nat) (center : Option Nat)
    (m t n : Nat) (d : Nat → Nat)
    (hc : Canonical n d (width (inserted pre suf center m)))
    (hr : ∀ i, i < width (inserted pre suf center m) →
      columnSum d (width (inserted pre suf center m)) i =
        columns (inserted pre suf center m) i)
    (hp : Palindrome (orbit n (t + 1))) : m ≤ 2 * t := by
  by_cases hn : m ≤ 2 * t
  · exact hn
  · exact False.elim (realization_safe_prefix pre suf center m t n d hc hr
      (by omega) t (by omega) hp)

/-- No fixed positive-time bound can witness palindrome termination for
every sufficiently long insertion at one fixed cut, irrespective of the
representation or proof language used for the terminating paths. -/
theorem no_uniform_bounded_termination
    (pre suf : List Nat) (center : Option Nat) (R M : Nat) :
    ¬ (∀ m, M ≤ m → ∃ n d,
      Canonical n d (width (inserted pre suf center m)) ∧
      (∀ i, i < width (inserted pre suf center m) →
        columnSum d (width (inserted pre suf center m)) i =
          columns (inserted pre suf center m) i) ∧
      ∃ t, t ≤ R ∧ Palindrome (orbit n (t + 1))) := by
  intro all
  obtain ⟨n, d, hc, hr, t, ht, hp⟩ := all (M + 1 + 2 * R) (by omega)
  exact realization_safe_prefix pre suf center (M + 1 + 2 * R) R n d hc hr
    (by omega) t ht hp

#print axioms inserted_hasRun18
#print axioms realization_safe_prefix
#print axioms palindrome_requires_short_run
#print axioms no_uniform_bounded_termination

end Fusion196.Inserted18
