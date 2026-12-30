import P196.Automata.Actual196.FoldedDFA.TerminalSaturation.Least
import P196.Automata.Actual196.FoldedDFA.NativeEncodingCompleteness.CanonicalCertificate

/-! The least terminal closure characterizes existence of certificates
with a specified transition table. Canonical Boolean completeness
supplies the rows in the converse direction. -/
namespace Fusion196.TerminalSaturation
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
open Agent104.DFASafety.NativeEncodingCompleteness
set_option autoImplicit false

def SameSteps {N : Nat} (A B : DFA N) : Prop :=
  ∀ state x, x < 19 → A.step state x = B.step state x

theorem sameSteps_run {N : Nat} (A B : DFA N) (same : SameSteps A B)
    (q : Fin N) (xs : List Nat) (valid : ∀ x ∈ xs, x < 19) :
    A.run q xs = B.run q xs := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    rw [DFA.run_cons, DFA.run_cons, same q x (valid x (by simp))]
    exact ih _ (fun z hz => valid z (List.mem_cons_of_mem x hz))

theorem sameSteps_setFinal_accepts {N : Nat} (A B : DFA N)
    (same : SameSteps A B) (w : Word) (valid : ∀ x ∈ w.pairs, x < 19) :
    (setFinal B A.final).accepts w ↔ A.accepts w := by
  change A.final (B.run B.start w.pairs) w.center = true ↔
    A.final (A.run A.start w.pairs) w.center = true
  rw [sameSteps_run A B same A.start w.pairs valid]
  rfl

theorem admissible_pairs_lt {L : Nat} {q : Nat → Nat} (ha : Admissible L q) :
    ∀ x ∈ (foldPrefix L q).pairs, x < 19 := by
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  have h : i.val < L := by have := i.isLt; omega
  have hb := ha.2.2.1 i.val h
  omega

/-- This equivalence holds for the literal four-part checker at a fixed
state count and with a fixed transition table on its entire alphabet. -/
theorem fixed_transitions_certificate_iff {N : Nat} (M : DFA N) :
    (∃ B : BooleanDFA N, SameSteps B.toDFA M ∧
      ∃ raw : Fin N → MonitorState → Bool, ∃ rb : State → Fin N → Fin N → Bool,
        checkBooleanCertificate196 B raw rb = true) ↔
      (∀ u, Forced M u → ¬ Forbidden M u) := by
  constructor
  · rintro ⟨B, same, raw, rb, pass⟩
    simp only [checkBooleanCertificate196, Bool.and_eq_true, and_assoc] at pass
    rcases pass with ⟨hone, hsafe, hhorn, hseed⟩
    have hs := safety_rows_sound B raw hsafe ((checkOneHot_iff B).mp hone)
    have hc := horn_next_closed B.toDFA _ ((checkHorn_iff B.toDFA rb).mp hhorn)
    apply (completion_iff M).mp
    refine ⟨B.toDFA.final, ?_, ?_, ?_⟩
    · intro L q ha hacc
      exact hs L q ha ((sameSteps_setFinal_accepts B.toDFA M same _
        (admissible_pairs_lt ha)).mp hacc)
    · intro L q ha hacc
      apply (sameSteps_setFinal_accepts B.toDFA M same _
        (admissible_pairs_lt (NormalizationBridge.admissible_next q L ha))).mpr
      exact hc L q ha ((sameSteps_setFinal_accepts B.toDFA M same _
        (admissible_pairs_lt ha)).mp hacc)
    · exact (sameSteps_setFinal_accepts B.toDFA M same seed (by decide)).mpr
        ((checkActual196Seed_iff B).mp hseed)
  · intro h
    have safe : Safe (setFinal M (leastMask M)) :=
      (safe_iff_no_forbidden M _).mpr (fun u hb ht => h u ((leastMask_true M u).mp ht) hb)
    obtain ⟨raw,rb,pass⟩ :=
      boolean_certificate_complete (setFinal M (leastMask M)) (least_closed M) safe (least_seed M)
    refine ⟨booleanOfDFA (setFinal M (leastMask M)), ?_, raw,rb,pass⟩
    exact booleanOfDFA_step (setFinal M (leastMask M))

#print axioms fixed_transitions_certificate_iff
end Fusion196.TerminalSaturation
