import P196.Automata.Actual196.FoldedDFA.NativeEncodingCompleteness.SafetyWitness
import P196.Automata.Actual196.FoldedDFA.Actual196Certificate

/-! Completeness of the existing canonical finite Boolean certificate
interface for original Closed/Safe DFAs at the same state count.
The separate native vendor table and CNF identifier map are not asserted. -/
namespace Agent104.DFASafety.NativeEncodingCompleteness
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate MonitorProof
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem booleanOfDFA_admissible_accepts {N : Nat} (M : DFA N)
    (L : Nat) (q : Nat → Nat) (had : Admissible L q) :
    (booleanOfDFA M).toDFA.accepts (foldPrefix L q) ↔
      M.accepts (foldPrefix L q) := by
  apply booleanOfDFA_accepts M
  · intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    have hi : i.val < L := by have := i.isLt; omega
    have hb := had.2.2.1 i.val hi
    omega
  · exact admissible_inputCenter_valid L q had

theorem booleanOfDFA_closed {N : Nat} (M : DFA N) (hc : Closed M) :
    Closed (booleanOfDFA M).toDFA := by
  intro L q had ha
  apply (booleanOfDFA_admissible_accepts M (nextWidth q L) (nextColumns q L)
    (NormalizationBridge.admissible_next q L had)).2
  exact hc L q had ((booleanOfDFA_admissible_accepts M L q had).1 ha)

theorem booleanOfDFA_safe {N : Nat} (M : DFA N) (hs : Safe M) :
    Safe (booleanOfDFA M).toDFA := by
  intro L q had ha
  exact hs L q had ((booleanOfDFA_admissible_accepts M L q had).1 ha)

/-- Every original closed/safe actual196 DFA supplies all four existing
finite Boolean checks without changing its state count or valid language. -/
theorem boolean_certificate_complete {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) :
    ∃ raw : Fin N → MonitorState → Bool,
      ∃ rb : State → Fin N → Fin N → Bool,
        checkBooleanCertificate196 (booleanOfDFA M) raw rb = true := by
  obtain ⟨raw, hraw⟩ := safe_exists_boolean_safety M hs
  obtain ⟨rb, hrb⟩ := (closed_iff_exists_boolean_horn (booleanOfDFA M).toDFA).1
    (booleanOfDFA_closed M hc)
  have hseed' : (booleanOfDFA M).toDFA.accepts ⟨[7], some 18⟩ := by
    apply (booleanOfDFA_accepts M ⟨[7], some 18⟩ (by simp) (by decide)).2
    exact hseed
  refine ⟨raw, rb, ?_⟩
  simp only [checkBooleanCertificate196, Bool.and_eq_true, and_assoc]
  exact ⟨(Encoding.checkOneHot_iff _).2 (booleanOfDFA_oneHot M),
    hraw, hrb, (checkActual196Seed_iff _).2 hseed'⟩

/-- Existence equivalence for the original invariant interface and its
canonical finite Boolean certificate. It does not assert either exists. -/
theorem exists_boolean_certificate_iff {N : Nat} :
    (∃ M : DFA N, Closed M ∧ Safe M ∧ M.accepts ⟨[7], some 18⟩) ↔
      ∃ B : Encoding.BooleanDFA N, ∃ raw : Fin N → MonitorState → Bool,
        ∃ rb : State → Fin N → Fin N → Bool,
          checkBooleanCertificate196 B raw rb = true := by
  constructor
  · rintro ⟨M, hc, hs, hseed⟩
    obtain ⟨raw, rb, hcheck⟩ := boolean_certificate_complete M hc hs hseed
    exact ⟨booleanOfDFA M, raw, rb, hcheck⟩
  · rintro ⟨B, raw, rb, hcheck⟩
    simp only [checkBooleanCertificate196, Bool.and_eq_true, and_assoc] at hcheck
    rcases hcheck with ⟨hone, hsafety, hhorn, hseed⟩
    have hhot := (Encoding.checkOneHot_iff B).1 hone
    refine ⟨B.toDFA, ?_, ?_, (checkActual196Seed_iff B).1 hseed⟩
    · exact (closed_iff_exists_boolean_horn B.toDFA).2 ⟨rb, hhorn⟩
    · exact safety_rows_sound B raw hsafety hhot

#print axioms booleanOfDFA_admissible_accepts
#print axioms booleanOfDFA_closed
#print axioms booleanOfDFA_safe
#print axioms boolean_certificate_complete
#print axioms exists_boolean_certificate_iff
end Agent104.DFASafety.NativeEncodingCompleteness
