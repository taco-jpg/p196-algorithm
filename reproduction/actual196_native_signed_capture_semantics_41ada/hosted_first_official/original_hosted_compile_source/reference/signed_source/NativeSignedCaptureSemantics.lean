import P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeLookupClauseCapture
import P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNumericClause

/-!
Signed-integer semantics for the exact captured acceptance delta.

This source reuses Compact.Numeric.LiteralHolds and ClauseHolds. It does not
define a second literal semantics. Successful getter checks supply positivity
only for values actually entered into the capture ledger. No positivity,
injectivity or allocation premise is imposed on the entire supplied pool.

The capture, original cache snapshots, request conversion, final pool and
AcceptanceAgreement retain their existing external provenance obligations.
The assignment is always truthAssignment (Meaning M rc x) composed with the
same supplied label. No replacement witness, pool, label or assignment is
introduced. Other encoder families and actual Python execution are not proved.

SOURCE ONLY: this new module and its repaired Lookup dependency are not
asserted compiled or fully accepted by this file.
-/
namespace Agent104.DFASafety.NativeCNF.NativeSignedCaptureSemantics

open Agent107.FoldedDFA
open PrefixAcceptanceContinuation NativeLookupClauseCapture
open Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private def LedgerPositive (ledger : Ledger) : Prop :=
  ∀ row ∈ ledger, 0 < row.2

private theorem lookup_positive (ledger : Ledger) (key : PhysicalKey) (value : Nat) :
    LedgerPositive ledger → lookup ledger key = some value → 0 < value := by
  induction ledger with
  | nil =>
      intro _ hget
      cases hget
  | cons row rest ih =>
      intro hledger hget
      rcases row with ⟨headKey, headValue⟩
      by_cases hk : key = headKey
      · have hs : some headValue = some value := by
          simpa only [lookup, hk, ite_true] using hget
        have heq : headValue = value := Option.some.inj hs
        rw [← heq]
        exact hledger (headKey, headValue) List.mem_cons_self
      · have htail : lookup rest key = some value := by
          simpa only [lookup, hk, ite_false] using hget
        have hpositive : LedgerPositive rest := by
          intro entry hmember
          exact hledger entry (List.mem_cons_of_mem _ hmember)
        exact ih hpositive htail

private theorem resolve_positive (ledger : Ledger)
    (hledger : LedgerPositive ledger)
    (clause : Std.Sat.CNF.Clause PhysicalKey)
    (result : Std.Sat.CNF.Clause Nat)
    (hresolve : resolveClause ledger clause = some result) :
    ∀ literal ∈ result, 0 < literal.1 := by
  induction clause generalizing result with
  | nil =>
      have heq : [] = result := Option.some.inj hresolve
      subst result
      intro literal hmember
      cases hmember
  | cons literal rest ih =>
      cases hget : lookup ledger literal.1 with
      | none => simp [resolveClause, hget] at hresolve
      | some value =>
          cases htail : resolveClause ledger rest with
          | none => simp [resolveClause, hget, htail] at hresolve
          | some values =>
              have hs : some ((value, literal.2) :: values) = some result := by
                simpa only [resolveClause, hget, htail] using hresolve
              have heq : (value, literal.2) :: values = result := Option.some.inj hs
              subst result
              intro entry hmember
              rcases List.mem_cons.mp hmember with heq | hmember
              · cases heq
                exact lookup_positive ledger literal.1 value hledger hget
              · exact ih values htail entry hmember

private theorem signed_literal_ne_zero (literal : Nat × Bool)
    (hpositive : 0 < literal.1) : signedLiteral literal ≠ 0 := by
  rcases literal with ⟨value, polarity⟩
  cases value with
  | zero => exact False.elim (Nat.lt_irrefl 0 hpositive)
  | succ value =>
      cases polarity with
      | false =>
          change Int.negSucc value ≠ Int.ofNat 0
          intro h
          cases h
      | true =>
          change Int.ofNat (Nat.succ value) ≠ Int.ofNat 0
          intro h
          cases h

private theorem emit_nonzero (ledger : Ledger)
    (hledger : LedgerPositive ledger)
    (clause : Std.Sat.CNF.Clause PhysicalKey)
    (observed : List Int) (hcheck : emitCheck ledger clause observed = true) :
    ∀ literal ∈ observed, literal ≠ 0 := by
  cases hresolve : resolveClause ledger clause with
  | none => simp [emitCheck, hresolve] at hcheck
  | some result =>
      have hd : decide (observed = signedClause result) = true := by
        simpa only [emitCheck, hresolve] using hcheck
      have heq : observed = signedClause result := of_decide_eq_true hd
      rw [heq]
      intro literal hmember
      obtain ⟨entry, hentry, heq⟩ := List.mem_map.mp hmember
      rw [← heq]
      exact signed_literal_ne_zero entry
        (resolve_positive ledger hledger clause result hresolve entry hentry)

private theorem capture_from_nonzero (pool : PhysicalKey → Nat)
    (expected : List ExpectedEvent) (observed : List CapturedEvent)
    (ledger : Ledger) (hledger : LedgerPositive ledger)
    (hcheck : checkFrom pool ledger expected observed = true) :
    ∀ clause ∈ emittedClauses observed, ∀ literal ∈ clause, literal ≠ 0 := by
  induction expected generalizing observed ledger with
  | nil =>
      cases observed with
      | nil =>
          intro clause hmember
          cases hmember
      | cons event rest => cases hcheck
  | cons event todo ih =>
      cases observed with
      | nil => cases event <;> cases hcheck
      | cons actual rest =>
          cases event with
          | get key =>
              cases actual with
              | emit clause => cases hcheck
              | get actualKey value =>
                  have hp := Bool.and_eq_true_iff.mp hcheck
                  have hg : actualKey = key ∧ 0 < value ∧ value = pool actualKey :=
                    of_decide_eq_true hp.1
                  have hnext : LedgerPositive ((actualKey, value) :: ledger) := by
                    intro row hmember
                    rcases List.mem_cons.mp hmember with heq | hmember
                    · cases heq
                      exact hg.2.1
                    · exact hledger row hmember
                  exact ih rest ((actualKey, value) :: ledger) hnext hp.2
          | emit clause =>
              cases actual with
              | get key value => cases hcheck
              | emit observedClause =>
                  have hp := Bool.and_eq_true_iff.mp hcheck
                  have hhead := emit_nonzero ledger hledger clause observedClause hp.1
                  have htail := ih rest ledger hledger hp.2
                  intro current hmember literal hliteral
                  rcases List.mem_cons.mp hmember with heq | hmember
                  · cases heq
                    exact hhead literal hliteral
                  · exact htail current hmember literal hliteral

/-- Every emitted integer is nonzero. Positivity is derived from the successful
get events and the earlier-return ledger, not from a global pool hypothesis. -/
theorem checked_capture_nonzero (pool : PhysicalKey → Nat)
    (expected : List ExpectedEvent) (observed : List CapturedEvent)
    (hcheck : checkCapture pool expected observed = true) :
    ∀ clause ∈ emittedClauses observed, ∀ literal ∈ clause, literal ≠ 0 := by
  apply capture_from_nonzero pool expected observed []
  · intro row hmember
    cases hmember
  · exact hcheck

private theorem literal_holds_signed_iff (assignment : Nat → Bool)
    (literal : Nat × Bool) (hnonzero : signedLiteral literal ≠ 0) :
    Numeric.LiteralHolds assignment (signedLiteral literal) ↔
      (assignment literal.1 == literal.2) = true := by
  rcases literal with ⟨value, polarity⟩
  cases value with
  | zero =>
      apply False.elim
      apply hnonzero
      cases polarity <;> rfl
  | succ value =>
      cases polarity with
      | false =>
          change assignment (value + 1) = false ↔
            (assignment (value + 1) == false) = true
          cases assignment (value + 1) <;> simp
      | true =>
          change (0 < value + 1 ∧ assignment (value + 1) = true) ↔
            (assignment (value + 1) == true) = true
          cases assignment (value + 1) <;> simp

private theorem clause_holds_signed_iff (assignment : Nat → Bool)
    (clause : Std.Sat.CNF.Clause Nat)
    (hnonzero : ∀ literal ∈ signedClause clause, literal ≠ 0) :
    Numeric.ClauseHolds assignment (signedClause clause) ↔
      Std.Sat.CNF.Clause.eval assignment clause = true := by
  unfold Numeric.ClauseHolds Std.Sat.CNF.Clause.eval
  rw [List.any_eq_true]
  constructor
  · rintro ⟨literal, hmember, hholds⟩
    obtain ⟨entry, hentry, heq⟩ := List.mem_map.mp hmember
    have hzero : signedLiteral entry ≠ 0 := by
      rw [heq]
      exact hnonzero literal hmember
    refine ⟨entry, hentry, ?_⟩
    apply (literal_holds_signed_iff assignment entry hzero).1
    rw [heq]
    exact hholds
  · rintro ⟨entry, hentry, hvalue⟩
    have hmember : signedLiteral entry ∈ signedClause clause :=
      List.mem_map.mpr ⟨entry, hentry, rfl⟩
    exact ⟨signedLiteral entry, hmember,
      (literal_holds_signed_iff assignment entry (hnonzero _ hmember)).2 hvalue⟩

/-- The existing Boolean CNF semantics and the accepted signed-integer clause
semantics coincide when the signed representation contains no zero literal. -/
theorem signed_cnf_sat_iff (assignment : Nat → Bool) (cnf : Std.Sat.CNF Nat)
    (hnonzero : ∀ clause ∈ signedCNF cnf, ∀ literal ∈ clause, literal ≠ 0) :
    Std.Sat.CNF.Sat assignment cnf ↔
      ∀ clause ∈ signedCNF cnf, Numeric.ClauseHolds assignment clause := by
  constructor
  · intro hsat
    have hall : ∀ clause ∈ cnf, Std.Sat.CNF.Clause.eval assignment clause = true :=
      List.all_eq_true.mp hsat
    intro signed hmember
    obtain ⟨clause, hclause, heq⟩ := List.mem_map.mp hmember
    subst signed
    have hm : signedClause clause ∈ signedCNF cnf :=
      List.mem_map.mpr ⟨clause, hclause, rfl⟩
    exact (clause_holds_signed_iff assignment clause (hnonzero _ hm)).2
      (hall clause hclause)
  · intro hall
    unfold Std.Sat.CNF.Sat Std.Sat.CNF.eval
    apply List.all_eq_true.mpr
    intro clause hclause
    have hm : signedClause clause ∈ signedCNF cnf :=
      List.mem_map.mpr ⟨clause, hclause, rfl⟩
    exact (clause_holds_signed_iff assignment clause (hnonzero _ hm)).1
      (hall _ hm)

/-- A successful acceptance capture preserves the caller's SAME signed
assignment. The old formula is an arbitrary signed clause list already
satisfied by that assignment. Only the new delta needs the nonzero theorem.
The existing acceptance result is applied at old=[]; no fresh label or
additional CutSupport, positive-pool or old Boolean-CNF premise is introduced. -/
theorem checked_acceptance_preserves_same_signed_assignment {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop) (x : Nat → Nat → Fin N → Fin N → Prop)
    (pool : PhysicalKey → Nat) (label : Nat → Atom N)
    (cachedPrefixes : List (List Nat)) (cachedWords : List (List Nat × Option Nat))
    (rev : List (Fin 19)) (slot : Fin 11) (observed : List CapturedEvent)
    (hcheck : checkCapture pool
      (acceptanceProgram N cachedPrefixes cachedWords rev slot) observed = true)
    (hkeys : AcceptanceAgreement pool label rev slot)
    (old : List (List Int))
    (hold : ∀ clause ∈ old,
      Numeric.ClauseHolds (truthAssignment (Meaning M rc x) ∘ label) clause) :
    ∀ clause ∈ old ++ emittedClauses observed,
      Numeric.ClauseHolds (truthAssignment (Meaning M rc x) ∘ label) clause := by
  have hbase := checked_acceptance_same_assignment M rc x pool label
    cachedPrefixes cachedWords rev slot observed hcheck hkeys
    ([] : Std.Sat.CNF Nat) Std.Sat.CNF.sat_nil
  have hdelta : Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label)
      (acceptanceDelta N pool cachedPrefixes cachedWords rev slot) :=
    hbase.2
  have hnonzero : ∀ clause ∈
      signedCNF (acceptanceDelta N pool cachedPrefixes cachedWords rev slot),
      ∀ literal ∈ clause, literal ≠ 0 := by
    rw [← hbase.1]
    exact checked_capture_nonzero pool
      (acceptanceProgram N cachedPrefixes cachedWords rev slot) observed hcheck
  have hsigned := (signed_cnf_sat_iff (truthAssignment (Meaning M rc x) ∘ label)
    (acceptanceDelta N pool cachedPrefixes cachedWords rev slot) hnonzero).1 hdelta
  intro clause hmember
  rcases List.mem_append.mp hmember with holdMember | hdeltaMember
  · exact hold clause holdMember
  · rw [hbase.1] at hdeltaMember
    exact hsigned clause hdeltaMember

#print axioms checked_capture_nonzero
#print axioms signed_cnf_sat_iff
#print axioms checked_acceptance_preserves_same_signed_assignment

end Agent104.DFASafety.NativeCNF.NativeSignedCaptureSemantics
