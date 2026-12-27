import P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeLookupClauseCapture

/-!
Transport an ordered getter/append certificate from a finite projected pool to
the caller's full original pool. Only the keys of actual observed getter events
must agree. No equality is required for unobserved keys or for a default value.

The proof uses the same expected tape, observed tape and initial ledger on both
sides. It does not authenticate capture, establish allocator preservation, or
construct a label. The semantic endpoint retains AcceptanceAgreement for the
full pool and the caller's same old satisfying assignment.
-/
namespace Agent104.DFASafety.NativeCNF.NativeLookupPoolTransport

open Agent107.FoldedTransducer Agent107.FoldedDFA
open PrefixAcceptanceContinuation NativeLookupClauseCapture

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Agreement is restricted to actual observed getter keys, including every
occurrence. Emissions and unobserved keys impose no additional pool equality. -/
def ObservedPoolAgreement (p q : PhysicalKey → Nat)
    (observed : List CapturedEvent) : Prop :=
  ∀ row ∈ getterReturns observed, p row.1 = q row.1

private theorem checkFrom_pool_congr (p q : PhysicalKey → Nat)
    (expected : List ExpectedEvent) (observed : List CapturedEvent)
    (ledger : Ledger) (hpool : ObservedPoolAgreement p q observed) :
    checkFrom p ledger expected observed = checkFrom q ledger expected observed := by
  induction expected generalizing observed ledger with
  | nil =>
      cases observed with
      | nil => rfl
      | cons actual _rest => cases actual <;> rfl
  | cons event todo ih =>
      cases observed with
      | nil => cases event <;> rfl
      | cons actual rest =>
          cases event with
          | get _key =>
              cases actual with
              | emit _clause => rfl
              | get actualKey value =>
                  have hhead : p actualKey = q actualKey :=
                    hpool (actualKey, value) (List.Mem.head _)
                  have hrest : ObservedPoolAgreement p q rest := by
                    intro row hmem
                    exact hpool row (List.Mem.tail _ hmem)
                  simp only [checkFrom, hhead,
                    ih rest ((actualKey, value) :: ledger) hrest]
          | emit clause =>
              cases actual with
              | get _key _value => rfl
              | emit observedClause =>
                  change
                    (emitCheck ledger clause observedClause &&
                      checkFrom p ledger todo rest) =
                    (emitCheck ledger clause observedClause &&
                      checkFrom q ledger todo rest)
                  exact congrArg (fun b => emitCheck ledger clause observedClause && b)
                    (ih rest ledger hpool)

/-- The Boolean result is unchanged, including for a rejected tape. The pools
need agree only on keys that occur in actual observed getter events. -/
theorem checkCapture_pool_congr (p q : PhysicalKey → Nat)
    (expected : List ExpectedEvent) (observed : List CapturedEvent)
    (hpool : ObservedPoolAgreement p q observed) :
    checkCapture p expected observed = checkCapture q expected observed := by
  exact checkFrom_pool_congr p q expected observed [] hpool

/-- A certificate checked using the projected pool derives the complete ordered
prefix delta for the full pool, with the same observed positive ID returns. -/
theorem checked_prefix_capture_transport (N : Nat) (p q : PhysicalKey → Nat)
    (cached : List (List Nat)) (rev : List (Fin 19))
    (observed : List CapturedEvent)
    (hcheck : checkCapture p (prefixProgram N cached rev) observed = true)
    (hpool : ObservedPoolAgreement p q observed) :
    (∀ row ∈ getterReturns observed, 0 < row.2 ∧ row.2 = q row.1) ∧
    emittedClauses observed = signedCNF (prefixDelta N q cached rev) := by
  exact checked_prefix_capture N q cached rev observed
    ((checkCapture_pool_congr p q (prefixProgram N cached rev) observed hpool).symm.trans
      hcheck)

/-- Acceptance transport preserves every occurrence, cache-hit silence,
one-hot vector reuse, and the exact clause and literal order of the old checker. -/
theorem checked_acceptance_capture_transport (N : Nat) (p q : PhysicalKey → Nat)
    (cachedPrefixes : List (List Nat)) (cachedWords : List (List Nat × Option Nat))
    (rev : List (Fin 19)) (slot : Fin 11) (observed : List CapturedEvent)
    (hcheck : checkCapture p
      (acceptanceProgram N cachedPrefixes cachedWords rev slot) observed = true)
    (hpool : ObservedPoolAgreement p q observed) :
    (∀ row ∈ getterReturns observed, 0 < row.2 ∧ row.2 = q row.1) ∧
    emittedClauses observed =
      signedCNF (acceptanceDelta N q cachedPrefixes cachedWords rev slot) := by
  exact checked_acceptance_capture N q cachedPrefixes cachedWords rev slot observed
    ((checkCapture_pool_congr p q
      (acceptanceProgram N cachedPrefixes cachedWords rev slot) observed hpool).symm.trans
      hcheck)

/-- The full pool, label, DFA, Rc interpretation and old assignment remain the
caller's own. Agreement and old satisfiability are required for that same q and
label; none is inferred from the projected pool or from certificate success. -/
theorem checked_acceptance_same_assignment_transport {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop) (x : Nat → Nat → Fin N → Fin N → Prop)
    (p q : PhysicalKey → Nat) (label : Nat → Atom N)
    (cachedPrefixes : List (List Nat)) (cachedWords : List (List Nat × Option Nat))
    (rev : List (Fin 19)) (slot : Fin 11) (observed : List CapturedEvent)
    (hcheck : checkCapture p
      (acceptanceProgram N cachedPrefixes cachedWords rev slot) observed = true)
    (hpool : ObservedPoolAgreement p q observed)
    (hkeys : AcceptanceAgreement q label rev slot)
    (old : Std.Sat.CNF Nat)
    (hold : Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label) old) :
    emittedClauses observed =
      signedCNF (acceptanceDelta N q cachedPrefixes cachedWords rev slot) ∧
    Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label)
      (old ++ acceptanceDelta N q cachedPrefixes cachedWords rev slot) := by
  exact checked_acceptance_same_assignment M rc x q label
    cachedPrefixes cachedWords rev slot observed
    ((checkCapture_pool_congr p q
      (acceptanceProgram N cachedPrefixes cachedWords rev slot) observed hpool).symm.trans
      hcheck)
    hkeys old hold

#print axioms checkCapture_pool_congr
#print axioms checked_prefix_capture_transport
#print axioms checked_acceptance_capture_transport
#print axioms checked_acceptance_same_assignment_transport

end Agent104.DFASafety.NativeCNF.NativeLookupPoolTransport
