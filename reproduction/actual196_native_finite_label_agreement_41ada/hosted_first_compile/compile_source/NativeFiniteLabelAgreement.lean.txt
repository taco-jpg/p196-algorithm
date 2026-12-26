import Init.Data.List.OfFn
import P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeLookupPoolTransport

/-!
A finite, executable check of the caller's existing label on exactly the typed
keys required by PrefixAcceptanceContinuation.AcceptanceAgreement.

The expected atoms are computed from the finite state type and the request.
Certificate rows carry only a physical key and a positive numeric identifier.
The checker compares those rows with the same supplied full pool and label; it
does not allocate identifiers, choose a label, or construct a new assignment.

Every prefix in the request chain is covered even when a cache hit suppresses
all corresponding getter events. The certificate order below is a finite
coverage order, not an asserted Python execution order. Actual capture, pool,
cache and label authenticity remain separate obligations.
-/
namespace Agent104.DFASafety.NativeCNF.NativeFiniteLabelAgreement

open Agent107.FoldedTransducer Agent107.FoldedDFA
open PrefixAcceptanceContinuation NativeLookupClauseCapture NativeLookupPoolTransport

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- A certificate cannot choose an expected semantic atom. -/
structure ObservedBinding where
  key : PhysicalKey
  value : Nat
  deriving DecidableEq, Repr

abbrev RequiredBinding (N : Nat) := PhysicalKey × Atom N

private def states (N : Nat) : List (Fin N) :=
  List.ofFn (fun a : Fin N => a)

private theorem mem_states {N : Nat} (a : Fin N) : a ∈ states N :=
  List.mem_ofFn.mpr ⟨a, rfl⟩

/-- All state keys at one prefix, in increasing state order. -/
def stateBindings (N : Nat) (xs : List Nat) : List (RequiredBinding N) :=
  (states N).map fun a => (PhysicalKey.s xs a.val, Atom.s xs a)

/-- Every source/target transition key for the requested letter. -/
def transitionBindings (N : Nat) (q : Fin 19) : List (RequiredBinding N) :=
  (states N).flatMap fun a =>
    (states N).map fun b =>
      (PhysicalKey.d a.val q.val b.val, Atom.d a q b)

/-- Every state at the requested terminal slot. -/
def terminalBindings (N : Nat) (slot : Fin 11) : List (RequiredBinding N) :=
  (states N).map fun a => (PhysicalKey.e a.val slot.val, Atom.e a slot)

/-- The complete requested chain, independent of any cache. -/
def prefixBindings (N : Nat) : List (Fin 19) → List (RequiredBinding N)
  | [] => stateBindings N []
  | q :: parent =>
      prefixBindings N parent ++
        (stateBindings N (letters (q :: parent)) ++ transitionBindings N q)

/-- Complete finite coverage for the existing AcceptanceAgreement predicate. -/
def acceptanceBindings (N : Nat) (rev : List (Fin 19)) (slot : Fin 11) :
    List (RequiredBinding N) :=
  prefixBindings N rev ++
    (terminalBindings N slot ++
      [(PhysicalKey.accept (letters rev) (nativeCenter slot),
        Atom.accept (requestedSample rev slot))])

/-- Validate one actual row against the independently computed required atom. -/
def bindingCheck {N : Nat} (pool : PhysicalKey → Nat) (label : Nat → Atom N)
    (expected : RequiredBinding N) (actual : ObservedBinding) : Bool :=
  decide (actual.key = expected.1 ∧
    0 < actual.value ∧
    actual.value = pool expected.1 ∧
    label actual.value = expected.2)

/-- Exact length, order, physical keys, positive IDs, pool and label agreement. -/
def checkBindings {N : Nat} (pool : PhysicalKey → Nat) (label : Nat → Atom N) :
    List (RequiredBinding N) → List ObservedBinding → Bool
  | [], [] => true
  | expected :: todo, actual :: rest =>
      bindingCheck pool label expected actual && checkBindings pool label todo rest
  | _, _ => false

def checkAcceptanceLabels {N : Nat} (pool : PhysicalKey → Nat)
    (label : Nat → Atom N) (rev : List (Fin 19)) (slot : Fin 11)
    (certificate : List ObservedBinding) : Bool :=
  checkBindings pool label (acceptanceBindings N rev slot) certificate

private theorem checkBindings_sound {N : Nat} (pool : PhysicalKey → Nat)
    (label : Nat → Atom N) (expected : List (RequiredBinding N)) :
    ∀ certificate, checkBindings pool label expected certificate = true →
      ∀ entry ∈ expected, label (pool entry.1) = entry.2 := by
  induction expected with
  | nil =>
      intro _certificate _hcheck entry hmem
      cases hmem
  | cons expectedHead expectedTail ih =>
      intro certificate hcheck
      cases certificate with
      | nil => cases hcheck
      | cons actual rest =>
          have hp :
              bindingCheck pool label expectedHead actual = true ∧
              checkBindings pool label expectedTail rest = true :=
            Bool.and_eq_true_iff.mp hcheck
          have hk :
              actual.key = expectedHead.1 ∧
              0 < actual.value ∧
              actual.value = pool expectedHead.1 ∧
              label actual.value = expectedHead.2 :=
            of_decide_eq_true hp.1
          intro entry hmem
          rcases List.mem_cons.mp hmem with hhead | htail
          · subst entry
            calc
              label (pool expectedHead.1) = label actual.value :=
                congrArg label hk.2.2.1.symm
              _ = expectedHead.2 := hk.2.2.2
          · exact ih rest hp.2 entry htail

private theorem mem_stateBindings {N : Nat} (xs : List Nat) (a : Fin N) :
    (PhysicalKey.s xs a.val, Atom.s xs a) ∈ stateBindings N xs :=
  List.mem_map.mpr ⟨a, mem_states a, rfl⟩

private theorem mem_transitionBindings {N : Nat} (q : Fin 19) (a b : Fin N) :
    (PhysicalKey.d a.val q.val b.val, Atom.d a q b) ∈ transitionBindings N q := by
  apply List.mem_flatMap.mpr
  refine ⟨a, mem_states a, ?_⟩
  exact List.mem_map.mpr ⟨b, mem_states b, rfl⟩

private theorem mem_terminalBindings {N : Nat} (slot : Fin 11) (a : Fin N) :
    (PhysicalKey.e a.val slot.val, Atom.e a slot) ∈ terminalBindings N slot :=
  List.mem_map.mpr ⟨a, mem_states a, rfl⟩

private theorem prefixAgreement_of_bindings {N : Nat} (pool : PhysicalKey → Nat)
    (label : Nat → Atom N) (rev : List (Fin 19)) :
    (∀ entry ∈ prefixBindings N rev, label (pool entry.1) = entry.2) →
      PrefixAgreement pool label rev := by
  induction rev with
  | nil =>
      intro h a
      exact h (PhysicalKey.s [] a.val, Atom.s [] a) (mem_stateBindings [] a)
  | cons q parent ih =>
      intro h
      refine ⟨ih ?_, ?_, ?_⟩
      · intro entry hmem
        exact h entry (List.mem_append.mpr (Or.inl hmem))
      · intro a
        exact h (PhysicalKey.s (letters (q :: parent)) a.val,
          Atom.s (letters (q :: parent)) a)
          (List.mem_append.mpr (Or.inr
            (List.mem_append.mpr (Or.inl
              (mem_stateBindings (letters (q :: parent)) a)))))
      · intro a b
        exact h (PhysicalKey.d a.val q.val b.val, Atom.d a q b)
          (List.mem_append.mpr (Or.inr
            (List.mem_append.mpr (Or.inr (mem_transitionBindings q a b)))))

/-- Successful finite validation derives the existing predicate for the SAME
supplied label and full pool, including keys omitted by cache-hit traces. -/
theorem checked_acceptance_label_agreement {N : Nat} (pool : PhysicalKey → Nat)
    (label : Nat → Atom N) (rev : List (Fin 19)) (slot : Fin 11)
    (certificate : List ObservedBinding)
    (hcheck : checkAcceptanceLabels pool label rev slot certificate = true) :
    AcceptanceAgreement pool label rev slot := by
  have hall := checkBindings_sound pool label (acceptanceBindings N rev slot)
    certificate hcheck
  refine ⟨?_, ?_, ?_⟩
  · apply prefixAgreement_of_bindings pool label rev
    intro entry hmem
    exact hall entry (List.mem_append.mpr (Or.inl hmem))
  · intro a
    exact hall (PhysicalKey.e a.val slot.val, Atom.e a slot)
      (List.mem_append.mpr (Or.inr
        (List.mem_append.mpr (Or.inl (mem_terminalBindings slot a)))))
  · exact hall
      (PhysicalKey.accept (letters rev) (nativeCenter slot),
        Atom.accept (requestedSample rev slot))
      (List.mem_append.mpr (Or.inr
        (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))))

/-- A complete label certificate replaces the abstract key-agreement premise.
The old satisfying assignment is retained verbatim. The observed-key pool
agreement only transports the capture; the label check uses the caller's full
pool, including any required keys absent from the observed getter tape. -/
theorem checked_capture_preserves_same_assignment {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop) (x : Nat → Nat → Fin N → Fin N → Prop)
    (p q : PhysicalKey → Nat) (label : Nat → Atom N)
    (cachedPrefixes : List (List Nat)) (cachedWords : List (List Nat × Option Nat))
    (rev : List (Fin 19)) (slot : Fin 11) (observed : List CapturedEvent)
    (certificate : List ObservedBinding)
    (hcheck : checkCapture p
      (acceptanceProgram N cachedPrefixes cachedWords rev slot) observed = true)
    (hpool : ObservedPoolAgreement p q observed)
    (hlabels : checkAcceptanceLabels q label rev slot certificate = true)
    (old : Std.Sat.CNF Nat)
    (hold : Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label) old) :
    emittedClauses observed =
      signedCNF (acceptanceDelta N q cachedPrefixes cachedWords rev slot) ∧
    Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label)
      (old ++ acceptanceDelta N q cachedPrefixes cachedWords rev slot) := by
  exact checked_acceptance_same_assignment_transport M rc x p q label
    cachedPrefixes cachedWords rev slot observed hcheck hpool
    (checked_acceptance_label_agreement q label rev slot certificate hlabels)
    old hold

end Agent104.DFASafety.NativeCNF.NativeFiniteLabelAgreement
