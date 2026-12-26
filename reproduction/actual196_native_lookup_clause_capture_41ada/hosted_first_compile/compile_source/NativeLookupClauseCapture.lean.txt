import P196.FoldedDFAMonitor.NativeEncodingCompleteness.PrefixAcceptanceContinuation

/-!
Finite getter/append certificates for the saved Learner.prefix and
Learner.acceptance methods. The expected tape specifies IDPool getter order;
the observed tape carries each returned identifier and each appended signed
clause. Emission checks resolve literals through the ledger of earlier actual
getter returns. One-hot pair clauses therefore reuse the one recorded vector.

The same supplied final pool is checked at every getter. This is a certificate
condition, not a proof of the Python allocator or of authentic trace capture.
The old cache, canonical request, complete tape boundaries, final pool and
RequestAgreement remain external. No other encoder family is covered here.
-/
namespace Agent104.DFASafety.NativeCNF.NativeLookupClauseCapture

open Agent107.FoldedTransducer Agent107.FoldedDFA
open PrefixAcceptanceContinuation

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

inductive ExpectedEvent where
  | get (key : PhysicalKey)
  | emit (clause : Std.Sat.CNF.Clause PhysicalKey)
  deriving DecidableEq, Repr

inductive CapturedEvent where
  | get (key : PhysicalKey) (value : Nat)
  | emit (clause : List Int)
  deriving DecidableEq, Repr

abbrev Ledger := List (PhysicalKey × Nat)

def signedLiteral (literal : Nat × Bool) : Int :=
  if literal.2 then Int.ofNat literal.1 else -Int.ofNat literal.1

def signedClause (clause : Std.Sat.CNF.Clause Nat) : List Int :=
  clause.map signedLiteral

def signedCNF (cnf : Std.Sat.CNF Nat) : List (List Int) :=
  cnf.map signedClause

/-- Most recent observed return for this exact key. No identifier is allocated. -/
def lookup : Ledger → PhysicalKey → Option Nat
  | [], _key => none
  | row :: rest, key => if key = row.1 then some row.2 else lookup rest key

def resolveClause (ledger : Ledger) :
    Std.Sat.CNF.Clause PhysicalKey → Option (Std.Sat.CNF.Clause Nat)
  | [] => some []
  | literal :: rest =>
      match lookup ledger literal.1, resolveClause ledger rest with
      | some value, some tail => some ((value, literal.2) :: tail)
      | _, _ => none

def emitCheck (ledger : Ledger) (expected : Std.Sat.CNF.Clause PhysicalKey)
    (observed : List Int) : Bool :=
  match resolveClause ledger expected with
  | none => false
  | some clause => decide (observed = signedClause clause)

/-- Exact event shape, count and order are checked. A getter return must be
positive and equal the same final pool. Every emission uses earlier returns. -/
def checkFrom (pool : PhysicalKey → Nat) (ledger : Ledger) :
    List ExpectedEvent → List CapturedEvent → Bool
  | [], [] => true
  | .get key :: todo, .get actual value :: rest =>
      decide (actual = key ∧ 0 < value ∧ value = pool actual) &&
        checkFrom pool ((actual, value) :: ledger) todo rest
  | .emit clause :: todo, .emit observed :: rest =>
      emitCheck ledger clause observed && checkFrom pool ledger todo rest
  | _, _ => false

def checkCapture (pool : PhysicalKey → Nat)
    (expected : List ExpectedEvent) (observed : List CapturedEvent) : Bool :=
  checkFrom pool [] expected observed

def programClauses : List ExpectedEvent → Std.Sat.CNF PhysicalKey
  | [] => []
  | .get _ :: rest => programClauses rest
  | .emit clause :: rest => clause :: programClauses rest

def emittedClauses : List CapturedEvent → List (List Int)
  | [] => []
  | .get _ _ :: rest => emittedClauses rest
  | .emit clause :: rest => clause :: emittedClauses rest

def getterReturns : List CapturedEvent → Ledger
  | [] => []
  | .get key value :: rest => (key, value) :: getterReturns rest
  | .emit _ :: rest => getterReturns rest

private def LedgerValid (pool : PhysicalKey → Nat) (ledger : Ledger) : Prop :=
  ∀ row ∈ ledger, 0 < row.2 ∧ row.2 = pool row.1

private theorem lookup_mem (ledger : Ledger) (key : PhysicalKey) (value : Nat) :
    lookup ledger key = some value → (key, value) ∈ ledger := by
  induction ledger with
  | nil =>
      intro h
      cases h
  | cons row rest ih =>
      rcases row with ⟨key', value'⟩
      intro h
      by_cases hk : key = key'
      · have hs : some value' = some value := by
          simpa only [lookup, hk, ite_true] using h
        have hv : value' = value := Option.some.inj hs
        subst key'
        subst value'
        exact List.mem_cons_self
      · simp only [lookup, hk, ite_false] at h
        exact List.mem_cons_of_mem _ (ih h)

private theorem resolve_exact (pool : PhysicalKey → Nat) (ledger : Ledger)
    (hledger : LedgerValid pool ledger) (clause : Std.Sat.CNF.Clause PhysicalKey)
    (result : Std.Sat.CNF.Clause Nat)
    (hresolve : resolveClause ledger clause = some result) :
    result = Std.Sat.CNF.Clause.relabel pool clause := by
  induction clause generalizing result with
  | nil =>
      exact (Option.some.inj hresolve).symm
  | cons literal rest ih =>
      cases hget : lookup ledger literal.1 with
      | none =>
          simp [resolveClause, hget] at hresolve
      | some value =>
          cases htail : resolveClause ledger rest with
          | none =>
              simp [resolveClause, hget, htail] at hresolve
          | some values =>
              have hs : some ((value, literal.2) :: values) = some result := by
                simpa only [resolveClause, hget, htail] using hresolve
              have hv := hledger (literal.1, value)
                (lookup_mem ledger literal.1 value hget)
              have hout : (value, literal.2) :: values = result :=
                Option.some.inj hs
              subst result
              have hvalue : value = pool literal.1 := hv.2
              simp only [Std.Sat.CNF.Clause.relabel, List.map_cons,
                hvalue, ih values htail]

private theorem emit_exact (pool : PhysicalKey → Nat) (ledger : Ledger)
    (hledger : LedgerValid pool ledger) (clause : Std.Sat.CNF.Clause PhysicalKey)
    (observed : List Int) (hcheck : emitCheck ledger clause observed = true) :
    observed = signedClause (Std.Sat.CNF.Clause.relabel pool clause) := by
  cases hresolve : resolveClause ledger clause with
  | none =>
      simp [emitCheck, hresolve] at hcheck
  | some result =>
      have hd : decide (observed = signedClause result) = true := by
        simpa only [emitCheck, hresolve] using hcheck
      have heq : observed = signedClause result := of_decide_eq_true hd
      rw [resolve_exact pool ledger hledger clause result hresolve] at heq
      exact heq

private theorem capture_from_exact (pool : PhysicalKey → Nat)
    (expected : List ExpectedEvent) (observed : List CapturedEvent)
    (ledger : Ledger) (hledger : LedgerValid pool ledger)
    (hcheck : checkFrom pool ledger expected observed = true) :
    LedgerValid pool (getterReturns observed) ∧
    emittedClauses observed =
      signedCNF (Std.Sat.CNF.relabel pool (programClauses expected)) := by
  induction expected generalizing observed ledger with
  | nil =>
      cases observed with
      | nil =>
          refine ⟨?_, rfl⟩
          intro row hm
          cases hm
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
                  have hnext : LedgerValid pool ((actualKey, value) :: ledger) := by
                    intro row hm
                    rcases List.mem_cons.mp hm with heq | hm
                    · cases heq
                      exact hg.2
                    · exact hledger row hm
                  have ht := ih rest ((actualKey, value) :: ledger) hnext hp.2
                  refine ⟨?_, ht.2⟩
                  intro row hm
                  rcases List.mem_cons.mp hm with heq | hm
                  · cases heq
                    exact hg.2
                  · exact ht.1 row hm
          | emit clause =>
              cases actual with
              | get key value => cases hcheck
              | emit observedClause =>
                  have hp := Bool.and_eq_true_iff.mp hcheck
                  have hemit := emit_exact pool ledger hledger clause observedClause hp.1
                  have ht := ih rest ledger hledger hp.2
                  refine ⟨ht.1, ?_⟩
                  change observedClause :: emittedClauses rest =
                    signedClause (Std.Sat.CNF.Clause.relabel pool clause) ::
                      signedCNF (Std.Sat.CNF.relabel pool (programClauses todo))
                  rw [hemit, ht.2]

/-- A successful finite check preserves every observed positive getter return
and derives the complete ordered signed emission list from the same pool. -/
private theorem checked_capture_exact (pool : PhysicalKey → Nat)
    (expected : List ExpectedEvent) (observed : List CapturedEvent)
    (hcheck : checkCapture pool expected observed = true) :
    (∀ row ∈ getterReturns observed, 0 < row.2 ∧ row.2 = pool row.1) ∧
    emittedClauses observed =
      signedCNF (Std.Sat.CNF.relabel pool (programClauses expected)) := by
  apply capture_from_exact pool expected observed []
  · intro row hm
    cases hm
  · exact hcheck

private def orderedPairs (N : Nat) : List (Fin N × Fin N) :=
  (List.finRange N).flatMap fun a =>
    ((List.finRange N).filter fun b => decide (a.val < b.val)).map fun b => (a, b)

private def stateKeys (N : Nat) (xs : List Nat) : List PhysicalKey :=
  (List.finRange N).map fun a => .s xs a.val

private def stateBody (N : Nat) (xs : List Nat) : Std.Sat.CNF PhysicalKey :=
  ((stateKeys N xs).map fun key => (key, true)) ::
    (orderedPairs N).map fun p => [(.s xs p.1.val, false), (.s xs p.2.val, false)]

/-- All N getter calls precede the one-hot block. Pair clauses contain no
additional getters: they use the earlier vector's exact recorded values. -/
def stateProgram (N : Nat) (xs : List Nat) : List ExpectedEvent :=
  (stateKeys N xs).map ExpectedEvent.get ++
    (stateBody N xs).map ExpectedEvent.emit

def transitionProgram (parent : List (Fin 19)) (q : Fin 19)
    {N : Nat} (a b : Fin N) : List ExpectedEvent :=
  [.get (.s (letters parent) a.val), .get (.d a.val q.val b.val),
   .get (.s (letters parent ++ [q.val]) b.val),
   .emit [(.s (letters parent) a.val, false), (.d a.val q.val b.val, false),
     (.s (letters parent ++ [q.val]) b.val, true)]]

private def childBody (N : Nat) (parent : List (Fin 19))
    (q : Fin 19) : Std.Sat.CNF PhysicalKey :=
  stateBody N (letters parent ++ [q.val]) ++
    (List.finRange N).flatMap fun a =>
      (List.finRange N).map fun b =>
        [(.s (letters parent) a.val, false), (.d a.val q.val b.val, false),
         (.s (letters parent ++ [q.val]) b.val, true)]

def childProgram (N : Nat) (parent : List (Fin 19))
    (q : Fin 19) : List ExpectedEvent :=
  stateProgram N (letters parent ++ [q.val]) ++
    (List.finRange N).flatMap fun a =>
      (List.finRange N).flatMap fun b => transitionProgram parent q a b

/-- Cache-hit silence and parent-first recursion match the saved prefix call.
No initial-state unit is emitted by this method. -/
def prefixProgram (N : Nat) (cached : List (List Nat)) :
    List (Fin 19) → List ExpectedEvent
  | [] => if [] ∈ cached then [] else stateProgram N []
  | q :: parent =>
      if letters (q :: parent) ∈ cached then []
      else prefixProgram N cached parent ++ childProgram N parent q

def acceptanceRowProgram (rev : List (Fin 19)) (slot : Fin 11)
    {N : Nat} (a : Fin N) : List ExpectedEvent :=
  [.get (.s (letters rev) a.val), .get (.e a.val slot.val),
   .emit [(.s (letters rev) a.val, false),
     (.accept (letters rev) (nativeCenter slot), false), (.e a.val slot.val, true)],
   .get (.s (letters rev) a.val), .get (.e a.val slot.val),
   .emit [(.s (letters rev) a.val, false),
     (.accept (letters rev) (nativeCenter slot), true), (.e a.val slot.val, false)]]

private def acceptanceBody (N : Nat) (rev : List (Fin 19))
    (slot : Fin 11) : Std.Sat.CNF PhysicalKey :=
  (List.finRange N).flatMap fun a =>
    [[(.s (letters rev) a.val, false),
      (.accept (letters rev) (nativeCenter slot), false), (.e a.val slot.val, true)],
     [(.s (letters rev) a.val, false),
      (.accept (letters rev) (nativeCenter slot), true), (.e a.val slot.val, false)]]

/-- One acceptance-ID getter occurs after the prefix and before every row.
Each state makes its own s/e calls for forward, then again for backward. -/
def acceptanceProgram (N : Nat) (cachedPrefixes : List (List Nat))
    (cachedWords : List (List Nat × Option Nat))
    (rev : List (Fin 19)) (slot : Fin 11) : List ExpectedEvent :=
  if wordKey rev slot ∈ cachedWords then []
  else
    (prefixProgram N cachedPrefixes rev ++
      [.get (.accept (letters rev) (nativeCenter slot))]) ++
      (List.finRange N).flatMap fun a => acceptanceRowProgram rev slot a

private theorem programClauses_append (left right : List ExpectedEvent) :
    programClauses (left ++ right) = programClauses left ++ programClauses right := by
  induction left with
  | nil => rfl
  | cons event rest ih =>
      cases event <;> simp only [List.cons_append, programClauses, ih]

private theorem programClauses_gets (keys : List PhysicalKey) :
    programClauses (keys.map ExpectedEvent.get) = [] := by
  induction keys with
  | nil => rfl
  | cons key rest ih => simp only [List.map_cons, programClauses, ih]

private theorem programClauses_emits (clauses : Std.Sat.CNF PhysicalKey) :
    programClauses (clauses.map ExpectedEvent.emit) = clauses := by
  induction clauses with
  | nil => rfl
  | cons clause rest ih => simp only [List.map_cons, programClauses, ih]

private theorem programClauses_flatMap {α : Type} (xs : List α)
    (f : α → List ExpectedEvent) :
    programClauses (xs.flatMap f) = xs.flatMap fun a => programClauses (f a) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.flatMap_cons, programClauses_append, ih]

private theorem erased_state (N : Nat) (xs : List Nat) :
    programClauses (stateProgram N xs) = stateBody N xs := by
  simp only [stateProgram, programClauses_append, programClauses_gets,
    List.nil_append, programClauses_emits]

private theorem erased_child (N : Nat) (parent : List (Fin 19)) (q : Fin 19) :
    programClauses (childProgram N parent q) = childBody N parent q := by
  simp only [childProgram, childBody, programClauses_append, erased_state,
    programClauses_flatMap, transitionProgram, programClauses, ← List.map_eq_flatMap]

private theorem state_numeric (N : Nat) (pool : PhysicalKey → Nat) (xs : List Nat) :
    Std.Sat.CNF.relabel pool (stateBody N xs) =
      ((List.finRange N).map fun a => (pool (.s xs a.val), true)) ::
        (orderedPairs N).map fun p =>
          [(pool (.s xs p.1.val), false), (pool (.s xs p.2.val), false)] := by
  simp only [stateBody, stateKeys, Std.Sat.CNF.relabel, Std.Sat.CNF.Clause.relabel,
    List.map_cons, List.map_nil, List.map_map, Function.comp_def]

private theorem child_numeric (N : Nat) (pool : PhysicalKey → Nat)
    (parent : List (Fin 19)) (q : Fin 19) :
    Std.Sat.CNF.relabel pool (childBody N parent q) =
      (((List.finRange N).map fun a =>
        (pool (.s (letters parent ++ [q.val]) a.val), true)) ::
        (orderedPairs N).map fun p =>
          [(pool (.s (letters parent ++ [q.val]) p.1.val), false),
           (pool (.s (letters parent ++ [q.val]) p.2.val), false)]) ++
      (List.finRange N).flatMap fun a =>
        (List.finRange N).map fun b =>
          [(pool (.s (letters parent) a.val), false),
           (pool (.d a.val q.val b.val), false),
           (pool (.s (letters parent ++ [q.val]) b.val), true)] := by
  rw [childBody, Std.Sat.CNF.relabel_append, state_numeric]
  simp only [Std.Sat.CNF.relabel, Std.Sat.CNF.Clause.relabel, List.map_flatMap,
    List.map_map, List.map_cons, List.map_nil, Function.comp_def]

private theorem erased_prefix (N : Nat) (pool : PhysicalKey → Nat)
    (cached : List (List Nat)) (rev : List (Fin 19)) :
    Std.Sat.CNF.relabel pool (programClauses (prefixProgram N cached rev)) =
      prefixDelta N pool cached rev := by
  induction rev with
  | nil =>
      by_cases h : [] ∈ cached
      · simp only [prefixProgram, prefixDelta, h, ite_true, programClauses,
          Std.Sat.CNF.relabel, List.map_nil]
      · simp only [prefixProgram, prefixDelta, h, ite_false, erased_state]
        exact state_numeric N pool []
  | cons q parent ih =>
      by_cases h : letters (q :: parent) ∈ cached
      · simp only [prefixProgram, prefixDelta, h, ite_true, programClauses,
          Std.Sat.CNF.relabel, List.map_nil]
      · simp only [prefixProgram, prefixDelta, h, ite_false, programClauses_append,
          Std.Sat.CNF.relabel_append, ih, erased_child]
        exact congrArg (fun tail => prefixDelta N pool cached parent ++ tail)
          (child_numeric N pool parent q)

private theorem erased_acceptance_rows (N : Nat) (rev : List (Fin 19))
    (slot : Fin 11) :
    programClauses ((List.finRange N).flatMap fun a => acceptanceRowProgram rev slot a) =
      acceptanceBody N rev slot := by
  simp only [programClauses_flatMap, acceptanceRowProgram, programClauses, acceptanceBody]

private theorem acceptance_numeric (N : Nat) (pool : PhysicalKey → Nat)
    (rev : List (Fin 19)) (slot : Fin 11) :
    Std.Sat.CNF.relabel pool (acceptanceBody N rev slot) =
      (List.finRange N).flatMap fun a =>
        [[(pool (.s (letters rev) a.val), false),
          (pool (.accept (letters rev) (nativeCenter slot)), false),
          (pool (.e a.val slot.val), true)],
         [(pool (.s (letters rev) a.val), false),
          (pool (.accept (letters rev) (nativeCenter slot)), true),
          (pool (.e a.val slot.val), false)]] := by
  simp only [acceptanceBody, Std.Sat.CNF.relabel, Std.Sat.CNF.Clause.relabel,
    List.map_flatMap, List.map_cons, List.map_nil]

private theorem erased_acceptance (N : Nat) (pool : PhysicalKey → Nat)
    (cachedPrefixes : List (List Nat)) (cachedWords : List (List Nat × Option Nat))
    (rev : List (Fin 19)) (slot : Fin 11) :
    Std.Sat.CNF.relabel pool
      (programClauses (acceptanceProgram N cachedPrefixes cachedWords rev slot)) =
      acceptanceDelta N pool cachedPrefixes cachedWords rev slot := by
  by_cases h : wordKey rev slot ∈ cachedWords
  · simp only [acceptanceProgram, acceptanceDelta, h, ite_true, programClauses,
      Std.Sat.CNF.relabel, List.map_nil]
  · simp only [acceptanceProgram, acceptanceDelta, h, ite_false,
      programClauses_append, programClauses, List.append_nil,
      erased_acceptance_rows, Std.Sat.CNF.relabel_append, erased_prefix]
    exact congrArg (fun tail => prefixDelta N pool cachedPrefixes rev ++ tail)
      (acceptance_numeric N pool rev slot)

/-- Exact positive/negative integer literals, clause order and literal order
for one complete bounded prefix-call capture. -/
theorem checked_prefix_capture (N : Nat) (pool : PhysicalKey → Nat)
    (cached : List (List Nat)) (rev : List (Fin 19))
    (observed : List CapturedEvent)
    (hcheck : checkCapture pool (prefixProgram N cached rev) observed = true) :
    (∀ row ∈ getterReturns observed, 0 < row.2 ∧ row.2 = pool row.1) ∧
    emittedClauses observed = signedCNF (prefixDelta N pool cached rev) := by
  have h := checked_capture_exact pool (prefixProgram N cached rev) observed hcheck
  rw [erased_prefix] at h
  exact h

/-- The complete acceptance-call capture includes the exact getter cadence
and one-hot reuse; a word-cache hit permits no getter or appended clause. -/
theorem checked_acceptance_capture (N : Nat) (pool : PhysicalKey → Nat)
    (cachedPrefixes : List (List Nat)) (cachedWords : List (List Nat × Option Nat))
    (rev : List (Fin 19)) (slot : Fin 11) (observed : List CapturedEvent)
    (hcheck : checkCapture pool
      (acceptanceProgram N cachedPrefixes cachedWords rev slot) observed = true) :
    (∀ row ∈ getterReturns observed, 0 < row.2 ∧ row.2 = pool row.1) ∧
    emittedClauses observed =
      signedCNF (acceptanceDelta N pool cachedPrefixes cachedWords rev slot) := by
  have h := checked_capture_exact pool
    (acceptanceProgram N cachedPrefixes cachedWords rev slot) observed hcheck
  rw [erased_acceptance] at h
  exact h

/-- The exact captured signed delta corresponds to the same numeric CNF already
proved to preserve the caller's fixed assignment. RequestAgreement is retained;
there is no replacement witness or assertion about the other encoder families. -/
theorem checked_acceptance_same_assignment {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop) (x : Nat → Nat → Fin N → Fin N → Prop)
    (pool : PhysicalKey → Nat) (label : Nat → Atom N)
    (cachedPrefixes : List (List Nat)) (cachedWords : List (List Nat × Option Nat))
    (rev : List (Fin 19)) (slot : Fin 11) (observed : List CapturedEvent)
    (hcheck : checkCapture pool
      (acceptanceProgram N cachedPrefixes cachedWords rev slot) observed = true)
    (hkeys : AcceptanceAgreement pool label rev slot)
    (old : Std.Sat.CNF Nat)
    (hold : Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label) old) :
    emittedClauses observed =
      signedCNF (acceptanceDelta N pool cachedPrefixes cachedWords rev slot) ∧
    Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label)
      (old ++ acceptanceDelta N pool cachedPrefixes cachedWords rev slot) := by
  exact ⟨(checked_acceptance_capture N pool cachedPrefixes cachedWords rev slot observed hcheck).2,
    acceptance_delta_preserves_same_assignment M rc x pool label
      cachedPrefixes cachedWords rev slot hkeys old hold⟩

#print axioms checked_prefix_capture
#print axioms checked_acceptance_capture
#print axioms checked_acceptance_same_assignment

end Agent104.DFASafety.NativeCNF.NativeLookupClauseCapture
