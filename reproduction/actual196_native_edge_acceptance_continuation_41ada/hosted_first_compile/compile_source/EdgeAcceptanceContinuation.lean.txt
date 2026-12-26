import P196.FoldedDFAMonitor.NativeEncodingCompleteness.PrefixAcceptanceContinuation

/-!
Ordered closure-edge feedback after the retained Learner.acceptance operation.

A fresh add_edge marks the implication cache, obtains the source acceptance
identifier, then obtains the target acceptance identifier using the resulting
prefix and word caches.  Only then does it append [-accept(source), accept(target)].
This specification keeps that order and the duplicate-edge early return.

The caches are finite membership models of the original sets and dictionary.
Their list order is not claimed to be a Python insertion-order trace.  The
caller supplies one final pool and one label for every call.  The admitted edge
uses the existing folded step and Ready predicate; correspondence from the
Python successor_fold check to this admission remains a separate obligation.
No allocator execution, candidate, full current CNF, or P196 result is asserted.
-/
namespace Agent104.DFASafety.NativeCNF.EdgeAcceptanceContinuation

open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate PrefixAcceptanceContinuation

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

structure Request where
  reversedLetters : List (Fin 19)
  slot : Fin 11
  deriving DecidableEq, Repr

def Request.key (w : Request) : List Nat × Option Nat :=
  wordKey w.reversedLetters w.slot

def Request.sample (w : Request) : Sample :=
  requestedSample w.reversedLetters w.slot

structure Edge where
  source : Request
  target : Request
  deriving DecidableEq, Repr

def Edge.key (e : Edge) :
    (List Nat × Option Nat) × (List Nat × Option Nat) :=
  (e.source.key, e.target.key)

structure Cache where
  prefixes : List (List Nat)
  words : List (List Nat × Option Nat)
  implications : List ((List Nat × Option Nat) × (List Nat × Option Nat))
  deriving DecidableEq, Repr

/-- The recursive parent is visited before insertion of the child.
A cached child returns without visiting any parent. -/
def prefixCacheAfter (cached : List (List Nat)) :
    List (Fin 19) → List (List Nat)
  | [] => if [] ∈ cached then cached else [] :: cached
  | q :: parent =>
      if letters (q :: parent) ∈ cached then cached
      else letters (q :: parent) :: prefixCacheAfter cached parent

/-- A word-cache hit leaves both caches untouched.  A miss inserts the exact
requested word after the prefix operation.  No numeric identifier is allocated. -/
def acceptanceCacheAfter (cache : Cache) (w : Request) : Cache :=
  if w.key ∈ cache.words then cache
  else { cache with
    prefixes := prefixCacheAfter cache.prefixes w.reversedLetters
    words := w.key :: cache.words }

def markEdge (cache : Cache) (e : Edge) : Cache :=
  { cache with implications := e.key :: cache.implications }

def targetCache (cache : Cache) (e : Edge) : Cache :=
  acceptanceCacheAfter (markEdge cache e) e.source

def edgeCacheAfter (cache : Cache) (e : Edge) : Cache :=
  if e.key ∈ cache.implications then cache
  else acceptanceCacheAfter (targetCache cache e) e.target

def acceptanceId (pool : PhysicalKey → Nat) (w : Request) : Nat :=
  pool (.accept (letters w.reversedLetters) (nativeCenter w.slot))

def RequestAgreement {N : Nat} (pool : PhysicalKey → Nat)
    (label : Nat → Atom N) (w : Request) : Prop :=
  AcceptanceAgreement pool label w.reversedLetters w.slot

def callDelta (N : Nat) (pool : PhysicalKey → Nat)
    (cache : Cache) (w : Request) : Std.Sat.CNF Nat :=
  acceptanceDelta N pool cache.prefixes cache.words w.reversedLetters w.slot

def callRules (N : Nat) (cache : Cache) (w : Request) : List (Rule N) :=
  acceptanceRules N cache.prefixes cache.words w.reversedLetters w.slot

def edgeDelta (N : Nat) (pool : PhysicalKey → Nat)
    (cache : Cache) (e : Edge) : Std.Sat.CNF Nat :=
  if e.key ∈ cache.implications then []
  else
    (callDelta N pool (markEdge cache e) e.source ++
      callDelta N pool (targetCache cache e) e.target) ++
    [[(acceptanceId pool e.source, false), (acceptanceId pool e.target, true)]]

def edgeRules (N : Nat) (cache : Cache) (e : Edge) : List (Rule N) :=
  if e.key ∈ cache.implications then []
  else
    (callRules N (markEdge cache e) e.source ++
      callRules N (targetCache cache e) e.target) ++
    [.implication e.source.sample e.target.sample]

/-- The existing folded semantic admission.  Duplicate edges need no new
admission because their entire delta is empty.  This is not a claim that the
Python guard has already been proved equivalent to this Boolean predicate. -/
def checkEdge (cache : Cache) (e : Edge) : Bool :=
  if e.key ∈ cache.implications then true
  else decide (Ready e.source.sample.word) &&
    decide (stepWord e.source.sample.word = e.target.sample.word)

def traceDelta (N : Nat) (pool : PhysicalKey → Nat)
    (cache : Cache) : List Edge → Std.Sat.CNF Nat
  | [] => []
  | e :: es =>
      edgeDelta N pool cache e ++ traceDelta N pool (edgeCacheAfter cache e) es

def checkTrace (cache : Cache) : List Edge → Bool
  | [] => true
  | e :: es => checkEdge cache e && checkTrace (edgeCacheAfter cache e) es

/-- The second acceptance call observes the first call's word-cache insertion.
In particular, an identical target does not re-emit the source equivalence. -/
theorem acceptance_cache_reuse (N : Nat) (pool : PhysicalKey → Nat)
    (cache : Cache) (w : Request) :
    callDelta N pool (acceptanceCacheAfter cache w) w = [] := by
  have hm : w.key ∈ (acceptanceCacheAfter cache w).words := by
    by_cases h : w.key ∈ cache.words
    · simp only [acceptanceCacheAfter, h, ite_true]
    · change w.key ∈
        (if w.key ∈ cache.words then cache else
          { cache with
            prefixes := prefixCacheAfter cache.prefixes w.reversedLetters
            words := w.key :: cache.words }).words
      rw [if_neg h]
      exact List.mem_cons_self
  change wordKey w.reversedLetters w.slot ∈
    (acceptanceCacheAfter cache w).words at hm
  simp only [callDelta, acceptanceDelta, hm, ite_true]

private theorem call_relabel {N : Nat} (pool : PhysicalKey → Nat)
    (label : Nat → Atom N) (cache : Cache) (w : Request)
    (h : RequestAgreement pool label w) :
    (callDelta N pool cache w).relabel label =
      (callRules N cache w).map Rule.clause :=
  acceptance_delta_relabel pool label cache.prefixes cache.words
    w.reversedLetters w.slot h

private theorem edge_literal_relabel {N : Nat} (pool : PhysicalKey → Nat)
    (label : Nat → Atom N) (e : Edge)
    (hs : RequestAgreement pool label e.source)
    (ht : RequestAgreement pool label e.target) :
    Std.Sat.CNF.relabel label
      ([[ (acceptanceId pool e.source, false),
          (acceptanceId pool e.target, true) ]] : Std.Sat.CNF Nat) =
      [(.implication e.source.sample e.target.sample : Rule N)].map Rule.clause := by
  have hsource : label (acceptanceId pool e.source) =
      Atom.accept e.source.sample := hs.acceptance
  have htarget : label (acceptanceId pool e.target) =
      Atom.accept e.target.sample := ht.acceptance
  simp only [Std.Sat.CNF.relabel, Std.Sat.CNF.Clause.relabel,
    List.map_cons, List.map_nil, Rule.clause, hsource, htarget]

/-- Exact ordered coverage of the full edge delta: both acceptance operations,
with the target using the updated cache, then the single implication clause. -/
theorem edge_delta_relabel {N : Nat} (pool : PhysicalKey → Nat)
    (label : Nat → Atom N) (cache : Cache) (e : Edge)
    (hs : RequestAgreement pool label e.source)
    (ht : RequestAgreement pool label e.target) :
    (edgeDelta N pool cache e).relabel label =
      (edgeRules N cache e).map Rule.clause := by
  by_cases h : e.key ∈ cache.implications
  · simp only [edgeDelta, edgeRules, h, ite_true,
      Std.Sat.CNF.relabel, List.map_nil]
  · simp only [edgeDelta, edgeRules, h, ite_false,
      Std.Sat.CNF.relabel_append, List.map_append]
    rw [call_relabel pool label (markEdge cache e) e.source hs,
      call_relabel pool label (targetCache cache e) e.target ht,
      edge_literal_relabel pool label e hs ht]

private theorem sat_append (assignment : Nat → Bool)
    (left right : Std.Sat.CNF Nat)
    (hl : Std.Sat.CNF.Sat assignment left)
    (hr : Std.Sat.CNF.Sat assignment right) :
    Std.Sat.CNF.Sat assignment (left ++ right) := by
  change Std.Sat.CNF.eval assignment left = true at hl
  change Std.Sat.CNF.eval assignment right = true at hr
  change Std.Sat.CNF.eval assignment (left ++ right) = true
  rw [Std.Sat.CNF.eval_append, hl, hr]
  rfl

private theorem call_preserves {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop)
    (pool : PhysicalKey → Nat) (label : Nat → Atom N)
    (cache : Cache) (w : Request) (h : RequestAgreement pool label w)
    (old : Std.Sat.CNF Nat)
    (hold : Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label) old) :
    Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label)
      (old ++ callDelta N pool cache w) :=
  acceptance_delta_preserves_same_assignment M rc x pool label
    cache.prefixes cache.words w.reversedLetters w.slot h old hold

private theorem implication_same_assignment {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop)
    (pool : PhysicalKey → Nat) (label : Nat → Atom N) (e : Edge)
    (hs : RequestAgreement pool label e.source)
    (ht : RequestAgreement pool label e.target)
    (hedge : M.accepts e.source.sample.word → M.accepts e.target.sample.word) :
    Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label)
      [[(acceptanceId pool e.source, false), (acceptanceId pool e.target, true)]] := by
  have hh : Holds M rc x (.implication e.source.sample e.target.sample : Rule N).clause :=
    accept_implication M rc x e.source.sample e.target.sample hedge
  have htyped : Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x))
      ([.implication e.source.sample e.target.sample].map (Rule.clause (N := N))) := by
    apply cnfHolds_sat
    intro c hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    have heq : r = .implication e.source.sample e.target.sample :=
      List.mem_singleton.mp hr
    rw [heq]
    exact hh
  change Std.Sat.CNF.eval (truthAssignment (Meaning M rc x) ∘ label)
    [[(acceptanceId pool e.source, false), (acceptanceId pool e.target, true)]] = true
  rw [← Std.Sat.CNF.eval_relabel label (truthAssignment (Meaning M rc x))
    [[(acceptanceId pool e.source, false), (acceptanceId pool e.target, true)]],
    edge_literal_relabel pool label e hs ht]
  exact htyped

/-- A checked closure edge preserves the SAME old assignment.  The implication
fact is derived from original Closed M, rather than supplied as a separate
FactsSound field.  No safety premise or replacement Rc witness is needed. -/
theorem checked_edge_preserves_same_assignment {N : Nat} (M : DFA N)
    (hc : Closed M)
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop)
    (pool : PhysicalKey → Nat) (label : Nat → Atom N)
    (cache : Cache) (e : Edge)
    (hcheck : checkEdge cache e = true)
    (hs : RequestAgreement pool label e.source)
    (ht : RequestAgreement pool label e.target)
    (old : Std.Sat.CNF Nat)
    (hold : Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label) old) :
    Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label)
      (old ++ edgeDelta N pool cache e) := by
  by_cases hcached : e.key ∈ cache.implications
  · simpa only [edgeDelta, hcached, ite_true, List.append_nil] using hold
  · have hparts : Ready e.source.sample.word ∧
        stepWord e.source.sample.word = e.target.sample.word := by
      have hb := hcheck
      simp only [checkEdge, hcached, ite_false, Bool.and_eq_true] at hb
      exact ⟨of_decide_eq_true hb.1, of_decide_eq_true hb.2⟩
    have hedge : M.accepts e.source.sample.word → M.accepts e.target.sample.word := by
      intro ha
      rw [← hparts.2]
      exact ready_step_accepted M hc hparts.1 ha
    have hsource := call_preserves M rc x pool label
      (markEdge cache e) e.source hs old hold
    have htarget := call_preserves M rc x pool label
      (targetCache cache e) e.target ht
      (old ++ callDelta N pool (markEdge cache e) e.source) hsource
    have hlast := implication_same_assignment M rc x pool label e hs ht hedge
    have hfull := sat_append (truthAssignment (Meaning M rc x) ∘ label)
      ((old ++ callDelta N pool (markEdge cache e) e.source) ++
        callDelta N pool (targetCache cache e) e.target)
      [[(acceptanceId pool e.source, false), (acceptanceId pool e.target, true)]]
      htarget hlast
    simpa only [edgeDelta, hcached, ite_false, List.append_assoc] using hfull

/-- A finite ordered sequence keeps every old clause under one final pool,
label, DFA, Rc and x interpretation.  Each later edge sees all earlier cache
updates.  This theorem neither chooses a new SAT assignment nor executes
the native learner or checks a saved candidate. -/
theorem checked_edge_trace_preserves_same_assignment {N : Nat} (M : DFA N)
    (hc : Closed M)
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop)
    (pool : PhysicalKey → Nat) (label : Nat → Atom N)
    (cache : Cache) (events : List Edge)
    (hcheck : checkTrace cache events = true)
    (hkeys : ∀ e ∈ events,
      RequestAgreement pool label e.source ∧ RequestAgreement pool label e.target)
    (old : Std.Sat.CNF Nat)
    (hold : Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label) old) :
    Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label)
      (old ++ traceDelta N pool cache events) := by
  induction events generalizing cache old with
  | nil =>
      simpa only [traceDelta, List.append_nil] using hold
  | cons e es ih =>
      have hparts : checkEdge cache e = true ∧
          checkTrace (edgeCacheAfter cache e) es = true := by
        simpa only [checkTrace, Bool.and_eq_true] using hcheck
      have he := hkeys e List.mem_cons_self
      have htailkeys : ∀ f ∈ es,
          RequestAgreement pool label f.source ∧
          RequestAgreement pool label f.target := by
        intro f hf
        exact hkeys f (List.mem_cons_of_mem e hf)
      have hhead := checked_edge_preserves_same_assignment M hc rc x pool label
        cache e hparts.1 he.1 he.2 old hold
      have htail := ih (cache := edgeCacheAfter cache e)
        (old := old ++ edgeDelta N pool cache e) hparts.2 htailkeys hhead
      simpa only [traceDelta, List.append_assoc] using htail

#print axioms acceptance_cache_reuse
#print axioms edge_delta_relabel
#print axioms checked_edge_preserves_same_assignment
#print axioms checked_edge_trace_preserves_same_assignment

end Agent104.DFASafety.NativeCNF.EdgeAcceptanceContinuation
