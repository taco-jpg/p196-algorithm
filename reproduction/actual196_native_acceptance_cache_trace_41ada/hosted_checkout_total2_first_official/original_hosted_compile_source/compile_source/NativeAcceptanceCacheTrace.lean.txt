import P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeEdgeAdmissionBridge

/-!
Checked numeric word-cache returns for the saved acceptance/add_edge operations.

The existing edge specification remembers only word-cache membership. The
Python dictionary returns an integer on a hit; on a miss it records the result
of self.v('accept', w). This module checks those stored integers and supplied
miss-time lookup receipts against ONE supplied final pool. It does not allocate
a fresh identifier, select a new pool, or select a new Boolean assignment.

The numeric miss clauses below use the receipt's integer independently of the
pool's acceptance lookup. Equality with the earlier ordered delta is proved
from the finite checks. Source acceptance runs before target acceptance, and
the target observes the updated numeric cache. Duplicate edges make no calls.

This is a finite successful-call specification, not a verified Python
interpreter or an assertion that a current trace has been captured. The caller
must still bind the actual canonical request tuples, original dictionary and
pool, and observed lookup receipts. Prefix/state/transition/terminal lookups
use the same final pool; their actual allocation trace and RequestAgreement
remain separate obligations. Cache lists model membership and lookup values,
not Python dictionary insertion order. No full encoder or P196 claim is made.
-/
namespace Agent104.DFASafety.NativeCNF.NativeAcceptanceCacheTrace

open Agent107.FoldedDFA
open FinitePrefixCertificate PrefixAcceptanceContinuation EdgeAcceptanceContinuation
open NativeEdgeAdmissionBridge

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev WordKey := List Nat × Option Nat

structure NumericCache where
  prefixes : List (List Nat)
  words : List (WordKey × Nat)
  implications : List (WordKey × WordKey)
  deriving DecidableEq, Repr

/-- Forget values only; the original finite cache model is otherwise unchanged. -/
def forgetValues (cache : NumericCache) : Cache :=
  ⟨cache.prefixes, cache.words.map Prod.fst, cache.implications⟩

def lookupWordId : List (WordKey × Nat) → WordKey → Nat
  | [], _key => 0
  | row :: rest, key =>
      if row.1 = key then row.2 else lookupWordId rest key

/-- Every retained cached value must be positive and agree with this same pool.
Repeated equal-key rows can only pass with the same value; dictionary uniqueness
is not needed for the return-value theorem. -/
def wordCacheCheck (pool : PhysicalKey → Nat)
    (words : List (WordKey × Nat)) : Bool :=
  words.all fun row =>
    decide (0 < row.2 ∧ row.2 = pool (.accept row.1.1 row.1.2))

def cacheCheck (pool : PhysicalKey → Nat) (cache : NumericCache) : Bool :=
  wordCacheCheck pool cache.words

/-- None records absence of an acceptance-ID lookup; some records its actual
returned integer. This need not be a newly allocated ID: IDPool may reuse it. -/
def receiptId : Option Nat → Nat
  | none => 0
  | some value => value

def returnedId (cache : NumericCache) (w : Request)
    (receipt : Option Nat) : Nat :=
  if w.key ∈ cache.words.map Prod.fst
  then lookupWordId cache.words w.key
  else receiptId receipt

/-- A cache hit must have no acceptance-ID lookup. A miss must carry a positive
lookup receipt equal to the final pool's exact ('accept', canonical-word) key. -/
def callCheck (pool : PhysicalKey → Nat) (cache : NumericCache)
    (w : Request) (receipt : Option Nat) : Bool :=
  if w.key ∈ cache.words.map Prod.fst then decide (receipt = none)
  else match receipt with
    | none => false
    | some value => decide (0 < value ∧ value = acceptanceId pool w)

def callCacheAfter (cache : NumericCache) (w : Request)
    (receipt : Option Nat) : NumericCache :=
  if w.key ∈ cache.words.map Prod.fst then cache
  else { cache with
    prefixes := prefixCacheAfter cache.prefixes w.reversedLetters
    words := (w.key, returnedId cache w receipt) :: cache.words }

/-- Literal per-state forward/backward order. The acceptance ID is the numeric
return from the cache/receipt, not the pool lookup used in the old definition. -/
def rowsWithId (N : Nat) (pool : PhysicalKey → Nat)
    (w : Request) (value : Nat) : Std.Sat.CNF Nat :=
  (List.finRange N).flatMap fun a =>
    [[(pool (.s (letters w.reversedLetters) a.val), false),
      (value, false), (pool (.e a.val w.slot.val), true)],
     [(pool (.s (letters w.reversedLetters) a.val), false),
      (value, true), (pool (.e a.val w.slot.val), false)]]

def numericCallDelta (N : Nat) (pool : PhysicalKey → Nat)
    (cache : NumericCache) (w : Request)
    (receipt : Option Nat) : Std.Sat.CNF Nat :=
  if w.key ∈ cache.words.map Prod.fst then []
  else prefixDelta N pool cache.prefixes w.reversedLetters ++
    rowsWithId N pool w (returnedId cache w receipt)

private theorem checked_word_lookup (pool : PhysicalKey → Nat)
    (words : List (WordKey × Nat)) (key : WordKey)
    (hcheck : wordCacheCheck pool words = true)
    (hmember : key ∈ words.map Prod.fst) :
    0 < lookupWordId words key ∧
      lookupWordId words key = pool (.accept key.1 key.2) := by
  revert hcheck hmember
  induction words with
  | nil =>
      intro _hcheck hmember
      cases hmember
  | cons row rest ih =>
      intro hcheck hmember
      have hparts :
          decide (0 < row.2 ∧ row.2 = pool (.accept row.1.1 row.1.2)) = true ∧
            wordCacheCheck pool rest = true := by
        simpa only [wordCacheCheck, List.all_cons, Bool.and_eq_true] using hcheck
      have hrow : 0 < row.2 ∧ row.2 = pool (.accept row.1.1 row.1.2) :=
        of_decide_eq_true hparts.1
      by_cases hequal : row.1 = key
      · simpa only [lookupWordId, if_pos hequal, hequal] using hrow
      · have htail : key ∈ rest.map Prod.fst := by
          have hm : key = row.1 ∨ key ∈ rest.map Prod.fst := by
            simpa only [List.map_cons, List.mem_cons] using hmember
          rcases hm with hhead | hrest
          · exact False.elim (hequal hhead.symm)
          · exact hrest
        simpa only [lookupWordId, if_neg hequal] using ih hparts.2 htail

private theorem checked_return_id (pool : PhysicalKey → Nat)
    (cache : NumericCache) (w : Request) (receipt : Option Nat)
    (hcache : cacheCheck pool cache = true)
    (hcall : callCheck pool cache w receipt = true) :
    0 < returnedId cache w receipt ∧
      returnedId cache w receipt = acceptanceId pool w := by
  by_cases hcached : w.key ∈ cache.words.map Prod.fst
  · have h := checked_word_lookup pool cache.words w.key hcache hcached
    simp only [returnedId, if_pos hcached]
    exact h
  · cases receipt with
    | none =>
        have hfalse : (false : Bool) = true := by
          simpa only [callCheck, if_neg hcached] using hcall
        cases hfalse
    | some value =>
        have h : 0 < value ∧ value = acceptanceId pool w := by
          apply of_decide_eq_true
          simpa only [callCheck, if_neg hcached] using hcall
        simpa only [returnedId, if_neg hcached, receiptId] using h

private theorem call_cache_projection (cache : NumericCache)
    (w : Request) (receipt : Option Nat) :
    forgetValues (callCacheAfter cache w receipt) =
      acceptanceCacheAfter (forgetValues cache) w := by
  by_cases hcached : w.key ∈ cache.words.map Prod.fst
  · simp only [callCacheAfter, forgetValues, acceptanceCacheAfter,
      hcached, ite_true]
  · simp only [callCacheAfter, forgetValues, acceptanceCacheAfter,
      hcached, ite_false, List.map_cons]

private theorem checked_cache_after_call (pool : PhysicalKey → Nat)
    (cache : NumericCache) (w : Request) (receipt : Option Nat)
    (hcache : cacheCheck pool cache = true)
    (hcall : callCheck pool cache w receipt = true) :
    cacheCheck pool (callCacheAfter cache w receipt) = true := by
  by_cases hcached : w.key ∈ cache.words.map Prod.fst
  · simpa only [callCacheAfter, if_pos hcached] using hcache
  · have hvalue := checked_return_id pool cache w receipt hcache hcall
    have hrow :
        decide (0 < returnedId cache w receipt ∧
          returnedId cache w receipt = pool (.accept w.key.1 w.key.2)) = true := by
      apply decide_eq_true
      simpa only [acceptanceId, Request.key, wordKey] using hvalue
    simpa only [cacheCheck, callCacheAfter, if_neg hcached, wordCacheCheck,
      List.all_cons, Bool.and_eq_true] using And.intro hrow hcache

private theorem checked_call_delta (N : Nat) (pool : PhysicalKey → Nat)
    (cache : NumericCache) (w : Request) (receipt : Option Nat)
    (hcache : cacheCheck pool cache = true)
    (hcall : callCheck pool cache w receipt = true) :
    numericCallDelta N pool cache w receipt =
      callDelta N pool (forgetValues cache) w := by
  change
    (if w.key ∈ cache.words.map Prod.fst then [] else
      prefixDelta N pool cache.prefixes w.reversedLetters ++
        rowsWithId N pool w (returnedId cache w receipt)) =
    (if w.key ∈ cache.words.map Prod.fst then [] else
      prefixDelta N pool cache.prefixes w.reversedLetters ++
        rowsWithId N pool w (acceptanceId pool w))
  by_cases hcached : w.key ∈ cache.words.map Prod.fst
  · simp only [if_pos hcached]
  · have hvalue := (checked_return_id pool cache w receipt hcache hcall).2
    simp only [if_neg hcached, hvalue]

/-- The finite cache check and one lookup receipt derive the stored return,
the abstract cache transition, and the exact original ordered numeric delta. -/
theorem checked_acceptance_cache_call (N : Nat) (pool : PhysicalKey → Nat)
    (cache : NumericCache) (w : Request) (receipt : Option Nat)
    (hcache : cacheCheck pool cache = true)
    (hcall : callCheck pool cache w receipt = true) :
    (0 < returnedId cache w receipt ∧
      returnedId cache w receipt = acceptanceId pool w) ∧
    cacheCheck pool (callCacheAfter cache w receipt) = true ∧
    forgetValues (callCacheAfter cache w receipt) =
      acceptanceCacheAfter (forgetValues cache) w ∧
    numericCallDelta N pool cache w receipt =
      callDelta N pool (forgetValues cache) w :=
  ⟨checked_return_id pool cache w receipt hcache hcall,
   checked_cache_after_call pool cache w receipt hcache hcall,
   call_cache_projection cache w receipt,
   checked_call_delta N pool cache w receipt hcache hcall⟩

/-- There are at most two acceptance-ID reads. Both must be absent for a
duplicate edge; each cache hit likewise requires an absent read. -/
structure Event where
  edge : Edge
  sourceLookup : Option Nat
  targetLookup : Option Nat
  deriving DecidableEq, Repr

def markedCache (cache : NumericCache) (e : Edge) : NumericCache :=
  { cache with implications := e.key :: cache.implications }

def targetNumericCache (cache : NumericCache) (event : Event) : NumericCache :=
  callCacheAfter (markedCache cache event.edge)
    event.edge.source event.sourceLookup

def numericEdgeCacheAfter (cache : NumericCache) (event : Event) : NumericCache :=
  if event.edge.key ∈ cache.implications then cache
  else callCacheAfter (targetNumericCache cache event)
    event.edge.target event.targetLookup

def edgeReceiptCheck (pool : PhysicalKey → Nat)
    (cache : NumericCache) (event : Event) : Bool :=
  if event.edge.key ∈ cache.implications
  then decide (event.sourceLookup = none ∧ event.targetLookup = none)
  else callCheck pool (markedCache cache event.edge)
      event.edge.source event.sourceLookup &&
    callCheck pool (targetNumericCache cache event)
      event.edge.target event.targetLookup

def numericEdgeDelta (N : Nat) (pool : PhysicalKey → Nat)
    (cache : NumericCache) (event : Event) : Std.Sat.CNF Nat :=
  if event.edge.key ∈ cache.implications then []
  else
    (numericCallDelta N pool (markedCache cache event.edge)
      event.edge.source event.sourceLookup ++
     numericCallDelta N pool (targetNumericCache cache event)
      event.edge.target event.targetLookup) ++
    [[(returnedId (markedCache cache event.edge)
        event.edge.source event.sourceLookup, false),
      (returnedId (targetNumericCache cache event)
        event.edge.target event.targetLookup, true)]]

private theorem target_cache_projection (cache : NumericCache) (event : Event) :
    forgetValues (targetNumericCache cache event) =
      targetCache (forgetValues cache) event.edge := by
  exact call_cache_projection (markedCache cache event.edge)
    event.edge.source event.sourceLookup

/-- Cached numeric IDs, including a target just inserted by the source call,
give the exact existing edge delta. No return-ID equality is a theorem premise. -/
theorem checked_edge_cache_call (N : Nat) (pool : PhysicalKey → Nat)
    (cache : NumericCache) (event : Event)
    (hcache : cacheCheck pool cache = true)
    (hreceipts : edgeReceiptCheck pool cache event = true) :
    cacheCheck pool (numericEdgeCacheAfter cache event) = true ∧
    forgetValues (numericEdgeCacheAfter cache event) =
      edgeCacheAfter (forgetValues cache) event.edge ∧
    numericEdgeDelta N pool cache event =
      edgeDelta N pool (forgetValues cache) event.edge := by
  by_cases hcached : event.edge.key ∈ cache.implications
  · have habstract : event.edge.key ∈ (forgetValues cache).implications := hcached
    refine ⟨?_, ?_, ?_⟩
    · simpa only [numericEdgeCacheAfter, if_pos hcached] using hcache
    · simp only [numericEdgeCacheAfter, edgeCacheAfter,
        hcached, habstract, ite_true]
    · simp only [numericEdgeDelta, edgeDelta, hcached, habstract, ite_true]
  · have habstract : ¬ event.edge.key ∈ (forgetValues cache).implications := hcached
    have hparts :
        callCheck pool (markedCache cache event.edge)
          event.edge.source event.sourceLookup = true ∧
        callCheck pool (targetNumericCache cache event)
          event.edge.target event.targetLookup = true := by
      simpa only [edgeReceiptCheck, if_neg hcached, Bool.and_eq_true] using hreceipts
    have hmarked : cacheCheck pool (markedCache cache event.edge) = true := hcache
    obtain ⟨hsourceId, hsourceCache, _hsourceProjection, hsourceDelta⟩ :=
      checked_acceptance_cache_call N pool (markedCache cache event.edge)
        event.edge.source event.sourceLookup hmarked hparts.1
    have htargetCache : cacheCheck pool (targetNumericCache cache event) = true :=
      hsourceCache
    obtain ⟨htargetId, htargetChecked, htargetProjection, htargetDelta⟩ :=
      checked_acceptance_cache_call N pool (targetNumericCache cache event)
        event.edge.target event.targetLookup htargetCache hparts.2
    have hprojection := target_cache_projection cache event
    refine ⟨?_, ?_, ?_⟩
    · simpa only [numericEdgeCacheAfter, if_neg hcached] using htargetChecked
    · simp only [numericEdgeCacheAfter, edgeCacheAfter,
        hcached, habstract, ite_false]
      rw [htargetProjection, hprojection]
    · simp only [numericEdgeDelta, edgeDelta, hcached, habstract, ite_false]
      rw [hsourceDelta, htargetDelta, hsourceId.2, htargetId.2]
      have hmarkedProjection :
          forgetValues (markedCache cache event.edge) =
            markEdge (forgetValues cache) event.edge := rfl
      simp only [hprojection, hmarkedProjection]

def numericTraceDelta (N : Nat) (pool : PhysicalKey → Nat)
    (cache : NumericCache) : List Event → Std.Sat.CNF Nat
  | [] => []
  | event :: rest =>
      numericEdgeDelta N pool cache event ++
        numericTraceDelta N pool (numericEdgeCacheAfter cache event) rest

def finalNumericCache (cache : NumericCache) : List Event → NumericCache
  | [] => cache
  | event :: rest => finalNumericCache (numericEdgeCacheAfter cache event) rest

/-- Native arithmetic admission and finite ID receipts are distinct checks.
Neither a successful native guard nor an injective abstract ID map alone
establishes that the cached integers are the supplied pool's integers. -/
def checkReceiptedTrace (pool : PhysicalKey → Nat)
    (cache : NumericCache) : List Event → Bool
  | [] => true
  | event :: rest =>
      checkNativeEdge (forgetValues cache) event.edge &&
        (edgeReceiptCheck pool cache event &&
          checkReceiptedTrace pool (numericEdgeCacheAfter cache event) rest)

/-- Exact finite trace refinement, with coherent final cached values. -/
theorem checked_cache_trace_exact (N : Nat) (pool : PhysicalKey → Nat)
    (cache : NumericCache) (events : List Event)
    (hcache : cacheCheck pool cache = true)
    (hcheck : checkReceiptedTrace pool cache events = true) :
    numericTraceDelta N pool cache events =
      traceDelta N pool (forgetValues cache) (events.map Event.edge) ∧
    checkNativeTrace (forgetValues cache) (events.map Event.edge) = true ∧
    cacheCheck pool (finalNumericCache cache events) = true := by
  induction events generalizing cache with
  | nil =>
      exact ⟨rfl, rfl, hcache⟩
  | cons event rest ih =>
      have hparts :
          checkNativeEdge (forgetValues cache) event.edge = true ∧
          edgeReceiptCheck pool cache event = true ∧
          checkReceiptedTrace pool (numericEdgeCacheAfter cache event) rest = true := by
        simpa only [checkReceiptedTrace, Bool.and_eq_true] using hcheck
      obtain ⟨hnext, hprojection, hdelta⟩ :=
        checked_edge_cache_call N pool cache event hcache hparts.2.1
      obtain ⟨htailDelta, htailNative, htailCache⟩ :=
        ih (cache := numericEdgeCacheAfter cache event) hnext hparts.2.2
      refine ⟨?_, ?_, htailCache⟩
      · simp only [numericTraceDelta, List.map_cons, traceDelta]
        rw [hdelta, htailDelta, hprojection]
      · simp only [List.map_cons, checkNativeTrace, Bool.and_eq_true]
        exact ⟨hparts.1, by simpa only [hprojection] using htailNative⟩

/-- One supplied M, rc, x, pool and label interprets old clauses and every new
receipt-backed numeric edge clause. No CutSupport for an overmarked Rc, fresh
witness, replacement pool, or new assignment is introduced. Actual capture of
the successful Python trace and the remaining key agreements stay explicit. -/
theorem checked_cache_trace_preserves_same_assignment {N : Nat} (M : DFA N)
    (hc : Closed M)
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop)
    (pool : PhysicalKey → Nat) (label : Nat → Atom N)
    (cache : NumericCache) (events : List Event)
    (hcache : cacheCheck pool cache = true)
    (hcheck : checkReceiptedTrace pool cache events = true)
    (hkeys : ∀ event ∈ events,
      RequestAgreement pool label event.edge.source ∧
        RequestAgreement pool label event.edge.target)
    (old : Std.Sat.CNF Nat)
    (hold : Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label) old) :
    Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label)
      (old ++ numericTraceDelta N pool cache events) := by
  obtain ⟨hdelta, hnative, _hfinal⟩ :=
    checked_cache_trace_exact N pool cache events hcache hcheck
  have hmapKeys : ∀ e ∈ events.map Event.edge,
      RequestAgreement pool label e.source ∧ RequestAgreement pool label e.target := by
    intro e he
    obtain ⟨event, hmember, hequal⟩ := List.mem_map.mp he
    rw [← hequal]
    exact hkeys event hmember
  rw [hdelta]
  exact checked_native_trace_preserves_same_assignment M hc rc x pool label
    (forgetValues cache) (events.map Event.edge) hnative hmapKeys old hold

#print axioms checked_acceptance_cache_call
#print axioms checked_edge_cache_call
#print axioms checked_cache_trace_exact
#print axioms checked_cache_trace_preserves_same_assignment

end Agent104.DFASafety.NativeCNF.NativeAcceptanceCacheTrace
