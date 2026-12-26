import P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeAcceptanceCacheTrace

/-!
Checked conversion of the saved Python canonical acceptance key.

The saved canon function keeps the left-to-right pair sequence and the
ordinary optional center. Its result is represented here by List Nat ×
Option Nat. Decoding checks the pair alphabet and center range, reverses the
typed pair list into Request's existing representation, and uses slot 0 for
None and slot c+1 for an ordinary center c.

The round trip proves that the exact raw key determines one Request. The
existing request_native_word theorem supplies the Word interpretation with
the center doubled exactly once. Cache hits and accept-ID receipts use the
ordinary raw key and the SAME supplied pool; they do not look up a doubled
center or select a replacement numeric assignment.

Actual Python types, tuple capture, dictionary and IDPool snapshots, allocator
preservation, non-acceptance lookups, RequestAgreement and complete signed-CNF
coverage remain external obligations. This is a source-only mathematical
conversion, not a Python interpreter or an observed execution.
-/
namespace Agent104.DFASafety.NativeCNF.NativeCanonicalCacheKey

open Agent107.FoldedDFA
open PrefixAcceptanceContinuation EdgeAcceptanceContinuation
open NativeEdgeAdmissionBridge NativeAcceptanceCacheTrace
open Agent104.DFASafety.NativeEncodingCompleteness.NativeSuccessorNormalization

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The ordinary-center tuple returned by the pinned Python canon function. -/
abbrev CanonicalKey := List Nat × Option Nat

private def decodeLetters : List Nat → Option (List (Fin 19))
  | [] => some []
  | p :: ps =>
      if hp : p < 19 then
        match decodeLetters ps with
        | none => none
        | some qs => some (⟨p, hp⟩ :: qs)
      else none

private def decodeSlot : Option Nat → Option (Fin 11)
  | none => some 0
  | some c => if hc : c < 10 then some ⟨c + 1, by omega⟩ else none

/-- No positivity or leading-digit condition is added to the key format.
Those are separate native edge-admission conditions. -/
def decodeCanonicalKey (key : CanonicalKey) : Option Request :=
  match decodeLetters key.1, decodeSlot key.2 with
  | some qs, some slot => some ⟨qs.reverse, slot⟩
  | _, _ => none

private theorem letters_append (xs ys : List (Fin 19)) :
    letters (xs ++ ys) = letters ys ++ letters xs := by
  induction xs with
  | nil => simp only [List.nil_append, letters, List.append_nil]
  | cons q qs ih =>
      simp only [List.cons_append, letters, ih, List.append_assoc]

private theorem letters_reverse (xs : List (Fin 19)) :
    letters xs.reverse = xs.map Fin.val := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
      rw [List.reverse_cons, letters_append]
      simp only [letters, ih, List.nil_append, List.map_cons,
        List.singleton_append]

private theorem letters_eq_reverse_map (xs : List (Fin 19)) :
    letters xs = xs.reverse.map Fin.val := by
  have h := letters_reverse xs.reverse
  simpa only [List.reverse_reverse] using h

private theorem decode_letters_encode (xs : List (Fin 19)) :
    decodeLetters (xs.map Fin.val) = some xs := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
      simp only [List.map_cons, decodeLetters, dif_pos q.isLt, ih] <;> rfl

private theorem decode_letters_sound (xs : List Nat) (qs : List (Fin 19))
    (h : decodeLetters xs = some qs) :
    qs.map Fin.val = xs := by
  revert qs
  induction xs with
  | nil =>
      intro qs h
      have hequal : ([] : List (Fin 19)) = qs := Option.some.inj h
      rw [← hequal]
      rfl
  | cons p ps ih =>
      intro qs h
      by_cases hp : p < 19
      · cases ht : decodeLetters ps with
        | none =>
            have hfalse : (none : Option (List (Fin 19))) = some qs := by
              simpa only [decodeLetters, dif_pos hp, ht] using h
            cases hfalse
        | some rest =>
            have hequal : (⟨p, hp⟩ :: rest : List (Fin 19)) = qs := by
              apply Option.some.inj
              simpa only [decodeLetters, dif_pos hp, ht] using h
            rw [← hequal]
            change p :: rest.map Fin.val = p :: ps
            rw [ih rest ht]
      · have hfalse : (none : Option (List (Fin 19))) = some qs := by
          simpa only [decodeLetters, dif_neg hp] using h
        cases hfalse

private theorem decode_slot_encode (slot : Fin 11) :
    decodeSlot (nativeCenter slot) = some slot := by
  rcases slot with ⟨value, hvalue⟩
  cases value with
  | zero => rfl
  | succ c =>
      have hc : c < 10 := by omega
      change decodeSlot (some c) = some ⟨c + 1, hvalue⟩
      simp only [decodeSlot, dif_pos hc]

private theorem decode_slot_sound (center : Option Nat) (slot : Fin 11)
    (h : decodeSlot center = some slot) :
    nativeCenter slot = center := by
  cases center with
  | none =>
      have hequal : (0 : Fin 11) = slot := Option.some.inj h
      rw [← hequal]
      rfl
  | some c =>
      by_cases hc : c < 10
      · have hequal : (⟨c + 1, by omega⟩ : Fin 11) = slot := by
          apply Option.some.inj
          simpa only [decodeSlot, dif_pos hc] using h
        rw [← hequal]
        rfl
      · have hfalse : (none : Option (Fin 11)) = some slot := by
          simpa only [decodeSlot, dif_neg hc] using h
        cases hfalse

private theorem decode_request_key (w : Request) :
    decodeCanonicalKey w.key = some w := by
  rcases w with ⟨rev, slot⟩
  simp only [decodeCanonicalKey, Request.key, wordKey,
    letters_eq_reverse_map, decode_letters_encode, decode_slot_encode,
    List.reverse_reverse]

private theorem decoded_key (key : CanonicalKey) (w : Request)
    (h : decodeCanonicalKey key = some w) :
    w.key = key := by
  rcases key with ⟨xs, center⟩
  cases hx : decodeLetters xs with
  | none =>
      have hfalse : (none : Option Request) = some w := by
        simpa only [decodeCanonicalKey, hx] using h
      cases hfalse
  | some qs =>
      cases hs : decodeSlot center with
      | none =>
          have hfalse : (none : Option Request) = some w := by
            simpa only [decodeCanonicalKey, hx, hs] using h
          cases hfalse
      | some slot =>
          have hequal : (⟨qs.reverse, slot⟩ : Request) = w := by
            apply Option.some.inj
            simpa only [decodeCanonicalKey, hx, hs] using h
          rw [← hequal]
          change (letters qs.reverse, nativeCenter slot) = (xs, center)
          rw [letters_reverse, decode_letters_sound xs qs hx,
            decode_slot_sound center slot hs]

/-- Exact partial inverse, including all typed requests. Consequently two
requests with the same raw canonical key are equal. -/
theorem decode_canonical_key_iff (key : CanonicalKey) (w : Request) :
    decodeCanonicalKey key = some w ↔ w.key = key := by
  constructor
  · exact decoded_key key w
  · intro hkey
    rw [← hkey]
    exact decode_request_key w

/-- The ordinary center is the pool/cache key; only the semantic Word doubles
it. The same supplied pool is evaluated at precisely that ordinary tuple. -/
theorem decoded_key_interpretation (key : CanonicalKey) (w : Request)
    (pool : PhysicalKey → Nat)
    (hdecode : decodeCanonicalKey key = some w) :
    (∀ other : Request, other.key = key → other = w) ∧
    requestNative w = NativeFold.mk key.1 key.2 ∧
    w.sample.word =
      Agent107.FoldedTransducer.Word.mk key.1 (key.2.map (fun c => 2 * c)) ∧
    acceptanceId pool w = pool (.accept key.1 key.2) := by
  have hkey := (decode_canonical_key_iff key w).mp hdecode
  have hnative : requestNative w = NativeFold.mk key.1 key.2 := by
    change NativeFold.mk w.key.1 w.key.2 = NativeFold.mk key.1 key.2
    rw [hkey]
  refine ⟨?_, hnative, ?_, ?_⟩
  · intro other hother
    have hdecoded := (decode_canonical_key_iff key other).mpr hother
    rw [hdecode] at hdecoded
    exact (Option.some.inj hdecoded).symm
  · rw [← request_native_word w, hnative]
    rfl
  · change pool (.accept w.key.1 w.key.2) = pool (.accept key.1 key.2)
    rw [hkey]

/-- Literal ordinary-key cache lookup, before any typed Request is chosen. -/
def canonicalReturnedId (cache : NumericCache) (key : CanonicalKey)
    (receipt : Option Nat) : Nat :=
  if key ∈ cache.words.map Prod.fst
  then lookupWordId cache.words key
  else receiptId receipt

/-- The observed acceptance receipt is checked at the same ordinary key. -/
def canonicalCallCheck (pool : PhysicalKey → Nat) (cache : NumericCache)
    (key : CanonicalKey) (receipt : Option Nat) : Bool :=
  if key ∈ cache.words.map Prod.fst then decide (receipt = none)
  else match receipt with
    | none => false
    | some value => decide (0 < value ∧ value = pool (.accept key.1 key.2))

/-- A decoded raw tuple and ordinary-key checks discharge the key-transport
premise of the existing cache-call theorem. Neither cache data, returned ID,
pool nor ordered CNF is replaced. This does not assert actual trace capture. -/
theorem checked_canonical_cache_call (N : Nat) (pool : PhysicalKey → Nat)
    (cache : NumericCache) (key : CanonicalKey) (w : Request)
    (receipt : Option Nat)
    (hdecode : decodeCanonicalKey key = some w)
    (hcache : cacheCheck pool cache = true)
    (hcall : canonicalCallCheck pool cache key receipt = true) :
    (0 < canonicalReturnedId cache key receipt ∧
      canonicalReturnedId cache key receipt = pool (.accept key.1 key.2)) ∧
    cacheCheck pool (callCacheAfter cache w receipt) = true ∧
    forgetValues (callCacheAfter cache w receipt) =
      acceptanceCacheAfter (forgetValues cache) w ∧
    numericCallDelta N pool cache w receipt =
      callDelta N pool (forgetValues cache) w := by
  have hkey := (decode_canonical_key_iff key w).mp hdecode
  have haccept : acceptanceId pool w = pool (.accept key.1 key.2) := by
    change pool (.accept w.key.1 w.key.2) = pool (.accept key.1 key.2)
    rw [hkey]
  have hreturn : returnedId cache w receipt =
      canonicalReturnedId cache key receipt := by
    simp only [returnedId, canonicalReturnedId, hkey]
  have hchecks : callCheck pool cache w receipt =
      canonicalCallCheck pool cache key receipt := by
    simp only [callCheck, canonicalCallCheck, hkey, haccept]
  have htyped : callCheck pool cache w receipt = true := by
    rw [hchecks]
    exact hcall
  obtain ⟨hvalue, hnext, hprojection, hdelta⟩ :=
    checked_acceptance_cache_call N pool cache w receipt hcache htyped
  refine ⟨?_, hnext, hprojection, hdelta⟩
  constructor
  · simpa only [hreturn] using hvalue.1
  · calc
      canonicalReturnedId cache key receipt = returnedId cache w receipt := hreturn.symm
      _ = acceptanceId pool w := hvalue.2
      _ = pool (.accept key.1 key.2) := haccept

#print axioms decode_canonical_key_iff
#print axioms decoded_key_interpretation
#print axioms checked_canonical_cache_call

end Agent104.DFASafety.NativeCNF.NativeCanonicalCacheKey
