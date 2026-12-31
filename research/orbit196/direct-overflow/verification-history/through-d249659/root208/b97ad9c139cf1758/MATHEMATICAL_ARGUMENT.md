# Finite recognizer for the original three-column guard

## Selected claim and precise scope

The new module is P196.OriginalForwardInvariant.ReadyPrefixRecognizer. It constructs an original Agent107.FoldedDFA.DFA with exactly 109744 states. The selected source is uncompiled. Its full audit contains all seven complete public theorem types and the concrete DFA type; the source, imported audit and full audit each request the same eight ordered axiom reports.

For every original Ready word w, readyPrefixDFA.accepts w is equivalent to the unchanged PrefixGuard w from FoldedPrefix4194. The machine accepts the exact seed and first successor and satisfies the original Closed predicate. Its stepWord closure explicitly retains Ready.

The equivalence is intentionally Ready-qualified. Arbitrary natural inputs are totalized by reducing the stored prefix symbols modulo 19, and later symbols are ignored after the first three pairs. The machine can therefore accept malformed words. It is not claimed to recognize Ready itself, or to equal PrefixGuard on all Word values. This qualification is sufficient for original Closed: its quantified source rows are arbitrary original Admissible rows, whose folded words are Ready by the unchanged Numeric theorem. There is no actual196, orbit-age or selected-ancestry premise.

## Concrete finite memory

The memory has four forms: no pair yet, one pair, two pairs, and at least three pairs. It retains the first three values as Fin 19, using zero padding for unused positions. The existing accepted Product.packState, leftState and rightState implement a four-valued tag and three base-19 slots. The memory DFA has 4 * 19^3 = 27436 states. The unchanged accepted exceptionDFA has four states, so their existing union construction has 4 * 27436 = 109744 states.

The source proves decode(encode(memory)) = memory for all four forms, transports the original DFA list run to the memory fold, and proves that a three-pair memory remains fixed under every later symbol. It then identifies the fold from the empty memory with the first three stored pairs. No powerset construction, finite NFA, large transition-table generation, or invariant-table evaluation is required.

## Exact short-word semantics

The final predicate reads the optional center without replacing it by a stored pair.

| Pair-list form | Center | Full coefficient prefix selected |
| --- | --- | --- |
| Empty | Either | Rejected: full width is zero or one |
| One pair a | None | Rejected: full width is two |
| One pair a | Some c | [a,c,a] |
| Two pairs a,b | None | [a,b,b] |
| Two pairs a,b | Some c | [a,b,c] |
| At least three pairs a,b,c | Either | [a,b,c] |

The Ready proof bounds the same first one, two or three columns by 18. Consequently their modulo-19 representation is exactly their original coefficient. The width-three, width-four and width-five cases are separate Lean branches. In particular, the first successor is not tested using a truncated stored-pair list: [15],some16 has full prefix [15,16,15]. Both literal entry words are supplied by the existing exact exception DFA instead.

Membership itself is always the existing Agent124.Forward.Mem on the unchanged Agent124.FwdW3.fset. The new recognizer contains no new membership lookup proof. The sole [6,13,13] lookup and original-step closure remain in the separately reviewed pending parent.

## Original closure and finite restriction

The proof of readyPrefixDFA_closed receives arbitrary L,q and original Admissible L q. It obtains Ready for that exact fold, applies the new Ready-qualified recognition equivalence, uses the parent's original universal closure on the same q, and applies the equivalence to the exact folded successor. The original Word, Admissible, Ready, nextColumns, nextWidth and stepWord are unchanged.

Given any original Closed/Safe seed-accepting M : DFA N, the existing intersection constructor gives B : DFA (N * 109744). Existing intersection_closed and intersection_safe preserve the original obligations, and the seed remains accepted. Every word accepted by B is accepted by M. On Ready words the exact language is accepts M intersect PrefixGuard. This is not a proof that the guard alone is Safe.

If M already accepts only Ready words, the final theorem removes the Ready qualifier from the language equivalence for B. It derives readiness from the SAME supplied M membership in the forward implication and from the unchanged PrefixGuard body in the reverse implication. This interface can be used after an existing all-Ready normal-form refinement without transferring actual-orbit-only facts to arbitrary accepted words.

## Prior-art reuse and authority

The original Guard5 FiniteNFA and ForwardRecognizer sources were read before construction. They provide finite forward-image semantics, not this Ready/full-prefix recognizer. The latest retrieved owner record keeps FiniteNFA quarantined after its imported-type driver rejection and ForwardRecognizer explicitly uninvoked. Neither is a dependency here.

The only added accepted providers beyond the folded-closure plan are the exact original Product and arithmetic Recognizer rows. Both rows are copied literally from the owner's original restoration records, with original source, object identity, source receipt, qualified receipt and imported-type scope. All 32 inherited provider rows are literal. There is one source-only pending supplier, FoldedPrefix4194, and one new target: 34 original providers, one pending supplier, 36 reachable nodes and 55 project edges.

The separately completed parent source/API peer is 2123e428e9608d36a8f6b9f31c96af8958ca5f52. Its source checks and original authority checks are reused, not reported as a review of this new target.

## Validation boundary

The author checks compare all public headers, complete audit types, ordered axiom requests, exact source imports, all provider rows, original receipt identities, minimal dependency reachability and concrete finite-memory fixtures. They do not execute Lean, a kernel certificate, an accepted-provider proof, an original orbit or an invariant closure. The new source remains SOURCE_ONLY_UNCOMPILED pending a distinct source/API review and actual native verification.
