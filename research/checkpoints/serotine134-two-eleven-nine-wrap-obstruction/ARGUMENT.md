# Standalone TwoElevenNine wrap obstruction

## Exact result

The sole public theorem, growing_nine_wrap_same_join_impossible, is a generic contradiction on a supplied growing source v, an output function q and their complete column join. It has thirteen explicit arguments. It imports only Foundation and the already accepted GrowingNineUpperCutBoundary module.

The required proof premises are exactly: Admissible V v; carry v V=1; 2<V; V+1=Q; the equality nextColumns v V i=q i for every i<Q; v 2=9; carry v 3=0; carry v (V-3)=1; and carry q (Q-3)=1. No earlier actual row, orbit clock, canonical witness, q admissibility or additional width assumption is introduced.

This is a public-API composition. There are no private declarations, new scalar implications, arithmetic enumerations or copied accepted public proof bodies.

## Accepted boundary and exact specialization

The accepted public theorem growing_nine_zero_low_upper_one_forces_next_upper_zero takes an admissible growing row, an index below its width, a nine at that index, low carry zero immediately after it and reflected carry one at the corresponding cut. Its conclusion is an upper-carry zero in the output.

Here its nine arguments are supplied in their exact order: v, V, hv, hg, the literal index 2, hV, h2, hl3 and hu3. The premise k+1 specializes definitionally to 3. The source therefore obtains

    carry (nextColumns v V) ((V+1)-3) = 0.

The actual input equality V+1=Q rewrites the index to Q-3. The proof neither substitutes a different width nor assumes that a complete column join implies equality outside Q.

## Public carry transport on the same join

Foundation's public carry_congr_upto states that equality of two column functions at every index below a bound L gives equality of their carries at every index at most L. The source applies it to nextColumns v V and q, with bound Q and the original full join hvq.

The selected index is Q-3. Its required bound is exactly Nat.sub_le Q 3. Thus

    carry (nextColumns v V) (Q-3) = carry q (Q-3).

Combining the symmetric orientation of this equality with the accepted zero conclusion gives carry q (Q-3)=0. Combining that equality with the supplied carry q (Q-3)=1 gives the explicit typed equality (0 : Nat)=1. Eliminating that equality proves False. The source does not re-prove carry transport or perform a new scalar case split.

## Application to the unchanged full12 refinement

The previously sealed 49e3 refinement is an application context, not an import of this module. Root's genuine f813 review of that source is authenticated in the input bundle. The original source, audit and two-branch cover remain unchanged and native pending.

Its b=1 branch retains the same v, q, V and Q; common admissibility of v; V+1=Q; the full v-to-q join; and the q reflected list [0,0,1,1]. Its growing source has prefix [10,4,9], low list [0,1,0,0], reflected list [1,0,1,1] and the derived bound V>=7. These are precisely the premises needed by the current obstruction: the third column is nine, the two source third cuts are zero and one, the output third reflected cut is one, and 2<V follows from the existing bound.

The complete thirteen-argument correspondence is recorded in UNCHANGED_COVER_APPLICATION.json. A later compiled consumer can discharge the b=1 branch without adding a history assumption. The b=0 branch remains the necessary alternative, including v prefix [10,4+9*a,5+9*c], its full cuts and joins, and the V=6 implication h=c.

This does not assert that every actual row beginning [10,4,9] is impossible. The contradiction concerns the specified source cuts together with the specified output cut on the exact same full join. R126's actual-history adapter remains separate.

## Supplier identity and existing object custody

The boundary source was read completely at commit 76077e9430c63e577964f1cc8cbce99c4023e75c. Its 4,946-byte source has Git blob 709a3b192773596e9d3c37dd8e95374de5b31ffa and SHA-256 4e06c9a4c124b9d02cd229740cb0ada4c3b9f8f57548b5004754e4ecbe5724b1. The complete public type is preserved, while its accepted proof body is not copied into the candidate.

The current original-import metadata at 7ce6 identifies its accepted original run 51844442989, attempt 1; source activation 043c5f4ed16ac4cdb6ff27e296ab05565c4f4b73; original source packet e063862d06b39ab034613551bd0da27f7a95c120; and carrier 1fc6e8a822b0fe1be0b8de2263d8443eb2dec75c. The already-intaken object is 364,648 bytes, Git c8405f93b8ce749d892a0b5dd0355a9279bd64d6, SHA-256 402d712d3aad4bda63c12d561de637c77b34454b4a38b80392608b2d4b3d9853. Its saved intake report is pinned at 75f80e16dc7321add4546049c7dbf666fce9ce21. These original role identities are kept distinct from the source-pair origin.

Only source text and current saved metadata were read here. No object or original artifact was acquired, no accepted proof was re-executed, and no intake validator was invoked. The unresolved ZeroGap clock object is not introduced into the dependency closure of this standalone obstruction.

## Validation and limits

The full raw 283-byte public type is byte-identical to the imported audit type; the trimmed type is 277 bytes. All thirteen callers appear in the audit application, and both source and audit print the public theorem's axioms.

Fifty-five author static checks authenticate the paired source and audit, exact imports and options, public provider types, direct application arguments, index rewrite, full-join carry transport, equality orientations, current object metadata, unchanged contextual source and genuine review, and complete assembly. The current result is reproducible from preserved text inputs. A checker projection initially treated the modules array as a module-keyed object; the exact correction and initial six metadata failures are preserved in CHECKER_CORRECTION.json. The candidate source, audit and metadata bytes did not change.

Root assigned the residual and suggested the standalone form after the accepted boundary was identified. R134 authored this composition. R126 and Incoming supplied cache-only ownership replies, not a source approval. The author checks are not a genuine independent review or native acceptance. All original, binary, native, intake and ref actions remain outside this source task.
