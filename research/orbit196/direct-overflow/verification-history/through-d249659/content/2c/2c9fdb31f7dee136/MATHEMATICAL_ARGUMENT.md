# Generic actual excluded-prefix paths

Status: SOURCE_ONLY_UNCOMPILED.

## Public interface

Module: P196.Direct196Overflow.BActualExcludedPrefixPath.

ExcludedPrefixEdge bad p q means that q is LongCompatible with the current word p and that the first three entries of q are absent from the caller-supplied bad list.

actual_excluded_prefix_path takes an arbitrary finite bad list, a proof excluding that list on every actual canonical196 row, a retained prefix length k with 3 <= k, and a SAME actual row at clock t and width n. Its only temporal and width requirements are steps<=t and steps+k<=n. It returns a BackPath of exactly steps predecessor edges from that row's k-column word.

The all-clock exclusion hypothesis is explicit. The theorem does not assert that an arbitrary bad list is excluded. It also does not assert any finite rank bound or global palindrome result.

## Proof

The zero-step path is reflexivity on the same current prefix. In the successor case, accepted previous_columns supplies one actual predecessor e,K at t-1, its exact nextWidth equality, and its full in-width nextColumns map.

The predecessor width loses at most one column because nextWidth(q,K) is either K or K+1. From steps+1+k<=n and n<=K+1 the recursive guard steps+k<=K follows. The clock inequality similarly gives positive t and steps<=t-1.

The current and normalized predecessor prefixes are equal by the accepted wordPrefix_eq_range_map and the exact Lean 4.19 List.map_congr_left theorem. Each list index lies below k, hence below n, so only the supplied in-width map is used. Accepted actual_longCompatible then yields the exact predecessor relation; it needs k<=K and positive k, without a boundary-disjointness premise.

For the filter, k>=3 gives k=(k-3)+3. After that rewrite the first three entries of wordPrefix(q,k) reduce definitionally to wordPrefix(q,3). The universal exclusion hypothesis is applied at the predecessor's own clock t-1 to the same e,K and canonical witness. The resulting permitted edge is joined to the recursive BackPath on that same predecessor.

## Provenance and exact change

The temporal proof is generalized from Root's private actual_filtered_backward_path in frozen source cad256884f5993f08cc015cc35712730d5d3b24e. That original source is unchanged. Six exact declaration-level replacements account for the public quantified interface, zero-prefix length, recursive room, generic map transport, generic compatibility call, and arbitrary-list/take3 filter block. The saved inverse recovers the complete original private declaration.

Root directed the generic interface, including k>=3 so six-column and seven-column consumers can share one temporal induction. This author did not independently discover the original fixed-zero path argument. The new proof construction and artifact assembly are authored in this packet.

## Dependencies and verification

The minimal plan contains 83 whole-literal original provider rows selected from the existing 125-provider context, zero pending suppliers, and one new target: 84 nodes and 147 project import edges. Every selected project node is reachable. Original source/object/authority records are preserved without provider re-entry or object acquisition.

The consulted original project APIs are previous_columns, canonical_admissible, wordPrefix_eq_range_map, actual_longCompatible, and the BackPath constructors. The exact official Lean 4.19 List.map_congr_left and List.mem_range declarations are included in the complete inputs.

The full audit checks the entire quantified theorem and the entire edge predicate. Source/object/full/imported query counts are 2/0/2/2. The author checker executed 155 checks with zero failures. These are source/API/data checks; no Lean elaboration, kernel evaluation, native run, provider replay, inverse-graph regeneration, orbit computation, ref or activation action occurred.
