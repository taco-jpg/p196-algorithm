# Independent source review: PrefixTreeThreeDepth

## Verdict

**PASS — source, mathematical contract, API, 和 import review.** No concrete source or mathematical blocker was found in the exact current helper. Native elaboration, compilation, 和 axiom audits remain **NOT_INVOKED**. This review does not turn a finite predicate into an accepted certificate or assert any cap exists.

Subject: P196.W20ScalarT240.PrefixTreeThreeDepth.

| Artifact | Exact Git blob | Bytes |
|---|---|---:|
| Current source | f74b44efb872e3c229d945c9edf6af456bc7d5b4 | 11,922 |
| Original author API | 975ca28b845abeee8c8360f07823a6017e23ccdc | 66,104 |
| Original author manifest | dad52324379ffe0736f40d790ffe3ceeb442dfdc | 2,093 |
| Independent full comparison | 9110beabe80c31c49835e3637436ca0fae04ebca | 231,641 |
| Exact-boundary canonical API | c47098ffc8ee34ad973681502c01241471d4b173 | 112,267 |
| Import closure | 327e94734bec747eff43141121061853d1e95b6e | 27,914 |

The source SHA256 is df75b1d06ba557e42f14d5a73db4a15bf62a715505aefa3d6b030569c1110fd8. The full comparison contains **667 passing static comparisons**, zero unresolved comparisons, all **8 complete subject declarations**, all **22 author-called declarations**, 4 additional contextual definitions/templates, all **6 print commands**, 和 11 independently fetched complete source files. These counts describe source metadata verification; they are not Lean test results.

## Mathematical contract

The final theorem keeps one actual cap sequence, one base offset, one source phase, 和 one target phase. Its explicit assumptions are capsB width rows = true; b in {0,80,160}; s ≤ 52; 3 ≤ k ≤ width; a three-way source-membership disjunction; one actual shortest-prefix guard; 和 the three appropriate finite transition certificates. No source, middle, or target row is selected independently.

The three source depths 和 target depths are:

| Source branch | Actual source depth | Certificate | Possible actual target depths |
|---|---:|---|---|
| Short | k−2 | forestStepClaim | (k−advance s)−2 |
| Middle | k−1 | projectedForestStepClaim | (k−advance s)−2 or (k−advance s)−1 |
| Long | k | tripleTreeStepClaim | (k−advance s)−2, (k−advance s)−1, or k−advance s |

Each branch obtains the omitted-suffix inlet at its own depth. For depth j this is exactly (norm ((rows.getD (b+s) []).drop j).reverse (scalarCarry (b+s))).2. The composition never identifies the inlet at depth k−2 with the inlet at k−1 or k. The earlier forest transport obtains its own actual inlet; the new projected 和 triple transports obtain theirs explicitly from the same actual cap source.

The finite predicates quantify over every c : Fin 2. In each actual proof, partial_edge_forward supplies the actual inlet bound 和 the exact output equality from caps_window_partial_edge. The certificate is selected with the actual source-membership premise 和 that actual Fin 2 witness. The proof then rewrites the entire output to the actual next-row prefix before applying the actual guard.

No finite transition predicate was evaluated in this review.

## Complete declaration review

| Declaration | Checked role 和 consequence |
|---|---|
| projectedForestStepClaim | Preserves the exact partial-edge premise, one-trim guard, 和 Boolean union of shorter 和 full forest membership. |
| from_projected_tree_step | Definitional singleton-forest lift: forestContains q (.leaf t) reduces to contains q t. The proof is the original hypothesis. |
| extend_projected_forests | Extends both destinations by forest joins. The original edge 和 guard feed the original certificate; its existing left or right membership remains present in the corresponding enlarged union. |
| append_projected_sources | List.all_append combines the two original source certificates for the same Fin 2 witness. |
| caps_projected_forests_forward_mem | Preserves the old actual projected proof, generalizing the full destination from one PrefixTree to a Forest. The complete adapted old proof equals the new proof after whitespace normalization. |
| tripleTreeStepClaim | Keeps one actual output 和 projects that output zero, one, or two cells. The guard is on its double-trim projection. |
| caps_triple_forward_mem | Uses the actual output equality, actual next-row length, two trim identities, 和 explicit nested Or branches to return membership at the corresponding depth. |
| caps_three_depth_forward_mem | Dispatches the actual source disjunction to the appropriate physical transport at its own depth. All three calls preserve width, rows, hc, b, hb, s, 和 hs. |

The two finite predicates 和 every complete changed Boolean target retain explicit outer parentheses. The known Bool/proposition precedence issue from older sources is absent here. The script contains no new axiom, admission, native_decide, unsafe command, evaluator, or private-name accessor.

## Length 和 subtraction obligations

The target phase is b+(s+1). The permitted offsets 和 s ≤ 52 give b+(s+1) ≤ 213 < 240, so caps_head_data supplies the exact target length width at every call.

Since j ≤ width, j−advance s ≤ width. trim_take_eq therefore applies to the actual next-row prefix without assuming an unproved prefix length. A second application applies to depth (k−advance s)−1. The proof retains the exact identity
((k−advance s)−1)−1 = (k−advance s)−2.

The composition uses the following natural-subtraction identities:

- (k−2)−advance s = (k−advance s)−2.
- (k−1)−advance s = (k−advance s)−1.
- ((k−1)−advance s)−1 = (k−advance s)−2.

These are valid for truncated natural subtraction: repeated subtraction is subtraction by the sum, 和 the relevant sums commute. They require no hidden advance bound. The explicit 3 ≤ k premise supplies positivity of k−2 和 k−1. The existing k ≤ width premise bounds both smaller depths. The new generic projected 和 triple lemmas themselves correctly permit 0 < k; their trimmed target may be empty.

The guards remain premises on the actual shortest target prefix. This helper does not independently prove a terminal guard, cap existence, root membership, or contradiction.

## Exact API 和 source attribution

Every author full declaration matches an independently fetched complete source interval. Source fingerprints, declaration kinds, namespaces, complete type boundaries, 和 every supplied full/type/body fingerprint were checked. The canonical API adds missing body fingerprints 和 exact separators without changing any full declaration.

The 22 called records originate from the exact retained sources:

- PrefixTreeMixedDepth 937e4f64438b43df26b89e1bcaf6392b55b4ed18.
- PrefixTreeForest 2ec31051e51a7ab287a3d417fe5e7216b0aa1b38.
- PrefixTreeMembership 2f83223eb780074ee8cacee6047fb16f8db62dd2.
- Spec de7351243e4138128234e625253cd72c0a45e6e8.
- ExceptionalPrefix 964b3449b2540a42500384fc6acd7d3fcd5ecbaf.
- OuterHead 77b486505348da592d8383aae5a6f94d5a94be3a.
- PrefixWindowCaps 4e9b4a7a52dd4be3e61e3529b6d08491d8d620a6.
- ActualPrefixForward 833866648ac7576893da7d2960736e2f97e4bd41.

The additional complete source reads are the subject, PrefixTreeUnion 0f25b865367e8b2d4ddc31a7e3e6f70ccfcad3fe, 和 ActualPrefixGuardedForward 7d2e535afe77d2cd69b030b6b8372c4aacd11356. Full capsB 和 edgeB definitions, the inherited guarded transport, 和 the original projected transport are retained as four separate contextual API records.

HeadData 和 caps_head_data are correctly attributed to OuterHead. caps_window_partial_edge is defined in the PrefixWindow45 namespace of PrefixWindowCaps. The subject opens each needed namespace explicitly. The complete norm signature is retained; it is not truncated at an inner let.

The original author API trims delimiter whitespace in 21 records. Its full/type/body segments are exact, but direct concatenation with its abbreviated separator need not reproduce the full declaration. The canonical companion recovers each exact separator from the original full source interval, verifies exact roundtrips, 和 preserves the immutable author API. HeadData's inclusion of where in its signature is a delimiter convention; its complete fields remain present.

## Import 和 execution qualification

The closure contains **30 project modules**: this new helper, 3 uninvoked suppliers, 和 26 retained originals. Std is an external import. There are no cycles, unresolved project imports, or active Native195 dependencies.

The three uninvoked suppliers are PrefixTreeUnion, PrefixTreeForest, 和 PrefixTreeMixedDepth. Their exact prior NOT_INVOKED records are preserved from the closed next304 source projection 8e1398faef137c0bc0c9d86355b0ed5fdd467d8c. The new helper remains outside that sealed projection.

The retained originals comprise 23 foundations 和 3 other originals. Complete source/object/transport/qualification records are preserved; this review does not read or authenticate any object payload. Historical qualifiers remain unchanged, including the original PrefixTreeMembership qualifier QUALIFIED_LOCAL_FIRST_PASS_INDEPENDENT_SOURCE_REVIEW_PENDING. Its saved source was read for this API review; its object qualification is not silently promoted.

## Reproducibility 和 limitations

review_source.cjs operates only on frozen source 和 metadata inputs. FULL_COMPARISON.json contains all per-record comparisons, exact canonical declarations, the complete import projection, 和 the whole projected-proof adaptation. REVIEW_INPUTS.json retains the exact source texts, author metadata, 和 inherited graph inputs.

The initial reviewer treated Std inconsistently between complete source headers 和 the project-only DFS. Its two failed bookkeeping comparisons, exact earlier utility, 和 four-region correction are retained under history. The correction checks full source headers while excluding external imports only from project traversal. No mathematical source or inherited graph changed.

Execution in this lane: zero Lean invocations; zero finite assignment or transition evaluation; zero model or query calls; zero fixtures; zero original object reads; zero source mutations; zero sealed-cohort mutations. No all-6859 classification, four-root exclusion, width hypothesis discharge, or P196 conclusion follows from this helper alone.
