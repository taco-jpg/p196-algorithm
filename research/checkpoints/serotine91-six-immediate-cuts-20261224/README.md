# Three new immediate six-column predecessor cuts

Status: complete excluded Lean source; **UNCOMPILED**. No branch activation, native Lean execution, new inverse query, or graph expansion occurred.

## New mathematical statement

For every positive seed n, every t >= 2, and every canonical decimal representation of orbit n t with width at least six, its paired-column prefix cannot equal any of:
- [10,6,9,1,17,0]
- [10,6,9,2,2,13]
- [10,6,9,2,2,14]

The complete finite closure has only five nodes. The first word has no predecessor. The latter two have the unique predecessor words [5,3,4,11,0,16] and [5,3,4,11,0,17], respectively; those two words have no predecessor. These are computational selections until the unchanged complete Lean inverse is kernel-checked by checked_rows.

The source exports checked_rows, initial_ranks, and numeric_after_two_no_cut_prefix. The full imported audit expands the five-node tree and the six actual column expressions.

## Direct relevance

The saved graph shows these are immediate alternatives of focused roots [1,7,15,10,9,8], [1,7,15,11,4,6], and [1,7,15,11,4,7], respectively. At current orbit time at least three, this certificate removes those three incoming alternatives. The corresponding raw distinct-alternative counts decrease 15 to 14, 20 to 19, and 20 to 19 before combining other accepted exclusions. The saved matching edges retain both low and high port vectors.

The current roots themselves remain open. This certificate does not prove a first-hit obstruction, exclude other incoming alternatives, or resolve P196.

## Novelty and existing results

The accepted 194-node five-column rank source at 784a3dea was parsed and its word codes checked. All five selected six-words project outside its domain; no closure descendant duplicates that certificate. Immediate branches starting [10,15,18] were deliberately omitted because accepted Remaining13.numeric_after_one_no_101518 already excludes them.

One reverse-Kahn pass used only the existing 30000-node graph from the frozen depth12 base and depth22 delta. Unknown boundary nodes remained unresolved. The pass identified 14893 closed acyclic nodes; only this five-node minimal certificate is formalized. No inverse producer was invoked.

## Actual-number transport

Every stored six-word has distinct first and sixth coefficients, so symmetry rules out an actual width-six representative. A stored actual row therefore has width at least seven. Its SAME canonical predecessor has width at least six because nextWidth increases by at most one. The existing actual_mem_prefixPredecessors theorem supplies its exact predecessor edge; checkedRows_closed decreases rank. Induction bounds the actual orbit time by the stored rank.

The accepted five-column transport has this induction privately and specializes it to a different tree. This source adapts the private induction to six columns while importing the original representation, uniqueness, actual-inverse and rank-soundness lemmas unchanged.

## Artifacts and verification

- sources/NeighborSixImmediateCuts.lean.txt: 5842 bytes; SHA256 016ebb81713d1bbd229bfa769139589db4a4fa629fc4b7592c4cdaae497c7734.
- audit/ImportedAudit.lean.txt: 2619 bytes; SHA256 8eed35627a1cf409720d6ae43871440a64ba84e0970b5997da6b364eadb0ee79.
- endpoints.json: three literal intended types and endpoint names.
- computations/minimal_certificate.json: all five nodes, original port rows, three exact consumers and projection subtraction.
- computations/select_existing_cuts.mjs: read-only existing-graph extraction with boundary preservation.
- computations/decode_delta.mjs: exact original decoder.
- provenance.json: immutable source/data/accepted-pattern references.

No holes, added axioms, native_decide, custom elaboration or modified dependency is present. All three endpoints still require the ordinary strict compile, official same-object replay and imported full-type/axiom audit before mathematical acceptance.
