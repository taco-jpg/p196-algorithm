# Independent Head13 Data repair review

Status: **CLOSED_SOURCE_REPAIR_NATIVE_PENDING**.

Current Data: `a7d58d0625dc8a6ec1dabdf0d8b2a353c5ee93a9` (347,592 bytes).
Original Data: `aae0c901180388357bd8b121e9a3e6ca0e0172a5` (329,376 bytes).
Unchanged Cover: `264253b7588b9f458950a9e7e0db65d7d444795d`.

## Result

All **23,407** independent static checks pass: 20,138 complete source/tree checks plus 3,269 complete API/helper-map/inverse checks. No source change was made by this reviewer. No concrete source, public-interface, row-order, or definitional-equality defect remains in this repair.

The exact two-region inverse inserts 264 ordinary private definitions of `PrefixTree` 和 replaces only the `forced24_0Tree` expression. Each helper references earlier helpers, has at most 31 local constructors, 和 is used exactly once in the complete expansion. The public root has seven local constructors. Expansion reproduces the original entire 242,864-byte body, including its whitespace, exactly.

Both complete trees were independently parsed 和 compared by constructor position. The first retains all 4,504 nodes/rows; the second retains all 1,571 nodes/rows. Tree shape, every list entry, order, 和 duplicates are unchanged. There is no balancing, pruning, sorting, new transition calculation, or substituted dataset.

## Public APIs 和 downstream use

All four original public names 和 complete types are exact. The other three complete declarations are byte-identical. All 274 author API records—four original, 268 current, 和 two called definitions—have exact full/type/body bytes, source identities, UTF-8 spans, 和 reconstruction separators. All 264 helper records match their exact original contiguous subtrees. Both directions of the full source inverse pass.

The unchanged `members` definition is left-members ++ [value] ++ right-members. Ordinary private definitions remain definitions with bodies; exact expansion therefore preserves `forced24_0Tree` definitionally, 和 preserves `forced24_0At = members forced24_0Tree`. Cover's `source_projection_check`, `source_prefix_mem`, 和 actual take15 entry consequently keep exactly the same input. The whole Cover source, its eight declarations, 和 its six printed endpoints remain bound unchanged. Its existing finite-source review is reused; none of its finite proofs was reevaluated.

Imports, namespaces, options, 和 Data's zero prints are exact. The sole Data import remains `P196.W20ScalarT240.PrefixTreeMembership`. The latest original result retains that import's `QUALIFIED_LOCAL_FIRST_PASS_INDEPENDENT_SOURCE_REVIEW_PENDING` qualification; this review makes no downstream object or acceptance upgrade.

## Original failure 和 remaining native gate

The retained original stdout `2547829259968a831f5c801c9352310afa8fdb7d` reports the deterministic `whnf` heartbeat limit of 200000 at line 10:174171, followed by the dependent `forced24_0Tree` unknown-identifier diagnostic. The original result `4fd3976cebdcd54218ee9dfda2712f135d2a48dc` 和 authentication `91e633035190155258cf36ae5a244d5dd54ebef0` preserve one failed Data invocation, one blocked/uninvoked Cover, zero accepted objects, 和 zero accepted print reports.

The **1200-second wall limit 和 6-GiB address-space limit remain unchanged**. Data adds no heartbeat option; its original options are unchanged. Cover retains its existing 8,000,000-heartbeat option. The factoring addresses the measured monolithic-expression elaboration issue, but source reasoning does not establish compilation success. Repaired Data 和 unchanged Cover remain **NOT_INVOKED** in this review. Runtime owns any future native invocation.

## Durable evidence

- Structural comparison: `248afc7351610e6083a926fe765e8bb7c17f2c75` (six exact UTF-8 parts).
- API/inverse comparison: `80f4d4c6576b089c52c5844ea318d89957087170`.
- Structural checker: `2f4e25a3f8431f6174308e56773c69d0878930cf`.
- API/inverse checker: `0bee73d214c3859bfba6d0829dd79fa5ab0e564b`.
- Complete downstream declaration binding: `fc8ccc2cef4111452f04a1d8a2604d676e7cd8c4`.
- Exact input locators: `4d56b47641050a47a40f32a414a6523269ee5a76`.
- Consumer/limit/qualification bindings: `aaa221e1471fb20a88e8a0fde44caafede1287fe`.

Reviewer-only prepublication extraction-offset correction 和 one terminated inefficient static-checker draft are preserved in `REVIEWER_HISTORY.json`. Neither changed a subject source or invoked a physical predicate, original endpoint, compiler, fixture, controller, or query.
