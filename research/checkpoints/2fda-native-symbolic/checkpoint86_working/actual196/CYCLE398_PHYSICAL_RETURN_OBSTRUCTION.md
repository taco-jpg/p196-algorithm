# Actual196: what a finite prefix return does not lift

## Bounded result

A concrete existing seven-column cycle does not even have an eighth-column realization. Its exact four-row forward subtrace is excluded from every ordinary reverse-and-add orbit of initial width at least eight. This gives a precise counterexample to the proposed general step “an abstract repeated prefix can be completed and pumped into a physical cap return.”

The result is already formalized in the repository. This note binds its defining sources and identifies its relevance to the actual196 bridge; it does not republish the old theorem as new mathematics. It does not show that an actual prefix return of196 fails to lift, because the displayed trace is proved not to occur in an actual orbit at all. It also does not rule out another, fully compatible regenerative return.

The separate new source `Actual196SaturatedReturnProfile`, Git `9af47bcda0ea3198811f413c9f00822220586a14`, remains source-only, independently unreviewed and strict pending. It derives finite segment safety from an actual same-orbit saturated prefix return. It supplies neither existence of that return nor its extension to all horizons.

## Exact abstract cycle and failed extension

The original [cycle witness](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/Agent117RemainingCycles/Cycle398_k7.lean) starts at seven coefficients `[3,9,8,9,6,7,7]`, reaches a positive backward cycle, and checks the executable inverse edges. Its full cycle has171 rows. That is a genuine cycle in the defined finite-prefix graph, not a full decimal orbit.

The [existing lift obstruction](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/PrefixCycleLift/Cycle398.lean) selects original backward rows32,31,30,29 and reverses them into forward time:

| Row | Seven retained mirrored coefficients |
| --- | --- |
| 0 | 10,13,9,17,2,9,17 |
| 1 | 1,5,4,8,10,12,7 |
| 2 | 2,10,8,17,1,5,15 |
| 3 | 5,0,18,14,3,11,10 |

The exact eighth-column candidate propagation in that source is:

| Stage | Surviving eighth coefficient |
| --- | --- |
| Initial row | 0 through18 |
| After first edge | 7 through17 |
| After second edge | 14 through18 |
| After third edge | none |

Both possible high boundary carry bits are allowed on every edge. The obstruction is therefore not caused by fixing a convenient free carry to zero. The final empty set is used through the soundness theorem `checked_no_lift`; the existing Lean source contains the finite certificate. No checker or kernel computation was rerun in this investigation.

The [checker semantics](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/PrefixCycleLift/Checker.lean) defines a single consistent additional coefficient for every row. That value must work with both its preceding and following edge. Choosing a separate eighth coefficient for each individual transition would change the statement and discard the obstruction.

## Why this is about genuine integer trajectories

The [numeric bridge](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/PrefixCycleLift/NumericBridge.lean) starts with canonical representations of an ordinary positive integer and its actual next reverse-and-add value. Canonical uniqueness transports the autonomous pair update to the caller's target digits. It derives the next retained coefficient and uses the real inner carry.

The final theorem is:

```lean
PrefixCycleLift.Cycle398.no_cycle398_integer_orbit_trace
```

Its hypotheses are canonical digit witnesses for `orbit n (t+i)` at all four actual indices, with only the initial width constrained by `8 ≤ width 0`. Subsequent widths may increase. The proof obtains the actual eighth coefficient at every time and three genuine consecutive lift edges, contradicting the empty candidate set.

This means that the full171-row abstract cycle cannot be realized along an ordinary orbit at width at least eight: its four-row subtrace already fails. The theorem does not exclude every path in the prefix398 class, the class itself, or another cycle. It does not place the196 orbit in any of those classes.

## Consequence for the missing cap bridge

A complete returned cap needs compatible coefficients, carries, and physical rows through the entire omitted interior and the closing edge. A positive finite-prefix cycle supplies none of these higher-column compatibilities automatically. This example fails at the very next omitted column, before center parity or full-width closure is considered.

There are consequently three distinct statements:

1. A sequence is admitted by a truncated prefix relation.
2. One actual ordinary orbit has that sequence of prefixes.
3. That same orbit has a complete finite template return with a sound regeneration rule.

The counterexample separates1 from2. The earlier actual196 exterior-observation collisions also prevent replacing whole-number entry by a small exterior observation. Neither result by itself separates2 from3 for every possible exact prefix sequence, and neither proves that an actual196-specific extraction theorem is impossible.

For a hypothetical palindrome of196, an argument must still construct the required complete returned family from the same history, or prove a seed-specific invariant excluding the original complete palindrome-predecessor classes. The counterexample blocks a proposed generic prefix-pumping step; it does not supply that missing construction.

## The numerical regeneration bridge is already formalized

The most concrete existing positive route should be used rather than restated.

[Universal rec0 iteration](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/P8UniversalPump/Iteration.lean) proves that a single exact raw-word return at adequate reserve determines an enlarged center and lifts to larger widths. It then proves safety at every intermediate ordinary step, not merely at returned phases. The unproved premise is the actual complete return.

[The numerical return module](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/P8ReturnReachability/Numerical.lean) already improves that premise. Its `protected_numeric_return_iff_raw_return` converts an exact numerical endpoint into a raw coefficient-word identity when the terminal state has a genuine protected decomposition and the center is bounded and symmetric. It derives phase and raw length from the normalized exterior; fixed-width symmetric-value injectivity is imported from the foundation.

Its stronger `trace_numeric_return_certificate` accepts a complete per-seed protected trace and exact numerical return, and yields the exact clock together with a positive ordinary Lychrel seed. It supplies no such trace or returned center. It is a rec0 construction result, not a theorem that196 reaches the construction or a304-phase eight-bulk cap.

The [all-gap regeneration gate](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/Drafts/ResearchMainExistenceAttempt/RegenerationGateDynamics.lean) also proves a genuine one-step neutral-band expansion and two-step safety for every gap. Its input and output exterior/center shapes differ. The source explicitly withholds recurrent closure. Counting the expanded gap as a renewed instance of the original gate would drop those changed shapes.

These defining-source reads avoid three duplicate continuations: another conditional raw-return wrapper, another numeric-to-raw symmetry adapter, or another one-step gap expansion. Those pieces already exist. The remaining work is a same-orbit witness or a new complete recurrence, including its interior.

## Status and provenance

The inspected immutable main commit is `9efee64bcc5b7ff22183df860cf2d1847d2c70f4`, with P196 tree `52aa6b6f8d60f9da447d8b0d3b33b460061804eb`. The companion audit is Git `4a61f621cb77e4ffbf5453357348b422de36f4a2`, SHA256 `aa86267a691bc28d021ac00a41a57b2f19f82d367781bce86801eedbcda804ee`, 14766 bytes:42 completed source/identity/contract checks across15 exact retained source bodies.

Key defining blobs:

| Source | Git blob | SHA256 | Bytes |
| --- | --- | --- | --- |
| Original seven-column cycle | d0fdb5c7ae59ad25228ee706ceafc71e129843c8 | a55e44d20cfdfd423d7c87495190e5fd982eb5d2e49ce9ba014db7f5065030a1 | 4312 |
| Extension checker | fa1281c42140f18d5d868ef04f33161a6af6acec | 95cdf4577370fc22dbecb6bc413f9f53b7f2042aabd38e4e133be9ffbcbd2ed3 | 3657 |
| Numeric lift | d2ad5fc45827754eb5e6847da4c7782fd535a600 | a61615cd2f6607f98f28ffe9f967c1dba031eb2e2613af4c6721eefed6b21fe0 | 2379 |
| Four-row no-lift theorem | f54447c91b548a3a9fd7897e37d0e7af6095e9d1 | e5fd489e57b0f7dbfc64d769b0a8d98221ebce6383ba12a4461e8fa18a9d2a9d | 6354 |
| Numerical regeneration bridge | c818f1e0771a423ce6ae6fdc73d4a36f37c5b085 | 93eccb75d79a9ce41e9052143e212802f82d6229898f50f3def32e0412c2e342 | 10947 |

This was exact source inspection and own V8 byte/hash checking. No native process, Lean invocation, original proof replay, finite transition checker, orbit simulation, helper, workflow, activation or admission occurred. Original proof-object receipts for these pre-existing main sources were not re-audited. The current frozen research cuts and original terminal outcomes remain unchanged.
