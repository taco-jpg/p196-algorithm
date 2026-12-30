# Independent review: persistent second column

## Verdict

PASS for the complete JavaScript source, exact physical reference contracts, original input identities, saved record projection, memo accounting 和 retained edge joins.

The result remains a **computational necessary relaxation under width ≥14**. This review does not establish cap existence, derive width14 from the original15 premises, independently regenerate every negative memo classification, or replace the separate Lean certificates.

The subject program was not evaluated during this review. No transition model, prior query, census, Lean compiler, original Actions log or artifact was invoked.

## Exact reviewed boundary

| Artifact | Git blob | Bytes | SHA256 |
|---|---|---:|---|
| Program | 24fd371236f0dd8f05d222a3d9d08a809cde5871 | 8349 | 6ecfbcac571c4f0e2dbf9a8dc0d0c75732a320c9cb0232b452f4c1741307e1a5 |
| Original pre-execution boundary | fb598ae21262d730bea155801cc63524c3cfd988 | 2705 | 3f85c8dc9285e5be9df93a9eeaa63f8fffe32b45457f88377d247c33e49d9275 |
| Original execution receipt | 39f675a65b154d859b2a50c0dd6d46c536f714a1 | 3055 | 9c42ed4630bdf254feeb3598ea03d1b2c748da714ff67f671331cb19784c7430 |
| Original data | 35d8a3788fbd6594bf5ad5bd02ec34e0193b73f8 | 9664092 | 3cf2bb553b0feb1548dc592a05907aa00b55d578ffd2e22727101f792f79da5f |

The original receipt records one completed 312 ms execution. The boundary's earlier pending/pre-execution fields remain historical bytes; this peer does not rewrite them.

All five exact inputs were independently materialized from retained immutable data, then checked against the boundary's Git blob, byte length 和 SHA256. The base memo 和 incremental memo use the same saved prefix DAG, scalar specification 和 incoming ancestry. Their original boundary descriptors remain retained.

## Reviewed result

| Quantity | Original input | Saved output |
|---|---:|---:|
| Parameter tuples | 144 | 140 |
| Full retained contexts | 622 | 596 |
| Existing one-column classifications reused | 124289 | 124289 unchanged |
| Newly recorded two-column future states | — | 37607 |
| Recorded positive future states | — | 5155 |
| Recorded negative future states | — | 32452 |
| Forced phase22–24 states | — | 73115 |
| Unique incoming decisions | — | 627 |
| Positive incoming decisions | — | 549 |

The four removed tuples are exactly:

- (6,0,0,11)
- (6,0,9,1)
- (10,0,9,13)
- (10,0,9,17)

The 596 retained contexts contain 146 distinct preimages 和 549 distinct positive future choices. All 303 removed future-choice records are the exact parent-record projection induced by saved false decisions.

## Physical recurrence

The local variables x 和 y denote the two coefficients immediately after a saved prefix p. They are separate from the parameter-label coordinates p.x 和 p.y at phase22 positions10 和11.

Let L be the actual low carry after p, 和 let eta be the high carry beyond both extra coefficients. The source uses:

```text
h1 = floor((y + eta)/10)
h0 = floor((x + h1)/10)
L1 = floor((x + L)/10)

odd phase, clock0:
  x_next = (x + L)%10 + (x + h1)%10
  y_next = (y + L1)%10 + (y + eta)%10

even phase, clock1:
  x_next = (x + L)%10 + (last(p) + h0)%10
  y_next = (y + L1)%10 + (x + h1)%10
```

These expressions follow the exact retained norm, lowCarry, highCarry, lowDigit, highDigit 和 partialRaw definitions. Reverse normalization first crosses y, then x, so both high carries share the same eta. Left normalization crosses p, then x, so L1 uses that same row.

Spec.clock is zero on odd phases 和 one on even phases. At clock1 the output uses the previous high digit, producing the last(p) term for the first extra cell. When advance is one, both the base prefix 和 its extension drop the same leading raw cell; the two extras remain aligned immediately after the shortened base prefix.

The saved base depth is 12-floor((t-21)/4) for phases22 through53. Two retained extra coefficients therefore require initial width14. At relative offsets b=0,80,160, leftRow modulo8, clock modulo2, advance modulo4 和 cut modulo20 agree. The high suffix inlet is freely quantified over its two bounded values, preserving the necessary-relaxation interpretation.

## Incoming contract 和 same-row joins

The retained depth12 actual theorem fixes the meanings of the fields:

- p.c21 is H21(12).
- p.K is H21(10).
- p.low21 is L21(12).
- The new phase21 coefficients are Q21[12] 和 Q21[13], with outer inlet H21(14).

The code enumerates all 19×19×2 incoming choices, requires the linked h0 to equal p.c21, 和 uses the same p.low21 in both outputs. It deduplicates only equal output pairs. It does not restrict the second-column computation to one previously stored first-column witness.

Every later decision retains the same preimage 和 saved future index. Its c22,c23,c24 are forced in that order, with the exact saved phase22/23 joins. At phase25 it enters the shared ordinary future memo.

Numeric parent low21 values were preserved byte-for-value; this review did not rerun their original normalization or incoming-image enumeration.

## Memo 和 interruption behavior

The source copies the base arrays before applying a disjoint incremental extension. It prunes only a one-column state whose visited bit is present 和 whose live bit is absent. The mathematical use of those negatives remains conditional on the inherited one-column certificate/graph obligations.

Every recursive step increases the phase, so the recurrence is acyclic. A memo bit is written only after its full decision completes. The budget handler preserves every incoming choice without an explicit completed false decision; an unfinished state cannot become a negative claim.

Phase53 is freely live after inherited-negative pruning. This deliberately leaves right-boundary, cap-existence 和 complete-cycle obligations outside the query.

## Independent comparisons

The complete source/reference comparison contains **110 passing checks**, including all 21 full declaration/type/body records from five exact original Lean sources. The let-return incoming theorem retains its full conclusion. The norm signature ends before its equation branches, with no split at its inner let.

The host saved-data validator contains **786605 passing static comparisons**, including:

- 32 complete saved phase layers, 52955 saved prefix rows 和 87045 deterministic old edges.
- Exact base/delta mask bounds, disjointness, subset relations 和 124289 reused classifications.
- New future/forced mask domains, encoded-key bounds, completed-state counts 和 witness accounting.
- All 152 incoming groups, 29086 distinct pair records 和 627 same-preimage decisions.
- All 549 positive saved witness joins 和 their live phase25 endpoints.
- Exact complete 596-record output, 303 dropped choices, 140 survivors 和 four excluded labels.

Total: **786715 checks**, zero failures.

These checks validate stored identities, projections, joins, masks 和 accounting. They do not regenerate every transition or independently re-evaluate every negative state.

## Recovery 和 durable evidence

The full 9664092-byte data was recovered from 13 bounded committed-file line slices. Host assembly verified its complete original Git blob 和 SHA256. Compact section files preserve every top-level JSON value. No model ran during recovery.

- Full recovery/index: bf89d37e09b6af1548ca91139663cf35e8e62b7f
- Recovery receipt: abb41029ee0edc6045c9b4d06414cb967f4ea72b
- Original 13-part index: f92af0817d813ea139e000a8e3dfbab9c7d42156
- Reference API: 706f88b5afa94898f97cf947dc4f28bf4f114552
- Source comparison: 8eeff822fc714083121f5667ed8b9150ce61ec9d
- Full saved-data comparison: 5cd26fb95a08d25ab9f4bfb73a6bfd1f1637073e
- Exact input readback: 896f1467d42e46327a5c9a4ca932c5d16d8fda5b
- Source-review utility: 4e7dbe48164acf605effb33b1ea8473f77d02907
- Saved-data validator: d0448f4ebeb2fda4ad0d56343a01ee968bd61bea
- Input-byte verifier: 6008a75f4cdcd1dab3816ef672117551c113a1c3

The source/computational qualification is unchanged. Native195 outcomes, later third-column work 和 separate formal mixed certificates remain outside this review.
