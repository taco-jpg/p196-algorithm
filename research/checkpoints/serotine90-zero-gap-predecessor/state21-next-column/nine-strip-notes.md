# Physical state-21 nine-strip continuation

## Status 和 preserved source

Complete checkpoint-only Lean source:
`0cc7a036dda6ec49aaf2334f5046138446a44c71`
(12,758 UTF-8 bytes; 288 content lines).

Module:
`P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NineStrip`.

Sole import:
`P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NextColumn`.

The imported continuation is frozen source
`0f725049762ef8fdd8163906d9f15464d504d1b4`.
The companion frozen source-neighbour pullback
`905e94aacbb5d93695dfc827d9ea48d8ac9517ca` is neither imported nor edited.

Native executions: 0. Ref mutations: 0. Canonical compilation, replay, 和 axiom audit are pending. The source contains no sorry, admit, custom axiom, or native_decide. Independent source review has been requested.

## Exact public API

Public definition `State21Ports e N i` abbreviates the six literal carry equalities:
```text
h = nextColumns e N
k = nextColumns h N
carry e i = carry h i = carry k i = 0
carry e (N-i) = carry h (N-i) = carry k (N-i) = 1
```

Ordered public theorem audits:

1. `physical_state21_nine_strip`
2. `physical_state21_first_non_nine`
3. `physical_four_marker_next_four_nine_strip`

Every theorem uses the SAME complete source `e`, the SAME width `N`, 和 its literal successive rows `h,k,m`. Admissibility plus the three zero terminal carries ensure all three nongrowth updates retain width `N`.

### Arbitrary strip transport

`physical_state21_nine_strip` assumes:

- `Admissible N e`.
- `carry e N = carry h N = carry k N = 0`.
- `u <= v <= N`.
- `State21Ports e N u`.
- `e i = 9` for every `u <= i < v`.

It concludes `State21Ports e N i` at every boundary `u <= i <= v`, together with `h i = k i = m i = 9` throughout `u <= i < v`.

An empty strip is allowed. No low-third-image assumption is needed for this transport theorem.

### First non-nine exit

`physical_state21_first_non_nine` adds `v < N`, globally low `m`, 和 `e v != 9`. It retains the complete port/row transport conclusions 和 gives:
```text
e v = 14 or e v = 17 or e v = 18.
```

The endpoint assumes the specified first non-nine position exists. It does not claim strip termination or a centre bound.

### Original-q caller

`physical_four_marker_next_four_nine_strip` retains the original complete `q` history:

- Admissible source with prefix `9,9,10,9`.
- First nonempty low marker at `j >= 6`, `j < L-4`, with `q j = 4`.
- Source nines from position 4 up to `j`.
- Literal two growth successors `q -> g -> e`, with their actual widths `L,W,N`.
- Three subsequent zero terminal carries 和 globally low fifth image.
- `e (j+1) = 4`.
- A specified nine strip from `u = j+2` up to a non-nine position `v < N`.

It returns all six actual ports over that interval, three successor-nine rows inside the strip, 和 the exit set `14,17,18`.

## Mathematical proof

For one admissible physical row `q`, take a column `i < N` with `q i = 9`, low carry 0, outer high carry 1, 和 terminal carry 0. Let `r = carry q (N-(i+1))`.

The folded carry equation is:
```text
1 = (9+r)/10.
```
The accepted carry bound gives `r <= 1`, so `r = 1`.

The forward carry becomes `(9+0)/10 = 0`. The nongrowth folded emission is:
```text
(9+0)%10 + (9+1)%10 = 9.
```

Applying this one-row fact successively to the literal rows `e,h,k` propagates all six ports 和 all three output nines. Offset induction proves arbitrary strip transport.

At the first non-nine position, actual folded output equations produce the three nested `image` terms. The actual high carry equations at outer boundary `N-v` supply the three quotient-one hypotheses. The inward image inlets are `N-(v+1)`. Carry bounds plus the globally low third image satisfy the existing `state21_label_restriction`; excluding label 9 leaves 14, 17, 18.

The thin original-q caller reuses
`ZeroGapMarkerNeighbourRestrictions.physical_four_marker_next_four`.
That public result supplies the three output nines at `j+1` 和 the three high carries at `N-(j+2)`. The first next-low carry is zero because `e(j+1)=4` with a bit-valued incoming carry. The remaining next-low carries follow from source/output nine together with the actual inward high carry 1. This establishes the literal six-port predicate at `j+2`.

## Nonduplication 和 scope

The existing 152-case scalar state-21 restriction is used directly. No new finite table, graph census, inverse search, or independent edge witnesses are introduced. No Fin16 NineRuns API is used. The small private low-after-nine bridge is required because the corresponding earlier helper is private in the frozen continuation source.

This is generic physical carry transport. It does not establish actual196 membership, all-time closure, a first-exit existence theorem, centre termination, or the conjecture itself.

## Remaining verification

No proof placeholder remains in the source. Independent source review 和 canonical compilation are still required. Freeze the reviewed source only after any concrete review correction. The later gate must preserve the already-frozen State21 sources, reuse their accepted products after acceptance, 和 audit the three public theorem names above.
