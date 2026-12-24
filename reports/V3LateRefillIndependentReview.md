# Independent review of the late V3 source continuation

Reviewed source commit: `f4edd9ff8d3d1ea0591d099d8f3c77f2ef14b15f`.
Frozen baseline: `f0226331937874c910faa84d6bf48c4f426e94a3`.
Branch: `research/v3-late-refill-e764`.

Verification: https://github.com/taco-jpg/p196-algorithm/actions/runs/51519914164
Job: `159221040063`. The unchanged changed-source gate built19 modules,
freshly replayed19/19 modules through official `lean4checker`, 和 audited95
registered endpoints. The result was `ALL CHECKS PASSED`; permitted axiom
dependencies were only `propext`, `Classical.choice`, 和 `Quot.sound`.
This is a changed-source verification of this exact research commit, not
a claim that unrelated current-main work or a full repository gate passed.

## Strongest joined statement

`V3LateRefill.OriginalEleven.ordinary_eleven_from_original_suffix` in
`lean/P196/V3LateRefill/OriginalEleven.lean` supplies one ordinary decimal
eleven-step block for every source prefix

```text
P = A ++ [16,4,7]
```

under only these original assumptions:

- `s % 6 = 0`;
- every coefficient of `A` is at most18;
- the original literal `U(s)` is a prefix of `P`;
- the outer count is at least2.

The neutral parameter `q` 和 reserve parameter `n` are arbitrary natural
numbers. The displayed starting integer has inner count `n+3`; the
displayed endpoint has inner count `n+2`. Every one of the eleven source
integers is formally nonpalindromic. The theorem asserts eleven genuine
ordinary reverse-and-add steps between the displayed whole integers.

No intermediate LEFT port, carry bit, cap-port equality, or inner-counter
guard remains as a hypothesis. It begins at the construction's phase
`s+4` 和 ends at phase `s+15`. It does not assert a connection to the
specific integer196.

## Resource accounting

The complete RIGHT-trim sequence is

```text
[1,1,0,1,1,2,0,1,1,1,0].
```

The central neutral counts are shown below. Inner entries are offsets
above `n`; each intermediate count is at least2.

| State index | Construction phase | Neutral count | Inner, s%12=0 | Inner, s%12=6 |
|---:|---:|---:|---:|---:|
| 0 | s+4 | q+4 | 3 | 3 |
| 1 | s+5 | q+3 | 3 | 3 |
| 2 | s+6 | q+3 | 3 | 3 |
| 3 | s+7 | q+2 | 3 | 2 |
| 4 | s+8 | q+2 | 3 | 2 |
| 5 | s+9 | q+1 | 3 | 2 |
| 6 | s+10 | q+3 | 4 | 3 |
| 7 | s+11 | q+2 | 3 | 2 |
| 8 | s+12 | q+2 | 3 | 2 |
| 9 | s+13 | q+1 | 3 | 3 |
| 10 | s+14 | q+1 | 3 | 3 |
| 11 | s+15 | q | 2 | 2 |

`SourceContinuation.inner_counter_return` proves exact inner-counter
return after the first ten steps. `CounterLedger` supplies every
intermediate source guard. `PhaseFourteenJoin.counter_step` appends the
phase14 zero-trim cost. The outer count is unchanged throughout.

The phase9 refund adds two neutral coefficients, as required by the
canonical `V3SourceConnection.Regroup.neutral_tile_regroup`: both
complementary copies are counted. The eventual eleven-step block still
spends four neutral coefficients 和 one inner tile.

## Source linkage reviewed

`OriginalSupply.original_supply` proves that the same original
`P=A++[16,4,7]` yields carriedBit1 和 an actual computed remainder
`M++[16,9,9]`, with bounded `M`. It invokes a finite suffix table whose
append-factorization lemmas keep the true normalization exit of every
full preceding prefix. The table checks both possible actual low carries;
it does not choose a future carry sequence.

`SuffixSupply.three_symbol_supply` derives all four
`PacketFourteen.LinkedCarries` from a suffix `[x,9,9]` with
`10≤x≤18`. The whole earlier bounded word remains arbitrary.
The later stem carries are normalization results of those same words.

`PacketFourteen.linked_packet_evolution` transports the exact suffixes

```text
[6,8,14] -> [14,13,13] -> [9,8,8]
          -> [18,16,13] -> [17,14,8] -> [13,13,14].
```

The final suffix is precisely `dual [4,5,5]`, so the actual nonstandard
phase14 RIGHT port is absorbed completely. `RightRun.phase2_data`
discharges the cap premise; `PhaseFourteenJoin.prefix_match` identifies
the complete outside prefix with the preceding actual trajectory.

`AfterRefundPort` 和 `LaterPort` derive the physical odd LEFT ports
from the original finite `U)-source condition. There is no fresh source
tile added to the later words.

The exact final cap is

```text
[12,7,5,4,8,6,6,7,4,5,5].
```

## Scope

This review found no specification gap in the complete-source joins,
neutral counts, linked carries, or ordinary-step ledger. Every statement
listed above belongs to the verified19-module commit.

The block is not a recurring source relation. Its outer-prefix condition
has not been renewed, its neutral stock decreases, 和 its inner stock
decreases at the last absorption. A future returning source, an all-time
nonpalindrome certificate, 和 a resolution of P196 remain unproved by
these results. The separately verified `SourceReentry` obstruction
excludes immediate reuse of one earlier source class with whole-V
recutting; it does not exclude arbitrary later transitions or P196.
