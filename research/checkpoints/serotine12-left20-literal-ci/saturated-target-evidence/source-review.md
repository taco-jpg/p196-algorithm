# Saturated LEFT20 target: source review

Status at this checkpoint: source review only. No elaboration, object replay,
or axiom audit for the new modules has completed yet. The verification
receipts, when produced, supersede this status.

## Mathematical specification

Let `P` and `P'` have length 20, let `t` be odd and moving, and suppose
the original physical LEFT acceptance relation takes `P ++ [9,9]` to
`P' ++ [9,9]`. Assume `P' = [x] ++ replicate 19 9` and
`tailNines P' = 19`. Write

- `l = (tableFrame (t % 76)).lowIn`;
- `c = leftCarry P t`, the actual total low carry;
- `P = [a,b] ++ B`, where `B.length = 18`;
- `k = exitCarry B.reverse (1-c)`.

The new forward theorem retains the existing physical inverse route:

```
Route (state ((b + (a+l)/10)/10) k) B (state c (1-c)).
```

It also keeps both actual leading outputs:

```
(a+l)%10 + (a+(b+k)/10)%10 = (tableFrame (t%76)).targetLeft.headD 0
(b+(a+l)/10)%10 + (b+k)%10 = x.
```

The first is the coefficient removed by the original moving crop. The
second is the coefficient retained in the same target word. The scalar
`k` is exactly the suffix reverse exit used in the route, not a separately
chosen port.

## Proof dependencies and steps

1. The already accepted `odd_target_suffix_route` gives the actual suffix
   of length `tailNines P' - move t = 18` and its exact ports.
2. The length of `P` makes the complementary prefix have length two.
3. The accepted private theorem `odd_aligned_window` is reused by its
   exact proof name. No replacement normalization argument is introduced.
4. `aligned_append` identifies the leading two outputs. Taking the first
   two entries of the exact aligned-window equality identifies those
   outputs with the original crop and `x`.
5. For the supplied physical trace target `z` and supplied `q.previous =
   none`, `GoodPredecessor` gives `z.run = 19`. `RealizesBoundary` and
   target length20 give the exact shape `[z.defect] ++ replicate 19 9`.
   The target index remains `(t+1)%228`, including the closing edge to
   row0; it is never replaced by a row modulo76.

## Converse review

The sibling converse source reconstructs all four original `Accept`
conjuncts from boundedness, this route, these two equations, and the
original high guard at

```
exitCarry (P ++ [9,9]).reverse (1-leftCarry P t).
```

`neutral_ports_iff` supplies the suffix output `replicate 18 9`.
`aligned_append` supplies the complete source output, and the original
moving target has exactly one target-left entry. The full high guard is
retained explicitly; the suffix route does not determine it by itself.

The characterization source simply assembles the two directions for
`x != 9`. Its right-hand side retains boundedness and the full original
high guard together with the route and both output equations.

## Scope

This closes the missing exact physical interface for a saturated target.
It does not assert a physical cap exists, replace an actual trace by a
projected graph cycle, classify all positive-gain edges, or settle P196.
The positive-gain predecessor pin and the inverse grammar are reused;
neither is rederived as new progress.

## First actual elaboration attempt and repair

The strict compiler command in `attempt02/verification.json` exited 1
after 915.2465570939994 seconds. The sole reported source error was the
`omega` step deriving `A.length = 0` inside `actual_saturated_target`.
The supplied target equality still used the literal index `(t+1)%228`,
while the length rewrite was indexed by the local definition `j`.

The repair explicitly changes that same supplied equality to

```
P j = A ++ [z.defect] ++ List.replicate z.run 9
```

before taking its length. The repaired source hash is
`06a178dbcb88a8c73a75896e691898240d9ca618e7049762b8782b9218037a98`.
Its source-only checkpoint is `repair01-source-only/`.

The failed log printed only the allowed axioms for
`odd_moving_target_nineteen`, but it printed `sorryAx` for the failed
adapter. Consequently the entire module remains unaccepted. No `.olean`
was produced, no replay or imported audit ran, and no local retry was
started. The repaired source awaits the root's isolated CI packet.

The original attempt source, actual log, command receipt, and exact
wrapper source are retained in `attempt02/` without modification.
