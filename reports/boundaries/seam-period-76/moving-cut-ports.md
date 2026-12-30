# N76MovingCutPorts — actual moving-cut boundary constraints

**Label: LEAN-VERIFIED.** The ten moving cuts of the original decimal
rec0/U20/V3 N76 fixture impose the exact head and actual-carry conditions below.
At six odd moving cuts, two consecutive original accepted edges force the
low exit, successor terminal, and successor low exit. At four even moving cuts,
those edges exclude source terminal18 and bound the successor terminal by9.
The head restrictions also yield20 exact domains and 20 interval bounds across
both genuine N152 laps. A complete returning seam remains missing.

## Actual physical hypotheses

Every physical cut theorem assumes the existing
`MovingWall.mwedgeOK 10 (N76CycleLift.localEdge t Q Z) = true`.
Original pieces, moving trims, roots, bands, and normalization are unchanged.
The checker supplies each source coefficient's bound18. No independently
selected carry, saved model row, modular filter, or numerical verdict is an
added premise.

The cut statements have no seam-width premise. Their list forms `a :: A`,
`A ++ [b]`, and `D ++ [z]` identify the coefficient being projected without
fixing the width. These are raw pair coefficients, not canonical decimal
digits. The separate N152 head-export theorems explicitly assume `Width18 Q`
and all152 original `edge152` acceptances.

## Exact head and high-carry triples

For a source `a :: A` at phase `t`, the inward high carry and entire-source
high exit are the original quantities

```lean
h = (Agent120.Neutral.norm 10 A.reverse (highInlet t 0)).2
e = (N76CycleLift.seamHigh t (a :: A)).2
```

`N76MovingCutPhysical.accepted_left_cut` proves membership in the following
table from one original accepted edge.

| Phase | Permitted triples `(a,h,e)` |
|---:|---|
| 7 | `(8,1,0)` |
| 15 | `(11,1,1)` |
| 22 | `(6,0,0)`, `(6,1,0)`, `(15,0,1)`, `(15,1,1)` |
| 30 | `(0,0,0)`, `(0,1,0)`, `(9,1,1)` |
| 37 | `(8,0,0)` |
| 45 | `(8,0,0)` |
| 53 | `(9,0,0)` |
| 60 | `(9,0,0)` |
| 68 | `(7,0,0)`, `(7,1,0)` |
| 75 | `(6,0,0)` |

The inward bit is normalized from the entire actual reversed remainder.
The exit is normalized from the entire source. The alternatives do not
assert compatible remainders or a realizing cycle. The exact statement is in
[`PhysicalLeft.lean`](../../../lean/P196/Boundaries/Seam76/MovingCutPorts/PhysicalLeft.lean).

## Six odd cuts and the phase75 boundary

`accepted_odd_cut` assumes an original edge at `t` from `Q` to `A ++ [y]`,
followed by the original edge at `t+1` from that same list to `W`. It proves:

| Moving phase `t` | Actual low exit of `Q` | Successor terminal `y` | Actual successor low exit at `t+1` |
|---:|---:|---:|---:|
| 7 | 0 | 10 | 1 |
| 15 | 0 | 10 | 1 |
| 37 | 0 | 4 | 0 |
| 45 | 0 | 10 | 1 |
| 53 | 0 | 10 | 1 |
| 75 | 0 | 4 | 0 |

The first complete middle-window equality fixes the successor's final
coefficient. The next complete window supplies its final right-border test.
Both preceding carries come from actual whole-list normalization and are
bounded using the accepted sources.

Phase75 retains an actual phase76 edge. `next_phase_mod76` uses the existing
`localEdge_shift76_variable` theorem on precisely the same source and target
lists; `next_low_mod76` transports the corresponding actual normalization.
No phase76 seam is identified with a phase0 seam. The proof therefore remains
usable at a genuine second-lap boundary. See
[`PhysicalOdd.lean`](../../../lean/P196/Boundaries/Seam76/MovingCutPorts/PhysicalOdd.lean) and
[`OddGeometry.lean`](../../../lean/P196/Boundaries/Seam76/MovingCutPorts/OddGeometry.lean).

## Four even cuts

At phases22,30,60,68, `accepted_even_tail` derives the exact identity

```text
z = actualLowExit(A ++ [b]) + (b + 1) % 10.
```

The original high inlet is1. Reversed normalization supplies `(b+1)%10` at
the final column, while the low stream supplies its actual whole-source exit.
`even_next_low_zero` proves that the following actual odd stationary edge
forces its source low exit to zero. The proof keeps both normalized streams
and the full right border.

Combining those identities with the earlier scalar theorem gives
`accepted_even_cut`: from two consecutive original edges
`A ++ [b] → D ++ [z] → W`, the conclusion is

```lean
b ≠ 18 ∧ z ≤ 9 ∧
  (seamLow (evenPhases i + 1) (D ++ [z])).2 = 0
```

Both prefix carries are computed from the same actual source lists. These
statements appear in
[`PhysicalEven.lean`](../../../lean/P196/Boundaries/Seam76/MovingCutPorts/PhysicalEven.lean).

## Genuine N152 head domains and interval export

`N152HeadDomains.first152_head_domains` applies the first table's head
projection at phases7,15,22,30,37,45,53,60,68,75 and at each phase plus76.
The respective domains are

```text
{8}, {11}, {6,15}, {0,9}, {8}, {8}, {9}, {9}, {7}, {6}.
```

The second-lap proof transports each original accepted edge without changing
either seam list. In particular, phase151 retains its genuine target `Q0`,
while phase75 retains `Q76`. `Q76=Q0` is never assumed.

The literal20-row `exportedHeadTable152` is kernel-tied to that proof table.
`first152_head_bounds` supplies the corresponding20 literal interval rows:
16 singleton equalities and four conservative intervals. The intervals
`[6,15]` and `[0,9]` deliberately allow values between the two exact domain
members; they are weaker necessary constraints. No new carry pin is added.
The two modules are
[`N152HeadDomains.lean`](../../../lean/P196/Boundaries/Seam76/MovingCutPorts/N152HeadDomains.lean) and
[`N152HeadBounds.lean`](../../../lean/P196/Boundaries/Seam76/MovingCutPorts/N152HeadBounds.lean).

## Complete coverage and prior work

`moving_phase_iff` proves for every phase below76 that `seamMove t = 1`
holds exactly at the ten listed phases. Distinctness and the six-odd/four-even
partition are also checked. All fixed identities use the already-published
[`WidthFourFrames`](../../../lean/P196/Boundaries/Seam76/WidthFourExclusion/WidthFourFrames.lean)
equality. The frame definitions have no width parameter. No width4 case
enumeration or width4 exclusion proof is rerun or used as a premise.

Actual acceptance is connected to complete windows through the published
[`N76DeterministicSuccessor`](deterministic-successor.md) interface.
The genuine152-phase indexing and bounds reuse
[`N152CycleLift`](../seam-period-152/two-lap-cycle-lift.md).

Three standalone arithmetic modules had already been proved privately in
`P196_N76_MovingCutPorts_Private_2026-12-22.zip`. They are reused verbatim
apart from import paths; no new scalar-arithmetic discovery is claimed.
The new contribution discharges their original-checker integration
obligations and exports the resulting actual N152 head restrictions.
`norm_eq_actual` proves the private normalizer equal to the canonical
`Agent120.Neutral.norm 10` for every list and inlet. Physical conclusions use
that canonical normalization directly.

## Verification and remaining obligation

All11 modules compiled under Lean4.19.0 and independently replayed with the
pinned official `lean4checker`; all36 printed endpoints use permitted
standard axioms. Successful sources contain no `sorry`, `admit`,
`native_decide`, or custom axiom. The9-module physical integration used15.774
CPU seconds in successful build/replay invocations, with maximum peak RSS
493188KiB. The two head-export modules also passed source-matched compilation
and replay. Every invocation retained one CPU, an8GiB address-space cap, and
1200-second CPU/wall caps.

All elaboration failures remain retained privately. They concern selector
simplification, core list-lemma spelling, headD/getD normalization, and finite
existential decidability. One premature coverage build stopped at a missing
dependency before any proof ran. The final coverage statement uses equivalent
constructive finite-list membership. Original arithmetic sources are unchanged.

The public adaptation changes import lines only. The unchanged repository gate
`python3 tools/verify.py --changed 67a9d9ee8692f7e6f700e92b135c5784528cbca7`
completed **ALL CHECKS PASSED**:11 builds,11 fresh official independent kernel
replays, and 36 permitted-axiom endpoint audits. It used62.329 seconds,60.466 CPU
seconds, and 551320KiB peak child RSS on one CPU with an8GiB limit. Registry roots
are `PhaseCoverage` and `N152HeadBounds`, covering the complete11-module closure.

No returning seam, finite-width exclusion, decimal Lychrel witness, or
decision of196 is supplied. Compatibility across the remaining columns,
all phases, and the complete return remains the constructive obligation.
