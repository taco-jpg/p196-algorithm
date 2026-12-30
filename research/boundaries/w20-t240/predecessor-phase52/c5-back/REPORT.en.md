> **English reading copy.** This copy uses the [incoming English text](https://github.com/taco-jpg/p196-algorithm/blob/ba02828ee963ea1b3c20beab4d38ecb456b876a6/research/checkpoints/494839-predecessor52/c5-back/REPORT.md). The [preserved original](REPORT.md) retains its exact source bytes and verification bindings. Status statements, commands, and code paths below describe that historical checkpoint; this reading copy does not assert acceptance of the current migrated tree.

# Shared sixth-column restrictions for the C5 source48 branch

Status: PENDING CANONICAL VERIFICATION

## Original actual-row hypotheses

The two-module package uses the original `capsB width rows = true`, an independent offset `b ∈ {0,80,160}`, and the exact actual48 five-prefix `[7,3,14,10,5]`. Write `Q_s = rows[b+s]` and `H_s(k)` for its actual high suffix-normalization carry. No phase53 forward law or replacement carry is assumed.

The accepted head theorem supplies actual47 head13 and actual46 head9. Generic bounded physical equations then force

- `Q_47.take 5 = [13,1,7,5,2]` and `H_47(5)=1`;
- actual46 second11, third5 or14, fourth0 or9, and fifth2 or11;
- actual47 sixth at most12.

The actual46 constraints are necessary coordinate restrictions; their Cartesian combinations are not asserted to be realizable. Width5 is ruled out by the SAME actual47 fifth2 versus its established scalar-tail values4,16,10 at the three independent offsets. Therefore the six-prefixes used below are in range without a separate width premise.

## One shared sixth coefficient per row

Set `v=Q_47[5]`, `w=Q_48[5]`, `c=H_47(6)`, `d=H_48(6)`, and `r=Q_49[4]`. The actual carry recurrence and the two physical edges give

```text
(v+c)/10 = 1
w = v%10 + (v+c)%10
r = w%10 + (5 + (w+d)/10)%10
v ≤ 12, w ≤ 18, c ≤ 1, d ≤ 1
```

Under the additional original-row condition `r=5 or r=7`, these equations retain exactly the following necessary alternatives.

| Actual49 fifth | Actual47 sixth | H47(6) | Actual48 sixth | H48(5) |
|---:|---:|---:|---:|---:|
| 5 | 10 | 0 | 0 | 0 |
| 7 | 11 | 0 | 2 | 0 |

The moving edge initially permits sixth `w=11`; the preceding actual46 bound excludes the larger `v` required to produce it. The `v=9,c=1,w=9` wrap branch is also incompatible with target fifth5/7 for this C5 prefix. The final conclusion does not assign `H48(6)` or any target49 carry.

## Lean interfaces and scope

`Terminal48C5BackFinite.lean` contains four symbolic implications: the two predecessor restrictions, the earlier sixth bound, and the adjacent-edge classification. `Terminal48C5Back.lean` exposes `caps_phase48_c_five_history` and `caps_phase49_c_five_sixth_branches`. They instantiate the accepted `caps_window_partial_edge`, `caps_scalar_tail`, `caps_head_bulk_except45`, and exact same-row carry recurrence.

The six registered endpoints use only bounded symbolic equations and the established literal ports; no22/58-row census, solver, constructor or native payload is introduced. This is a necessary restriction for the displayed C5 source, not a full C5 exclusion, a cap witness, or a resolution of P196. The existing verified source tree and frozen23/50 packets remain unchanged.
