# N152OddTails — exact terminal coefficients across both laps

**Label: LEAN-VERIFIED.** For the original decimal rec0/U20/V3 fixture,
`Width18 Q` and all152 original `edge152` acceptances imply the12 terminal
equalities below. The final return forces `(Q 0).getD 17 0 = 4`.
These are necessary conditions for a genuine two-lap seam, with no
assumption that `Q76=Q0`. No realizing seam is supplied.

## Exact exported table

The coefficient index is17, the final entry of the18-entry source seam.
The entries are raw pair coefficients in0..18, not canonical decimal digits
or digits of196. The public endpoint is
`N152OddTails.first152_terminal_equalities`.

| Phase `t` | `(Q t).getD 17 0` |
|---:|---:|
| 8 | 10 |
| 16 | 10 |
| 38 | 4 |
| 46 | 10 |
| 54 | 10 |
| 76 | 4 |
| 84 | 10 |
| 92 | 10 |
| 114 | 4 |
| 122 | 10 |
| 130 | 10 |
| 0 | 4 |

The table consists of the successor phases of the six odd moving cuts
7,15,37,45,53,75, followed by those same cuts plus76, reducing successor
indices modulo152. `exported_tail_table_eq` checks that the literal table
equals this construction; its length and phase/value bounds are also checked.

## Actual phase151 and phase152

The imported
[`N76MovingCutPorts`](../seam-period-76/moving-cut-controls/actual-moving-cut-ports.md) theorem `accepted_odd_cut`
uses two consecutive original local edges. Its low exits and successor
terminal are consequences of actual whole-source normalization. The current
package applies that existing theorem without repeating its scalar
arithmetic, window analysis, or moving-cut classification.

The first152 acceptances are lifted to all456 original absolute-phase edges
by the published [`N152CycleLift`](two-lap-cycle-lift.md) theorem. Seam lookup
remains modulo152 throughout. The local transport lemma then moves an edge
from phase `t+76` to phase `t` on exactly the same source and target lists;
the source coefficient bound comes from the original accepted family.

For the final odd cut, those actual edges are

```text
phase151: Q151 → Q0
phase152: Q0 → Q1.
```

They are transported to the phase75/76 pair required by the established
odd-cut theorem. Its successor terminal is4, yielding `Q0[17]=4`.
The phase75/76 pair in the first lap instead uses `Q75 → Q76 → Q77`.
Neither argument identifies `Q76` with `Q0`, substitutes a modulo76 seam
lookup, or assumes an independent carry stream.

`terminal_form` uses width18 to express each actual successor as its first17
entries followed by its index17 coefficient. The original two-edge theorem
therefore applies to the actual complete list. No target width, coefficient,
carry, modular residue, or numerical-model equation is independently inserted.

## Endpoints and verification

| Endpoint | Claim |
|---|---|
| `odd_tail_all_laps` | Each of the six odd cuts fixes its actual successor terminal in either lap. |
| `exported_tail_table_eq` | Literal12-row export equals the two-lap construction. |
| `exported_tail_table_length` | The literal export contains12 rows. |
| `exported_tail_row_bounds` | Every exported phase is below152 and every value is at most18. |
| `first152_terminal_equalities` | Every literal equality follows from `Width18` and all152 actual checks. |
| `initial_tail_four` | The return seam's index17 coefficient equals4. |

The original source compiled under Lean4.19.0 in1.374 seconds and passed
independent official `lean4checker` replay in0.615 seconds. Peak RSS was
450432KiB for compilation and 396320KiB for replay. Each invocation used one
CPU, an8GiB address-space cap, and 1200-second CPU/wall caps. All six printed
endpoints use permitted standard axioms; the two literal table endpoints
are axiom-free. No `sorry`, `admit`, `native_decide`, or custom axiom occurs
in the successful source.

The first elaboration attempt already proved the main all-laps result;
the later table projection needed explicit types for its coordinate
equalities. That failed source and log remain preserved. The final source
is unchanged through its successful compilation and replay. The public
adaptation changes an import path only.

The unchanged repository gate
`python3 tools/verify.py --changed 4e749102d354e653345b4df896197b280b109261`
completed **ALL CHECKS PASSED**: one build, one fresh official independent
kernel replay, and six permitted-axiom endpoint audits. It used63.009 seconds,
44.691 CPU seconds, and 469452KiB peak child RSS on one CPU with an8GiB limit.
The module is
[`N152OddTails.lean`](../../../lean/P196/SeamPeriod152/OddTerminalCoefficients.lean).

No solver was run for this result. The equalities leave the remaining
coefficients, complete physical compatibility, and return construction
unresolved. They supply no accepted seam, ordinary decimal Lychrel witness,
general nonexistence result, or decision about196.
