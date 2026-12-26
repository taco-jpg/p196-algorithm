# All-base extreme cuts are unreachable from the physical root

## Source and exact scope

The source is the physical-root paragraph of `results/obstructions/absorbing-lattices/all-base-extreme-uniform-isolation.md`. Its preceding unique-predecessor proof is already available in `P196.Obstructions.UniformTargets.ExtremeIsolation.Main`. This package proves the remaining propagation from a reached extreme cut back to the canonical position-0 root.

The statement is uniform in the radix `b >= 2`, temporal period `p > 0`, binary overflow stream, and positive spatial depth. There is no finite search or cap. The independent decimal uniform-cycle census in the final paragraph of the source note is not part of this package. Nonuniform SCCs and decimal Lychrel existence remain outside its conclusion.

## Actual physical-prefix semantics

`PhysicalPrefix b p width g` uses `MultiCounterJunction.TStep`, the original schoolbook position transition. Its coefficient at column `i` and time `t` lies in `0..2b-2`. For each column before the final cut, time `p` closes back to time `0`. Each of its `p` transitions is a literal `TStep` between the cut at `i` and the cut at `i+1`.

At position 0 the state is the existing `PaperRootRun.rootState`: low carry 0, high carry equal to the overflow bit, delayed high digit equal to that bit, and a false mismatch flag. The first coefficient at time 0 is positive, the canonical-numeral condition used in the source's all-zero-overflow exception. Positivity at every other time is not needed.

A target cut records exactly the ports relevant to the source argument:

| Cut | Low carry | High carry | Delayed upper digit when the overflow bit is true |
| --- | --- | --- | --- |
| Lower extreme | 0 | 0 | 0 |
| Upper extreme | 1 | 1 | `b-1` |

The mismatch flag and the delayed digit at non-overflow times are unrestricted. Consequently the conclusion also excludes targets whose irrelevant full-state fields differ from a chosen canonical representative.

## Proof map

| Module | Derived fact | Main endpoints |
| --- | --- | --- |
| `Prefix` | The actual root and transitions imply binary carries and bounded delayed digits. A literal transition gives the exact existing extreme-isolation entry, output coefficient, and input high carry. | `state_bounds`, `tstep_entry` |
| `Columns` | A whole temporal column gives a closed `PaperExtremeIsolation.Trace`; no trace is assumed separately. Unique predecessor traces force both the actual predecessor cut and every predecessor coefficient. | `column_trace`, `zero_column_predecessor`, `top_column_predecessor` |
| `Main` | Each extreme cut propagates backward through every preceding spatial cut. The lower case contradicts the positive first coefficient; the upper case contradicts the root's zero low carry. | `zero_cuts_backward`, `top_cuts_backward`, `no_zero_target`, `no_top_target`, `no_extreme_target`, `physical_root_unreachable` |

All endpoint names are under `P196.PaperExtremeRoots`.

For the lower target, the proof first propagates to cut 1 and applies the predecessor theorem to column 0. At temporal index 0 the first coefficient is then 0, contradicting its positivity. This argument covers the all-zero overflow stream directly, even though its projected root ports already equal the lower cut.

For the upper target, propagation reaches cut 0. Its low carry would have to be 1, whereas the actual canonical root has low carry 0. This also proves the stronger `no_top_target` statement at spatial depth zero.

## Verification and limits

All three modules compile under the pinned Lean 4.19.0 toolchain. The eleven registered endpoint axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`. The proof reuses the frozen all-base extreme-isolation theorem rather than repeating its monotonicity argument. A separate read-only semantic review checked the actual `TStep` bridge, the irrelevant-field projection, temporal closure, and the all-zero root exception.

This is a position-automaton theorem. It does not assert that every abstract physical prefix can be realized by an ordinary integer orbit, nor does it require such a converse realization to exclude a reached extreme cut. It imposes no condition on centre acceptance or on nonuniform lattice targets.
