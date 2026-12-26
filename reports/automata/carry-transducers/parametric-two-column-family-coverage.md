# Agent16 two-column family: exact Lean coverage

Source: [Agent16F2TwoColumnFamily.md](../../nondecimal/rooted-exterior-schedules/power-of-two-overflow-two-column-paths.md), the complete all-parameter construction and distinctness theorem.

## Public statement

`P196.PaperParametricTwoColumns.four_distinct_two_column_paths` assumes only `r>=1`. It returns a duplicate-free list of four `PaperRepeated101100Exterior.ActualPrefix` records, each with base `2^(r+1)`, temporal length `2r+4`, spatial width exactly two, and the literal overflow schedule `1 0^r 11 0^(r+1)`.

Every record already contains coefficient bounds for every temporal position including the endpoint, temporal closure for both spatial columns, all actual `MultiCounterJunction.TStep` transitions, the original canonical source state, and positivity of the first coefficient. The two parameters are exposed as the high carries at spatial cuts one and two at time zero. This proves distinctness of actual path data, rather than distinct labels attached to a single path.

## Literal source formulas

The first coefficient trajectory is

`[b] ++ [2^t-1 : t=1..r+1] ++ [b] ++ [2^k : k=0..r]`,

with carries

`[m] ++ [1]^(r+1) ++ [m] ++ [0]^(r+1)`.

`first_run` imports this actual history from the frozen PaperParametricRoot construction. `first_ones`, `first_middle`, and `first_powers` derive its printed coefficient formulas by exact temporal splitting and binary zero-run identities. The first successor has low carry one precisely at times zero and `r+2`; its high carries are the specified carry list; its three used overflow partner digits are `(m,0,m)`. `port_initial`, `port_ones`, `port_middle`, and `port_tail` prove these facts from the actual output-port function.

`SecondData.lean` defines both second-column coefficient words by the source's piecewise formulas, with the final value set equal to the first value. It also defines the exact two carry lists through their equivalent indexed conditions. For `m=false`, the first coefficient is `b-2`, the next `r+2` coefficients are `b-1`, and the tail is `0,2^1-1,...,2^r-1`. For `m=true`, the first coefficient is `2b-3`, the next `r+2` coefficients are `b-1`, the next `r` are `2^1-1,...,2^r-1`, and the last is `b-2`.

`second_bounded` proves all pair-coefficient bounds. `second_tail_next` proves the complete zero-overflow tail update, including the final temporal wrap. `second_source_step` combines the initial, constant, reset, and tail cases into every exact local transition. No recurrence or carry inequality is assumed by these theorems.

## Both semantic bridges and scope

`firstColumn` and `secondColumn` contain complete source `PositionColumn` records, including valid input and output ports. `two_position_edges` exhibits their composition from the canonical root.

`sourcePrefix` assembles the entire width-two data. `actualPrefix` uses the existing proved `SourcePrefix.toActual` construction to restore every omitted nonoverflow partner digit and derived mismatch flag. The `actual_first/second_coefficients` and `actual_first/second_carries` endpoints show that this lift retains the literal words and every specified high carry.

`actualPrefix_injective` and `four_distinct_two_column_paths` prove that all four choices `(m,f)` yield distinct complete actual paths. The list is an explicit family of four paths, not an exhaustive enumeration of all possible width-two paths. The source does not assert any longer spatial continuation, reachable SCC, actual periodic center, ordinary integer orbit, or Lychrel result, and neither does this package. Finite independent controls are not proof inputs.

## Verification

All six modules compile with Lean4.19.0 and Std. Independent replay checks every new module with `lean4checker`; Main lists all18 registered endpoints for axiom inspection. Only the standard permitted axioms occur, and no admitted proof, native evaluation proof, new axiom, or finite parameter cap is used.
