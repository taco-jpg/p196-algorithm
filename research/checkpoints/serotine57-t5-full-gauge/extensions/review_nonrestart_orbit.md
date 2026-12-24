# NonrestartOrbit static review

Source: `NonrestartOrbit.lean.txt`, SHA256 `b39d31647c735a887690e04eaa356e1580f8362e6db2d2dc4c1a80bd182d12c9`.

Static result: PASS. Native execution, compilation, official replay, 和 imported axiom audit remain pending; this is **SOURCE_ONLY**.

`familySource_no_five_restart_at_nine` correctly rewrites the original ordinary orbit at time nine using `familySource_ninth_state`. Both sides then contain the same positive repunit factor `10^(h+1)-1`. Accepted `Nat.eq_of_mul_eq_mul_left` identifies the actual quotient `88*10^(h-1)+22` with the arbitrary proposed quotient `r`. Rewriting the `FamilySource (h+1) r` hypothesis by that equality contradicts `next_exit_no_full_five_source h hs.1`.

The result handles every realization of the specified complete signed-word family at exponent `h+1`, with both parities covered. It keeps the original source 和 original time nine; it makes no claim about another exponent or an arbitrary five-addition return outside this family. No concrete API blocker was found. The initial four-module gate is unaffected.

## Guarded-continuation extension

Extended source SHA256: `e7b054e29b506a54b5625c2ca0c21022ab8a5d6b6c8098b83275299798e0020b`. The time-nine theorem is unchanged. The added `familySource_no_five_source_during_guarded_continuation` 和 `familySource_no_five_restart_during_guarded_continuation` also pass static review.

For `j=4`, the accepted original-time identity at `5+4` is definitionally the required time-nine identity. For `j<4`, the successor quotient is still guarded at the same exponent. Hypothetical full-family membership instead gives a strict ordinary threshold crossing by `familySource_exits_guard`. Rewriting with accepted `guarded_step` 和 cancelling the strict product inequality yields `10^(h+1) < quotientStep (...)`, contradicting the next guard's strict upper bound. No extra positivity premise is needed by `Nat.lt_of_mul_lt_mul_left`; the strict product inequality itself suffices.

The final consumer cancels the same positive repunit factor to exclude an arbitrary proposed source at each original time `5+j`, for `j≤4`. Thus the scope is every actual guarded continuation state from original times five through nine, for either parity, at its unchanged exponent `h+1`. The existing finite chain is consumed without reconstructing its arithmetic. Native executions remain zero; acceptance remains pending.
