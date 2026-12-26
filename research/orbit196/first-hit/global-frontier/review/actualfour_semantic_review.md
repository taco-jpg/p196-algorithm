# ActualFour static semantic and API review

Status: PASS for the inspected source. This is a source review only; native compilation, official kernel replay, imported axiom audit, and upstream acceptance are separate evidence. No proof gates were rerun.

The module binds all profiles to a canonical ordinary196 state at time `t`, using `q0 = columnSum d L`. Its four zero final carries refer to `q0`, `q1`, `q2`, and `q3`, where each successor is literal `nextColumns` at the same width. `hc0` identifies `q1` with the column sums of the actual output digits at `t+1`.

The private low criterion applies the accepted three-addition theorem at `t+1`. The next three final carries are exactly original `hc1`, `hc2`, and `hc3`. Reversing the accepted two-layer coefficient criterion on `q1` gives all coefficients of `q3` at most nine; the target time is `(t+1)+3 = t+4`. The fourth zero final carry remains present for the final palindrome equivalence.

The public composition with `three_nongrowth_small_iff` uses source `q0` and the calculated mirrored inlet sums from `q0`, `q1`, and `q2`, in the exact argument order of `TripleLowGuard`. Each inlet belongs to the same source index and reflection `L-1-i`. The weighted residue is consumed from the upstream definition.

The second endpoint only excludes a fourth-step palindrome once a failed calculated guard at an in-range position has been supplied. The module does not establish existence of such a position, a first-hit condition, or a global P196 verdict. No semantic or API mismatch was found.

The companion JSON records full source hashes and review limits.
