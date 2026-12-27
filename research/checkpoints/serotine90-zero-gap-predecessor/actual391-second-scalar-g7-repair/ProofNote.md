# Private scalar_g7 repair for the saved actual391 failure

The saved compiler stdout identifies the original source at line137, column2: `omega` did not close `0 < s8`. Its printed `sorryAx` observations belong to failed elaboration; they remain failure evidence, not accepted axiom audits. The repaired source has not been compiled.

The existing hypotheses say that `s0`, `s1` and `s2` are natural-number bits, and fix `s3 = 5`, `s4 = 0`, `s6 = 3`, `s7 = 0`. The two existing equations reduce to

\[
5+10s_0=s_5+3+s_1,\qquad s_8+10s_1=s_5+s_2.
\]

Thus, in integer notation used only to explain the natural-number equations,

\[
s_5=2+10s_0-s_1,\qquad s_8=2+10s_0-11s_1+s_2.
\]

The four cases are exhaustive because the unchanged hypotheses give `s0 ≤ 1` and `s1 ≤ 1`.

| s0 | s1 | Forced s5 | Consequence |
|---|---|---|---|
|0|0|2|s8 = 2 + s2, hence s8 > 0.|
|0|1|1|s8 + 10 = 1 + s2 ≤ 2, impossible for a natural s8.|
|1|0|12|s8 = 12 + s2, hence s8 > 0.|
|1|1|11|s8 + 10 = 11 + s2, hence s8 ≥ 1.|

The code changes only the failed private proof body. It derives the two bit disjunctions from existing hypotheses, splits the four cases, and uses ordinary `omega` within each case. No new premise, helper declaration, public theorem statement, import, option or audit is introduced. The complete original public proof suffix, including full5+5+0 imported callers, remains literal.

This is a source-level symbolic justification, not a native result. The first module's completed compile/replay/audit is outside this repair and must remain preserved for the later continuation. Its object, execution authority and all current cost accounting come from Root and the independent actual reviewer; this repair does not infer them from the failed second-module stdout.
