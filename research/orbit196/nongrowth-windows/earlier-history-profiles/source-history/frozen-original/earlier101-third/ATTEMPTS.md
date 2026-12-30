# Preserved native attempts

- The uncompiled scalar draft is retained exactly under attempts/uncompiled_scalar_draft.lean.in and was published as explicitly incomplete in commit76031b79ca503c4b827aa9937b6993a8f03a7cb4. It is not an established result.
- Compile01 used the complete physical/canonical module but attempted direct quotient-to-table arithmetic. It failed at the scalar disjunction proof in14.583s. No object was emitted. The temporary sorryAx shown after those tactic errors is a compiler diagnostic for failed declarations, never an accepted proof.
- Compile02 added the explicit d<=8/d=9/d>=10 source partition but still sent the entire eleven-row disjunction through arithmetic. It ended with SIGKILL after71.321s and no diagnostics or object. The cause is unexplained; it is not recorded as a declared timeout or successful verification.
- Compile03 retains the same statements and physical bindings. Small scalar consequences select the appropriate rows; substitution and simp build exact table membership. Native outcome is recorded in logs/compile03.json.

Every exact source attempt, started record, completed native receipt and log is retained. No accepted dependency was changed or replayed.
