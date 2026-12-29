# Exact decimal joins for terminal-cell conflicts

Decimal P196 is open. This checkpoint audits the gap between a failed learner and a counterexample on the orbit of 196. It is outside the active build and registry. No accepted theorem was rerun for credit.

## Result

In namespace `Fusion196.ExactJoin`, a `Row` consists of a width and an admissible symmetric decimal column map. Its `amount` is the **next** ordinary integer. The starting row represents 196 and its amount is 887.

* `ExactJoin.lean.in`, `cell_join_iff`. At an equal learner cell, the expected and selected rows have equal amounts exactly when the selected row represents the required current integer. Center presence fixes width parity. Equal step values force widths to differ by at most one, so those widths agree. The fixed-width inverse then recovers every active column without fixing the original digit split. This uses the existing `Agent105CrossWidth9df76b.equal_step_widths_close` and `ReverseAddInverse.same_width_step_eq_iff_pair_sums`.
* `GuardedRows.lean.in`, `conflict_iff_selected`, `selected_scan_iff`, `selected_bad_iff`, `fixed_trace_iff`, `time_exact`. A relative terminal conflict has a list of individually witnessed guarded rows. The scalar comparisons are necessary and sufficient for these rows to follow a single decimal orbit. For an abstract cell trace the choice of rows remains existential. With a proved stable guard, a palindrome after exactly k+1 additions from 196 is equivalent to some consistent bad list of k+1 rows, including the terminal input. Earlier hits are unrestricted. A failed comparison only excludes the selected realization.
* `SwitchControl.lean.in`, `guarded_switch` and `false_conflict`. An explicit first-letter learner and stable width-at-least-three guard admit a three-row bad path. At the last join, [6,13] and [6,7] have the same width, first coefficient and absent center. Their amounts are 7436 and 6776. No consistent three-row bad representative exists, even with other choices of rows. The accepted finite non-hit bound supplies the time-three check. `parity_needed` separately exhibits the ambiguity from omitting center presence, using 56 and 110.

This preserves the existing negative-certificate arguments. A relative conflict still refutes that completion. It does not establish a palindrome on the original orbit. The remaining proof obligation is the all-time exclusion of consistent conflicts, or one genuine hit.

## Evidence and reproduction

Base `24312e308a8bac32b6d3105f1531c98e688690c3`, Lean 4.19.0 (6caaee842e94), official Lean4Checker `e11f65c651edd58d68ba260015d2bfde5102cd7f`. `provider/RelativeMask.lean.in` is the unmodified concurrent relative-mask provider with source SHA-256 `8636f2bb642bc670ff428bf425866b167490b52f6b0fa13a0f4e4059aece6ac1`. Its exact object is included. The provider was borrowed read-only, without a second replay. See `dependencies.json` for transitive active inputs and original object hashes. Missing prerequisite objects were restored from unchanged sources. Original failed elaborations and the first missing-import layout error remain in `attempts/` and `receipts/`.

Each of three new modules compiled, passed official replay on the same object and passed imported statement and axiom inspection. All 22 endpoints depend only on subsets of propext, Classical.choice and Quot.sound. Command lines, elapsed times, complete diagnostics and source and object digests are in `receipts/`. Paths in the published receipts use `$WORKSPACE` for the shared workspace. Accepted objects are gzip-compressed and base64 encoded. This is module-level verification. No active-tree integration or full repository acceptance is claimed.

Run `sha256sum -c SHA256SUMS` from this directory. For isolated reproduction set `P196_OBJECTS` to the Lean import directory containing the exact compiled base dependencies in `dependencies.json`, set `CHECKER` to the pinned executable and invoke `bash reproduce.sh`. The checker verifies new modules only. Independent builds may change object metadata.
