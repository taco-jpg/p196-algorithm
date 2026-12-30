> **English reading copy.** This is a translated presentation of [the preserved source](PUBLICATION_SCOPE.md). Historical identifiers, paths, evidence, status, and limitations retain their original meaning; this reading copy does not revalidate them.

# Scope audit for the preceding X07 checkpoint

The completed literal-return batch is exactly 68 formulas at linked repeat counts 3 and 4: 21 UNSAT, 47 timeout/UNKNOWN, zero SAT. Each UNSAT result concerns that finite formula, including the repeated-word shape, end lengths, increment, charge restriction, first-step overflow, and actual-digit safety conditions. It does not exclude a template with a higher valid starting threshold.

The earlier pair-return runs changed constraints during exploration. Keep `historical_pair_runs.json` separate from the final relaxed implementation. Do not label its stricter UNSAT outputs as executions of the final model.

Suggested correction to the final paragraph of the earlier `REPORT.md`:

> The existing theorem rules out restarting either specified return family at the very next guarded exit after the known three-step or eleven-step return. Other return families and indirect compositions remain open.

This is more precise than “the known returns remain noniterable,” which could incorrectly suggest that all indirect compositions have been excluded.

For the final 72-step run, exit code 137 records termination by SIGKILL without a solver decision. The underlying kill cause was not established. Describe it as a killed/incomplete run; do not assert a proven out-of-memory cause.

The five-pair forward invariant experiment used an overapproximation allowing both unseen carries. Its empty universal safe subset does not classify actual trajectories. The exact output-digit mismatch guard correctly allows all-even pairwords; the separate odd-coefficient guard is only sufficient for nonpalindromicity.

No all-time decimal result, Lean theorem, or accepted decimal witness was obtained by those attempts. Publication of the search software and accurately bounded outcomes should retain this status.
