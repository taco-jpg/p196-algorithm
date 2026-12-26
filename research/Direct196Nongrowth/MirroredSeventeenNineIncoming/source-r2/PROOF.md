# Exact unfolding repair for mirrored E17/A9

The actual original compile failed at the finite-case tactic with seven errors at line126. No object, replay or audit was produced. The complete original failure is preserved in d98927d625282d8a49329ebec7c886810a0fb6eb; original log1/archive0 intake is closed.

The only current source change inserts `all_goals unfold MirroredSeventeenRows` immediately before the existing `all_goals first | decide | omega`. It makes the same closed seven-row proposition explicit for the ordinary kernel decision procedure. All private statement types, the predicate, all33 public arguments, the entire public proof, both accepted private copies and the full3630-byte imported audit remain literal. The inverse substitution reproduces the complete original source exactly. The original210+17 review remains evidence for its original bytes; this delta has a separate author review and requires independent review and a new actual Lean run.

No new model enumeration, assumption, recurrence, original196 exclusion or native success is claimed.
