# Exceptional Bad to full-Low reduction

**Status: verified conditional structural result only. No decimal Lychrel seed or actual ranking function is established.**

The original `FoldedDecimal.BadWord` has two alternatives. For the exceptional alternative (head raw coefficient 11, every raw column 0 or 11), the actual reverse-add step grows and every computed decimal digit is at most two. The next complete folded row, including its true center, therefore has every coefficient at most four, so it is full-Low.

Consequently:
* Every original Bad row is full-Low now or at the next true step.
* Eventual exclusion of full-Low along any one finite admissible original orbit implies existence of a decimal Lychrel number (the finite later seed is extracted using the original symbolic seed theorem).
* A natural-valued nonincreasing rank with strict descent whenever full-Low occurs is sufficient; it need not exclude the initial Bad row. **No such rank is supplied here.**

## Evidence

* Exact source Git blob: `78bcfddbc37db0a739576383b82c33485399ee76` (`ExceptionalToLow.lean`).
* Imports `FullLowFlatDescent` and the unchanged original arithmetic dependencies. No altered definitions.
* Worker replay: Lean 4.19.0, warnings as errors, exit 0, seven `#print axioms` endpoints.
* Independent parent replay: Lean 4.19.0 strict warnings-as-errors and official lean4checker PASS all seven endpoints. Only `propext`, `Classical.choice`, `Quot.sound` as applicable.
* No `sorry`, `admit`, or `native_decide`.

This reduction supports co-Büchi research (finitely many full-Low rows) in addition to direct all-time safety search. The existence question remains open in this checkpoint.
