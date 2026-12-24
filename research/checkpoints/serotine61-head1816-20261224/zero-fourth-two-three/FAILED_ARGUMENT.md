# Withdrawn preliminary bound

Status: mathematically false; no exclusion of returned fourth2 or3 has been established.

The proposed implication was:

`s <= 18`, `k <= 1`, `(s+k)/10 = 1` implies
`(s+1)%10 + (s+k)%10 = 0` or `11 <= (s+1)%10 + (s+k)%10`.

Counterexample: `s=11`, `k=1`. The actual reverse carry equals1, while the output equals4. The complete physical four-edge witness already saved in `../zero_nine_suffix/PhysicalWitness.lean.txt` realizes this exact pair: phase73 source fifth11 produces phase74 fifth4.

For10 <= s <= 18, the correct expression is `2*s+k-19`, not `2*s+k-9`. The preliminary argument dropped one decimal subtraction. The attempted exclusion source write was interrupted before dispatch; no such source entered an accepted or pending gate. The literal counterexample has a Lean version in `Counterexample.lean.txt`.

No new search was performed to identify this error. The parent supplied the concrete objection from the same saved physical witness. This failed direction must not be reused as a theorem or a reduction of the saved opening support.
