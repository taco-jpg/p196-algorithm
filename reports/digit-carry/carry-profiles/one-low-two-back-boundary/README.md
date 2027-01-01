# One-low two-back carry boundary

This module classifies conditional local carry profiles. It preserves the original namespace `P196.Direct196Nongrowth.OneLowTwoBackBoundary` and all declarations and proofs, while using the subject module path `P196.DigitCarry.CarryProfiles.OneLowTwoBackBoundary`.

## Exact scope

The scalar classification retains seven correlated rows for x, y, z, q and the three opposite carries. Under the additional lower bound 7 <= x and q = 9, only the stated (8,17,14) and (9,9,9) triples survive. The selected q in {10,11,14} cases remain separate. The actual-row endpoints retain admissibility, room, three nongrowth conditions, exact carry cuts, and the growing-predecessor match; they do not manufacture an actual196 caller.

| Endpoint | Explicit arguments |
| --- | ---: |
| `scalar_boundary_rows` | 17 |
| `strict_with_seven_lower` | 10 |
| `selected_boundary_rows` | 9 |
| `actual_boundary_rows` | 15 |
| `matched_eight_predecessor_lower` | 12 |
| `actual_matched_eight_strict` | 23 |

The [literal imported audit](../../../../reproduction/digit-carry/carry-profiles/one-low-two-back-boundary/ImportedAudit.lean) retains each complete original endpoint type and every argument, followed by its axiom query. The [original endpoint table](../../../../research/digit-carry/carry-profiles/one-low-two-back-boundary/original-verification/ENDPOINTS.json) retains the original literal types.

## Source and verification boundary

The [canonical source](../../../../lean/P196/DigitCarry/CarryProfiles/OneLowTwoBackBoundary.lean) has the exact original source identity: Git blob `139d6701dc53c4101444fd641a96917c2d38aa4b`, SHA-256 `296eb0bc699a74268615efed62b6e11f384d8645a07e0125d96b5cf4b0ec17fb`, 11946 bytes. Its single import remains `P196.Foundations.LychrelDigitSums`. The namespace and proofs are unchanged.

The [Root129 admission](../../../../research/digit-carry/carry-profiles/one-low-two-back-boundary/original-verification/admission.json) records the original local compilation, same-object replay and six full-type/axiom checks. Its original dependency and compiled-object identities remain historical. The current foundation differs from that admitted dependency only in two reproduction comments, but its byte identity is different. The canonical module path also differs. Neither fact transfers the old native acceptance to the current input set.

Coverage of the current placement is determined by the exact input identities and outcomes in the [current native verification receipt](../../../../docs/audit/lean_ci_verification.json), together with the [reproduction contract](../../../../reproduction/digit-carry/carry-profiles/one-low-two-back-boundary/verification_contract.json). This page does not assert a full-current verification result. The complete original source packet, including the preserved first-attempt failure and repair history, is retained in [source provenance](../../../../research/digit-carry/carry-profiles/one-low-two-back-boundary/source_provenance.json).

No unconditional return recurrence, center contradiction or claim that the orbit of196 never reaches a palindrome is asserted.
