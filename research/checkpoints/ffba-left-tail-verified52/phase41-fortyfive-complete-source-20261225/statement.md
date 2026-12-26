# Complete actual phase41–45 maps

Source-only six-endpoint module. Independent review and this module's original native gate are pending.

| Edge | Actual low/high inlets | Source collar | Retained complete result |
|---|---|---|---|
| 41 | 1 / 1 | 10,10 | Q42=aligned Q41 1 1; both actual Q41 outlets1 |
| 42 | 0 / 0 | 2,2 | phase42Prefix Q42=Q43++[4] |
| 43 | 0 / 0 | 4,4 | Q44=aligned Q43 0 0; both actual Q43 outlets0 |
| 44 | 1 / 0 | 8,8 | phase44Prefix Q44=Q45++[16] |
| 45 | 0 / 1 | 16,16 | aligned Q45 0 1++[13+exitCarry Q45 0]=16::Q46 |

The last edge produces the same actual nonempty U with Q45=8::U, U.reverse at inlet1 ending0, and Q46=aligned U 0 1++[13+exitCarry U 0]. The terminal is governed by the real forward outlet. All five complete Accept statements and all three earlier full trace predicates remain in the physical endpoint.

Raw41/43 permit their legitimate empty input/output cases. Raw42/44 retain the full terminal even at empty input. Raw45 handles empty A before deriving its genuine nonempty U; the actual inlet1 is essential to that last nonempty proof.

The sole direct import55c350 has Root's original77670 compilation, official same-object replay and five in-module audits, as recorded in the copied original_result metadata. The old549 core remains unchanged, and no new accepted union is fabricated. The new source itself has no compilation, replay or audit result.

No head10 scalar join, general cycle obstruction, witness realization, active cohort mutation, or native execution is included.
