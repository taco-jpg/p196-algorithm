# Complete high-second / high-third actual history

## Statement and status

`TenThirteenSeventeenIncoming.actual196_ten_thirteen_seventeen_one_or_ten_three_step_frontier` starts with supplied actual[10,13,17,1+9c], c≤1,W≥5. It retains three SAME canonical nongrowing predecessors at unchanged width W, proves c=1 using the existing actual [1,6,14] lower bound, and records the terminal fourth column8.

Source22594bytes and expanded audit3155bytes are SOURCE_ONLY_UNCOMPILED. The full raw2461-byte type has eleven explicit audit arguments and all four complete type maps. Author and whole-returned checks are68/0. Genuine source/API review and native acceptance remain pending. P196 remains undecided.

## Same-history trace

| Row | Exact actual clock | Exterior | Low carries | Reflected carries |
|---|---|---|---|---|
| p | k−1 | [5,6,18,10+4c] | [0,0,0,1,1] | [0,0,1,1,c] |
| q | (k−1)−1 | [2,13,8,15+2c] | [0,0,1,0,1] | [0,1,0,1,0] |
| r | ((k−1)−1)−1 | [1,6,14,7+c] | [0,0,0,1,0] | [0,0,1,0,0] |

Every row has its complete Canonical fact, admissibility, overflow0, next-width equality, full next-column join and strict earlier-clock inequality in the public statement. Intermediate clock positivity comes from the SAME canonical row and its retained width before its predecessor is selected. No merely local profile is declared actual.

The growing alternative is explicitly excluded at each step. Both c0 and c1 remain in every paired-cell implication. The actual theorem then calls `ZeroArmHighSecondChainObstruction.actual196_one_six_fourteen_fourth_ge_eight` on that SAME r, obtaining8≤7+c. The retained c≤1 forces c1. The entire trace is returned unchanged, together with the explicit equality `columnSum r W 3 = 8`.

The predecessor clocks remain nested in the formal statement. No unsupported arithmetic shift or replacement of the canonical witness occurs.

## Scope

The lower-bound supplier is reused from exact source52b3f378f8e5dbf507dbbb3ea7f7a0ece4ad601f, with its complete audit and separate genuine report6756bb167ecb2793d77d7afbe47db61a9725a07d. That report is source/API evidence, not native acceptance.

The terminal [1,6,14,8] continuation is still a separate obligation. This theorem does not assert that [10,13,17,10] is impossible, that the entire high-second arm is excluded, or that the remaining profiles form a closed induction.

## Reuse and reproducibility

Nineteen utility/scalar/obstruction declarations are literal reuse. The only new scalar implications are one third-column equation and three correlated fourth-column equations. SCALAR_EVIDENCE.json retains seven bounded solutions across those four implications; both c choices remain until the actual lower bound. This is not a predecessor graph census or an orbit computation.

AUTHOR_INPUTS.json retains complete donor sources, accepted Foundation/Prefix text, whole T14 supplier source/audit/genuine report, actual immutable Git bindings, and the exact checker correction. The initial67/1 checker assumed the supplier audit used `:= by exact`; the actual complete audit uses a direct term. The corrected68/0 checker parses that returned formatting. Candidate source, audit and API were unchanged.

Run `node reproduce.mjs` to repeat the whole returned source/API and bounded-cell checks. The reproducer invokes no Lean, native workflow, original artifact or ref operation.
