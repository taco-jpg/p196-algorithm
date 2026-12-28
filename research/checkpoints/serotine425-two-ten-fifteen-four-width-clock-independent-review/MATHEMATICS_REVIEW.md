# Outer SAME-history width/clock consumer: independent review

Status: **SOURCE_API_PASS_NATIVE_PENDING**. Current source 和 audit are fixed at `4a493b3f9284bb629461a42e5946b92384dd26ac`; neither was edited during this review.

## Scope 和 result

All four declarations were inspected: two private projections 和 two public endpoints. The main endpoint retains the full 2098-byte raw parent type, then appends exactly 209 bytes. The original 45 outer tuple items remain in order before seven new conditions. Raw source/audit types are 2307 和 239 bytes; each imported call retains the original nine arguments.

## Complete projection checks

The a0 supplier has 43 outer tuple items. Item 41 is `13 ≤ k`; the final item is the entire nested alternative. The reviewer parses only outer conjunctions/existential binders, leaving all witnesses inside that disjunction untouched. The a1b1 supplier has 60 outer items; its last two are `10 ≤ W` 和 `15 ≤ k`. Both private projection patterns match these actual complete interfaces.

## SAME actual predecessor

The full parent provides the SAME `q` at clock `((k-1)-1)`, width `L`, 和 `L+1=W`, with prefix `[10,4+9*a,3+9*b,9+9*c]`. Its existing `c=1` 和 `a=0 → b=1` facts are used directly. The proof never replaces `q`, its canonical witness, a carry list, or either full predecessor join.

| Retained branch | Actual supplier at SAME q | Consequence for original row |
|---|---|---|
| a=0, hence b=1 | 4efb actual `[10,4,12,18]`, clock≥13 | k≥15; inherited L≥9 |
| b=0, hence a=1 | Existing fae branch field | L≥11, k≥19 |
| a=1,b=1 | 256d actual `[10,13,12,18]`, width≥10, clock≥15 | L≥10, k≥17 |

Since `a,b≤1`, these cases are exhaustive. Natural subtraction at the actual clock causes no gap: `13 ≤ (k-1)-1` forces `k≥15`, while `15 ≤ (k-1)-1` forces `k≥17`. The common result is `L≥9`, hence `W≥10`, 和 `k≥15`.

For `W=10`, the unchanged equality `L+1=W` forces `L=9`; both a1 branches conflict with their stronger width bounds. Thus a0/b1 is selected. If `W≤11`, the b0 width bound would imply `W≥12`, so b1 is selected. The source makes no additional conclusion about a in this latter case.

## Preservation 和 limits

The return expression preserves every old canonical row, strict clock, admissibility fact, width map, column join, carry list, selection fact 和 boundary guard. The minimal endpoint unpacks all 52 returned items 和 projects only `W≥10` 和 `k≥15`.

The current independent structural/API checker passes **190/0**; the standard report contract passes **42/0**. Fourteen manual findings explain the complete mathematical review. Author52 和 the three completed dependency genuine suites are separately attributed 和 were not reexecuted. Historical upstream V1 authorship is disclosed; the current consumer belongs to Root95.

No Lean/native execution, numeric suffix, scalar enumeration, original log/parser, archive, opaque body, workflow, or ref mutation occurred. Current source/API approval is not kernel acceptance, an actual occurrence claim, or a resolution of P196.
