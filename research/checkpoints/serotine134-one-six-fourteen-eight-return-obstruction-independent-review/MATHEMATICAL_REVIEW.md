# Task33 source/API review

Status: SOURCE_API_PASS_NATIVE_PENDING. The complete current source and imported audit were inspected. This review does not claim Lean compilation, native acceptance, a prefix occurrence, or a resolution of original196.

## Exact reviewed material

- Source/audit origin: e655c30867c3139a776cac8c593e91aa14cd0bb2.
- Author final: 75df2ee2a92fd9753a28a914f665c07f93973883.
- Module: P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction.
- Four raw types: 181 / 192 / 220 / 218 bytes.
- Explicit callers: 7 / 8 / 9 / 9.
- All four public/raw/imported/raw-imported type maps match the complete source and audit.
- Thirteen complete utility declarations are literal Task31 reuse. Their prior genuine review is retained separately.

## Scope and actual-row transport

The supplied row always has a complete Canonical representation of orbit 196 k and width W≥5. The accepted numeric width interface gives 2W≤k+7, proving k>0 before a predecessor is selected. The predecessor utility constructs a canonical representation of orbit 196 (k−1), then uses representation_next, decimal-length uniqueness, and value_injective to join every successor column to the supplied row.

All physical inverse lemmas are applied to that same selected columnSum. In a nongrowing branch, nextWidth identifies the predecessor width with the current W. No independently chosen local row is inserted into a canonical history.

## The [2,13] upper bound

A growing incoming row with outer output 2 has source head 11 and low carry 1. Its delayed contribution to the second output is at most 2, while the other remainder is at most 9; output second 13 is impossible.

The remaining nongrowing predecessor is at clock k−1 and width W. Its first two zero/zero cells yield source prefix [1,6], low carry 0, and reflected carry 1 at the third cell. The complete seven-caller actual OneSixHighThirdIncomingBound API applies to this exact predecessor and gives source third x≤15.

The paired cell has

    a = floor(x/10), 1 = floor((x+b)/10),
    y + 10(a+1) = 2x+b,  a,b∈{0,1}.

For a=0, the reflected condition forces the retained x=9,b=1 wrap and y=9. For a=1, x≤15 gives y≤11. The local boundary x=15,a=b=1 gives y=11, so the stated ≤11 bound is preserved exactly. These are necessary scalar equations, not assertions that those local cells occur in orbit196.

## The [10,5,18] obstruction

Both final-carry branches are considered.

In the growing branch, outer output 10 forces head 9, low carry 0 and reflected carry 1. Second output 5 and the reflected quotient equation then force source second 15. The third delayed contribution is at most 6 and the other remainder at most 9, excluding output 18.

In the nongrowing branch, the first two outputs fix cuts 0/1 at the third cell. The resulting NgCell(x,0,1,18,a,b) has no solution with x≤18 and binary carries. This proof uses no fourth-column premise.

## The [5,7,9,4] intermediate obstruction

For growth, outer output 5 fixes head 14 and low carry 1. The second scalar keeps both a=0 and a=1, yielding source second 2+9a. The third scalar keeps all a/b combinations, yielding source third 7+9b. For binary b,c, its delayed fourth contribution is

| b | c | (7+9b+c) mod 10 |
|---|---|-----------------|
| 0 | 0 | 7 |
| 0 | 1 | 8 |
| 1 | 0 | 6 |
| 1 | 1 | 7 |

It is always greater than 4, excluding the growing branch.

The nongrowing branch yields source prefix [2,13,14]. Its exact actual lift preserves the predecessor width W and canonical clock k−1. Applying the new [2,13] upper bound to that same row contradicts its third column 14.

## The [10,14,18,9] actual history

Growth with outer 10 gives a second output at most 9, excluding 14. The nongrowing zero/zero cells recover [5,7,9,4]. The actual history used in the proof is:

| Row | Actual clock | Width | Selected prefix |
|-----|--------------|-------|-----------------|
| Supplied row | k | W | [10,14,18,9] |
| Immediate nongrowing predecessor | k−1 | W | [5,7,9,4] |
| Next nongrowing predecessor | (k−1)−1 | W | [2,13,14] |
| Predecessor used inside the bound | ((k−1)−1)−1 | W | [1,6,...] |

Each selection proves its own positive-clock premise from the canonical row and W≥5. Each width equality comes from that selection's nongrowing status and exact nextWidth join. The proof does not conflate nested clocks or replace any row with an unrelated witness.

## Both Task32 branches

The complete consumed Task32 type retains W≥6 and one canonical predecessor p at clock k−1 and width W−1, with:

- prefix [10,5+9a,18,9], a≤1;
- low carries [0,1,a,1,1];
- reflected carries [1,a,1,0,0];
- growing status, exact nextWidth and every forward column join.

Task33 extracts this exact p once. If a=0, its [10,5,18] prefix invokes the low-second obstruction. If a=1, its [10,14,18,9] prefix invokes the high-second obstruction. The same hcanP and width W−1 are used in both calls; W≥6 gives the required W−1≥5. Neither a branch nor an original caller premise is discarded.

The reflection and central-overlap conditions remain within the same Admissible/columnSum premises. Scalar case tables do not assert independent realizability.

## Dependencies and limits

Accepted Foundation and Prefix source interfaces are reused without executing their proofs. Task31's authenticated genuine report supplies the prior utility review.

The whole-module OneSixHighThirdIncomingBound review is authenticated at report 5fcbb6ba3c90d554f59af21fddeb9a0d251a9cd4 / final ace467d149c0a4b438f077b37d015d724a71da17. It remains native pending.

Task32's complete current source and imported contract have been read and matched. Its separate whole-module genuine review is Root-owned and pending in this review snapshot; this consumer review does not promote that status.

The current checker passes 143 independent source/API/custody/local-scalar checks. The author's 64-check suite was read as author evidence and not executed. A reviewer-only metadata normalization omission produced an initial 142/1; its exact correction is retained in REVIEWER_QUALIFICATION.json. There was no candidate correction.

The source, audit, and all proof/type bytes remain unchanged. Lean parsing, strict compilation, same-object replay, and imported axiom checks remain future native obligations.
