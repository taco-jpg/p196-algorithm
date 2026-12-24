# Exact local carry simulation — independent source review

Status: **source/specification review pass; actual compilation, official replay, and imported audit remain separate gates**.

Reviewed source: `lean/P196/PaperRadixCarrySimulation/Basic.lean`.
Source SHA256: `2408af9be59d900223335bc7d5ebe62bccb6ba5758c9bf0c54f3fc1c277ff2bf`.
Original claim: `reports/REPORT_219.md`, section6A, equation(15).

## Scope correspondence

The Simulation structure retains every valid source column x,y<b and c<=1, bounded target digits, binary target carries, and injectivity on the entire source digit domain. It adds no restriction to the source carry language. The classification only asserts map equalities on those original finite domains.

The proof rejects constant carry maps through digit injectivity at0,1. Its identity branch preserves every digit by successor induction. Its complement branch uses the exact natural-number invariant digit(d)+d+1=B. Both use the actual wrap column(b-1,0,1), so no external affine slope or integer-subtraction premise is assumed.

The two converse constructors explicitly supply their maps. Complementation derives the output carry bound from x+y+c<2b before separating both possible output carries. The existence equivalence and binary-to-positive-decimal-block exclusion preserve the original radix/width conditions.

No mathematical gap or specification mismatch was found. The source contains no sorry/admit/custom axiom/native_decide and imports only Std. The unused target-bound assumption in the necessity proof is retained in the public contract and is harmless.

## Separate imported audit

`audit/ExplicitTypes.lean` contains eight explicit endpoint-type checks, including both actual Simulation constructors; four additional definitional checks fix the constructor digit/carry maps; eight fully qualified #print axioms commands cover the original endpoints.

No Lean process was launched and no main source was modified by this reviewer. This review does not itself establish successful compilation or kernel replay.
