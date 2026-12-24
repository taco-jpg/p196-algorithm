# Necessary second-column correlations for the same physical history

## Verification status and scope

SOURCE ONLY; no native Lean execution, compilation, imported audit, axiom-output inspection, or replay has been performed for this new module. The complete candidate proof and an explicit imported-type audit are saved under sources/. All files remain excluded .lean.txt artifacts. This checkpoint does not activate a branch, alter an active Lean module or registry, or enter the previously frozen prospective ten-endpoint cohort.

The mathematical statement is necessary for an admissible physical three-step history. It neither asserts complete-word realization of any listed triple nor excludes the original 196 orbit. P196 remains unresolved. The generic 100 alternative (16,9,9) is deliberately retained; any later-history exclusion belongs in the parent's separate consumer with its additional hypotheses.

## Exact same-history statement

Put T = iterPairs q L 1, R = iterPairs q L 2, Q = iterPairs q L 3. Assume precisely Admissible L q, Q.2 0 = 11, and Q.2 1 = 9. No incoming carry clock is assumed.

The first endpoint asserts R.2 1 = 9 or R.2 1 = 14 and the following correlated necessary disjunction. The three clock entries are the actual recursively computed terminal carries of q, T.2, and R.2 at their own respective widths:

| Actual clock | Necessary (q 1, T.2 1, R.2 1) |
| --- | --- |
| 000 | (4,9,9), (7,14,9), or (8,17,14) |
| 010 | (2,4,9), (6,13,9), or (9,18,14) |
| 100 | (7,9,9) or (16,9,9) |

The second endpoint is the explicit projection R.2 1 = 9 or R.2 1 = 14 under the identical three assumptions.

The existing ClockCases theorem supplies the actual widths and outer coefficients before any second-column reasoning. Its common bound 3 <= L ensures that all three second coefficients exist. Its admissibility theorem propagates symmetry, coefficient bounds, and the even central coefficient at every row. No replacement inverse word is selected and no formal assumption treats a high carry as independent of its actual row.

## Exact physical equations used

Define emit(a,h) = a % 10 + (a+h) % 10, using the already accepted ScalarSupport definition.

For an admissible row v of width N >= 2 with terminal carry zero and v 0 <= 8, the original Foundation emission and carry-transition APIs give:

- v 1 <= 18; carry v (N-2) <= 1; carry v (N-1) <= 1.
- nextColumns v N 0 = 2 * v 0 + carry v (N-1).
- carry v (N-1) = (v 1 + carry v (N-2)) / 10.
- nextColumns v N 1 = emit (v 1) (carry v (N-2)).

For an admissible row v of width N >= 2 with terminal carry one, the original overflow emission and delayed high digit APIs give:

- The same coefficient and carry bounds.
- carry v (N-1) = (v 1 + carry v (N-2)) / 10.
- nextColumns v N 1 =
  (v 1 + v 0 / 10) % 10 + (v 0 + carry v (N-1)) % 10.

The two private source helpers bundle these existing APIs only. Their index equalities use natural subtraction with N >= 2, so overlap at short widths is retained. No parity inverse is applied to the neutral coefficient 9.

## Common last predecessor

The existing ClockCases classification gives R.2 0 = 5 and terminal carry zero for R, while Q.2 0 = 11. The nongrowth outer equation forces carry R.2 (R.1-1) = 1. Set c = R.2 1 and j = carry R.2 (R.1-2). The actual equations are

(c+j)/10 = 1,
c % 10 + (c+j) % 10 = 9,

with c <= 18 and j <= 1. The private last_second_cases proof uses omega on these exact equations to establish c = 9 or c = 14.

## Branch 000: reuse, with no duplicate scalar classification

ClockCases supplies T.1 = R.1 = Q.1 = L and all three actual terminal carries zero. The source first identifies the full row functions with the existing fixed-width OuterElevenSupport.T, R, and Q definitions. It then applies OuterElevenSupport.second_column_data, retaining every actual high carry.

After rewriting the final second coefficient to 9, those equations form exactly ScalarData a b c 9 h k j. Applying the existing scalar_support_iff yields its accepted twelve-tuple support. Filtering the final coefficient z = 9 leaves (4,9,9), (7,14,9), and (8,17,14). The source performs this filter directly; it does not rerun or copy the old finite classification proof.

## Branch 010: new mixed nongrowth/growth correlations

ClockCases supplies q 0 = 7, T.2 0 = 14, R.2 0 = 5; q is nongrowth, T is growth, and R is nongrowth. Let

a = q 1, b = T.2 1, c = R.2 1,
h = carry q (L-2), j = carry T.2 (T.1-2).

The nongrowth outer equation 14 = 14 + carry q (L-1) gives carry q (L-1) = 0. Its actual high transition and second emission therefore give

(a+h)/10 = 0,
b = emit(a,h).

The growth emission for T gives the correlated equation

c = (b+1)%10 + (14+(b+j)/10)%10.

The high term (b+j)/10 comes from the actual high transition of T. It is not an independent bit. The common last-predecessor argument gives c = 9 or c = 14. Since h,j <= 1 and (a+h)/10 = 0 implies a < 10, the new finite010 lemma checks exactly 10*2*2 = 40 scalar assignments by decide +kernel. The only resulting triples are (2,4,9), (6,13,9), and (9,18,14).

The saved scalar-equation-check.json contains the supporting finite calculation, including h and j; it is computational evidence only until the proposed kernel proof is compiled.

## Branch 100: new growing/nongrowth correlations

ClockCases supplies q 0 = 11, T.2 0 = 2, R.2 0 = 5; q is growth, T and R are nongrowth. Let

a = q 1, b = T.2 1, c = R.2 1,
k = carry q (L-2), j = carry T.2 (T.1-2).

The actual growth emission gives

b = (a+1)%10 + (11+(a+k)/10)%10.

For T, its nongrowth outer equation 5 = 4 + carry T.2 (T.1-1) forces that high boundary to one. Hence its actual high transition and second emission give

(b+j)/10 = 1,
c = emit(b,j).

The common last-predecessor argument again gives c = 9 or c = 14. With a <= 18 and k,j <= 1, the new finite100 lemma checks 19*2*2 = 76 scalar assignments by decide +kernel, yielding only (7,9,9) and (16,9,9).

This generic conclusion intentionally retains both alternatives. No earlier predecessor for q is assumed here.

## Public endpoints and audit

Module: P196.Actual196NongrowthAdjacency.OuterElevenNineSecondCorrelations

1. correlated_second_classification
2. last_predecessor_second_cases

sources/ImportedAudit.lean.txt spells out the complete input quantifiers, admissibility hypothesis, literal final coefficients, every actual terminal carry, every correlated triple, and the explicit second-coefficient alternatives. It does not rely on an opaque statement alias for its expected conclusions. Both the source and audit contain #print axioms for exactly these two public endpoints. Those queries remain unevaluated until a real native gate runs.

Source review found no sorry, admit, custom axiom, native_decide, unbounded heartbeat option, or placeholder proof. New source maxHeartbeats is finitely bounded at 8000000. The existing source headers in accepted dependencies may describe their old draft handoff; those historical comments do not replace the parent's recorded acceptance evidence.

## Exact dependency pins and continuation boundary

- New excluded core dependency: b0deb933e95839c8d87b1eecc97e0e11e2f5929c,
  sources/OuterElevenNinePriorClocks.lean.txt under research/checkpoints/serotine95-outer11-nine-prior-clocks,
  Git blob 7257001366561033c54b92ae8370c457e18452de,
  SHA256 35db3685d5f10cd6ce5d3abcad279df265e0fc84840c68fe95789b70f621c79c.
  Its two endpoints are themselves source-only pending the parent's native gate.
- Existing OuterElevenSupport source read at 3850813c9f393e121e4e33215ca5d97a58c1a74d,
  lean/P196/Actual196NongrowthAdjacency/OuterElevenSupport.lean,
  Git blob 43ff575884599b80f003ea4a2bb0412d2df5c6fd.
- Existing OuterElevenScalarSupport source read at the same commit,
  lean/P196/Actual196NongrowthAdjacency/OuterElevenScalarSupport.lean,
  Git blob f6745361f08bc78d53231d112426ad2567d40df6.
- Parent recorded accepted old support/scalar cohort evidence in workflow run 51668700440. This child performed read-only source/API inspection; no independent rerun or new mathematical credit is claimed for those dependencies.

The mathematical argument and full Lean candidate are complete at this checkpoint. The unresolved obligation is actual Lean elaboration/compilation, explicit-type imported audit, axiom-output validation, and the parent's required strict/official evidence gates. Native activation is outside this child's assigned source-only scope. No native error has yet been observed because no native run was attempted.
