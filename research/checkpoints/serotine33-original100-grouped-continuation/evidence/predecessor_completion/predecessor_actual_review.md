# Independent PredecessorActual source review

Reviewed source: P196/Direct196History100/PredecessorActual.lean

Source SHA256: `23423f25fbb6b7c476de305bacc73271f5bc1e2948b2e8c9fed575f1c8ca4a3e`

Verdict: PASS for read-only semantic, index, clock, and existing-interface review. This is not Lean elaboration, compilation, kernel replay, or an imported axiom audit. No source proof body was changed, and no native/checker launch or queue request was made.

## Explicit history definitions

Clock0100 computes every row from the same original p. Its width sequence is L, L, L+1, L+1, L+1. Its four carries are respectively taken on p at widthL; nextColumns p L at widthL; its next row at widthL+1; and the following row at widthL+1. The initial zero carry and subsequent100 suffix therefore use the intended alignment.

Clock1100 likewise computes all rows from the same original p. Its width sequence is L, L+1, L+2, L+2, L+2. The first and second actual additions overflow, followed by two actual nongrowth additions. The function nesting and width supplied to each nextColumns agree with that sequence.

These are explicit actual carry histories, not freely chosen binary labels or independently realized row words.

## canonical_0100_outer

The zero preceding carry identifies the first successor q with columnSum(output p)L by unfolding the already established nextColumns definition. canonical_next_no_overflow gives the canonical first numeric successor at orbit n1, with the same widthL. Rewriting by the function equality hq converts all three suffix carries without changing any subsequent width.

The palindrome at orbit n4 is identified with the third iterate starting at orbit n1 by the accepted orbit_add identity, where1+3 reduces to4. canonical_hundred_restrictions then returns the actual q outer bound10..13. The generic nongrowth predecessor theorem is applied to the original p, its actual preceding carry0, and that same q outer bound.

## canonical_1100_prefix

The preceding overflow identifies q with columnSum(extended p L)(L+1) using accepted overflow_eq_columns. canonical_next_overflow supplies the actual first canonical successor at widthL+1. The suffix theorem is therefore instantiated at W=L+1. Its next width W+1 is (L+1)+1, definitionally equal to L+2 for Nat addition; no alternative row or width is substituted.

The three rewritten suffix carries are respectively at widthsL+1, L+2, L+2, matching Clock1100. The same accepted orbit_add identity shifts the time4 palindrome to the suffix time3 criterion. The returned adjacent-pair condition is instantiated at index1: its previous index1-1 is0, and the canonical source widthL+1 contains both positions. The explicit original hL2:2<=L remains available for the generic preceding-second-coefficient theorem.

The first generic endpoint returns both original p0=9 and actual q0=10. Both are retained when applying the second-coefficient pullback, together with AllowedPair(q0,q1) from the same suffix source q. The six-value second-coefficient conclusion is a necessary prefix restriction, not a sufficient condition or an orbit-membership assertion.

## Actual196 clocks and generality

Both actual196 wrappers use Canonical(orbit196 t)dL and a palindrome at orbit196(t+4). Their final orbit_add rewrite supplies exactly Palindrome(orbit(orbit196 t)4) to the canonical theorem. No shift by3 is accidentally used at this outer wrapper, and no earlier palindrome exclusion is claimed.

The0100 result requires no width>=2 premise. The1100 result explicitly retains width>=2, as required by the generic second-position theorem. No implicit positivity, canonicality, terminal-carry, or earlier-time palindrome hypothesis was found missing from the stated results.

## Grouping discipline

The grouped source PredecessorCompletion contains the three generic preceding-row endpoints and these four canonical/actual endpoints. The only removed original source line is PredecessorActual's internal import of PredecessorScalarPhysical. Exact retained component payloads were compared byte-for-byte during grouping. The grouping manifest records original and grouped hashes, byte offsets, line positions, removed import text, and imported audit coverage. Text preservation checks are not a Lean proof gate.
