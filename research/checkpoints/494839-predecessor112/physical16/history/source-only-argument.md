# V5 backward physical refinement at actual16

Status: Complete Lean source draft; compilation held during the coordinated import-pressure investigation. No new theorem acceptance or execution is claimed.

Current source: `c2d9657fd2d1b746c14711daaa022d42cc0460d8`, 7,833 bytes, SHA256 `632bda3a401cfc38fcfe268bbd08f266fe0bc9db3f4670f1cf82b1bac32997c0`.

Both proposed endpoints explicitly require width at least 12. The already-passed phase17 packet uses width at least 11. This refinement uses the actual16 source coefficient at zero-based index 11 和 the corresponding target17 coefficient at index 10.

The generic new cut assumes the actual Q16[10] is 5 or 14, Q17[10] is 4, 和 H17(11) is 0. It reconstructs the actual first twelve source cells, with B = Q16[10], C = Q16[11], eta = H16(12), 和 L the normalized low carry after the first ten source cells. The accepted normalization bound gives L at most 1. Because B is 5 or 14, (B+L)/10 = B/10.

The actual moving16 edge therefore gives

    (C+B/10)%10 + (B+(C+eta)/10)%10 = 4.

The retained public scalar `phase16_four_nine_witness`, instantiated at its algebraic parameter a = 2, gives B = 14, C = 9, eta = 0. This is a reuse of the existing pure scalar implication; the parameter a does not replace any actual row coordinate.

The actual source prefix then gives L16(12) = 1. The exact full edge has clock1 和 advance1, so the accepted `MovingNineTail.moving_nine_tail_impossible` applies at d = 12:

| Quantity | Exact value |
|---|---|
| Q16[d-1] = Q16[11] | 9 |
| L16(d) | 1 |
| H16(d) | 0 |
| H17(d-1) = H17(11) | 0 |

The original-hypothesis corollary reuses the passed V5 phase17 profiles 和 the retained original LOW/N12 eleventh theorem. If Q17[9] is 9 or 14, output Q17[10] = 4 forces H17(11) = 0. In those SAME original branches, the retained theorem gives Q16[10] in {5,14}. The generic physical cut then excludes output4.

Together with the passed phase17 table, this removes exactly the rows (Z,R,Y,X,H17(11)) = (9,14,9,4,0) 和 (14,9,9,4,0), leaving six profiles at width at least 12. The R4/Y9/X4/H17(11)1 profile remains outside this cut. The genuine X9 rows also remain. No whole V5 contradiction follows from this draft alone.

No forward-state enumeration, old proof compilation/replay, archive access, or new compiler invocation was used to prepare this source extension. The original moving-nine theorem 和 existing scalar witness are imported through the retained support object.
