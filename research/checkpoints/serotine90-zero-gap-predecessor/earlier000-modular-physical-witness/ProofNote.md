# Literal modular-compatible local000 witness

Status: source complete, native Lean verification pending.

The ordinary reverse-and-add chain is
1449702034 -> 5751781475 -> 11493653050 -> 16529292461 -> 32958585022 -> 55017170945.
The next value is109924342000.

Widths are10,10,11,11,11,11. Folded prefixes are[5,7,4], [10,14,9], [1,6,4], [2,12,9], [5,4,9], [10,9,9]. Terminal carries are0,1,0,0,0,1.

Let U=11493653050, V=16529292461, R=32958585022, G=55017170945, represented by the explicit decimal digit functions in the Lean source. The source asserts every active U->V, V->R and R->G coefficient map; all three widths are preserved. U starts[1,6,4], G starts[10,9,9], and the third-column reflected carry triple is(1,0,1). This is the v2=9, r2=9, g2=9 branch of the local000 third profile.

The two earlier rows supply the exact physical predecessor chain required by the new inverse lemmas. The [10,14,9] row has terminal carry1, low carries(1,1,1), reflected carries(1,0,0). The [5,7,4] row has terminal carry0, low carries(0,0,0), reflected carries(0,0,1). Complete folded rows and complete carry traces are also retained.

All six witness integers are divisible by11. Their mod9 residues are7,5,1,2,4,8. The Lean source ties these residues to the actual196 residues at ages18..23 using the accepted step_mod9 theorem, avoiding expansion of the large actual orbit. Each witness width satisfies k+11<=4W and2W<=k+7 at its corresponding age.

These are compatibility conditions only. The source has no assumption or conclusion equating any witness row to an actual196 iterate. It therefore obstructs an exclusion based solely on the displayed local prefix/carry conditions plus mod9, divisibility by11 and the general width inequalities. It is not evidence of actual196 membership, a palindrome occurrence, or a counterexample to P196.

The weaker earlier diagnostic is preserved separately:
57492000 ->57521475 ->114934050 ->165373461 ->329747022 ->550494945.
Its seed residue modulo9 is0, and modulo11 is5, so it lacks the stronger seed compatibility. The source retains its five numeric steps and final[10,9,9] folded prefix.

Verification method encoded in Lean: explicit decimal digit functions; finite digit bounds via Fin10/Fin11; Canonical numeral proofs; kernel decide for literal arithmetic; finite full successor maps; reuse of step_mod9 for the actual196 residue phases. No native_decide, new axiom, sorry or admit is used.

Duplicate check before construction: exact GitHub code search1449702034 on the repository's default branch returned no matches. The already held Foundation/Prefix/inverse/canonical-chain sources also contained no match. This is bounded duplicate checking, not a global absence claim.
