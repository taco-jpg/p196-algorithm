# Three-return quotient-separation control

Status: complete Lean source, UNCOMPILED. Excluded from the active two-module/six-endpoint clock gate. No numerical search or native process ran.

The source rows have w=z=x equal to the six-cycle 2,4,8,16,14,10,2. For source times 0 through 5, v equals that same coefficient and the preceding inlet is zero. The terminal row instead has v=11 and inlet=0. ThreeTailStep reads only target w/z/x, so that terminal source-port change does not alter any of the six asserted edges. The source quotient is zero at row0 and one at row6.

The finite certificate states the six original ThreeTailStep relations, all three visible returns, and unequal terminal/source quotients together. Its proof uses kernel evaluation over Fin6. It does not assert a physical realization, actual196 membership, original terminal saved-core exclusion, or any failure of the already accepted four-return consumer.

This control explains a concrete specification distinction: the proposed three-visible-return theorem has weaker premises than a theorem requiring quotient return, but its argument must not silently identify the original terminal quotient with the initial one. The existing source28872 correctly avoids that identification by concluding only interior rows.

Bounded novelty check: current default-branch search for three_visible returned no matches; quotient_return returned only unrelated Agent1 quotient-path modules. Retained local API sources and relevant Serotine4101/4203 messages did not provide this exact finite control. These are bounded checks, not a repository-wide novelty claim.
