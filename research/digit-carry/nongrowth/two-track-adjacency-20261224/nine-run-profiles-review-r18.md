# Independent source review by Serotine18

Status: SOURCE/API REVIEW PASS. No new mathematical theorem, compiler run, official replay, or census was performed for this review.

Reviewed `lean/P196/Actual196NongrowthAdjacency/NineRunProfiles.lean`, SHA256 `13ca1cf72255b4d91b218a6d81d19eed317d5b5d46db677574486bd67d53c05f`, against frozen `Profiles.lean` SHA256 `b9ccb20304a10c8b054e7af72767994026e6ee9e232afc645b790864d16cbb52` and `NineRuns.lean` SHA256 `a1a300b77df8c44e4c25b2b958e6e75a1af2530742ce2e3dbb22de1917c47da6`.

The total state sequence v uses its fallback only beyond L. Every edge is obtained with j<L, so both j and j+1 are at most L and use the original profileState. The segment u(j)=v(i+1+j) has exactly the k coefficient-nine edges at i+1,...,i+k. Its endpoints u(0) and u(k) are the actual shared states immediately after the left flank and immediately before the right flank. The bound i+k+1<L supplies the final edge successor i+k+2<=L.

There is no even-width premise or half-word truncation. Odd centre columns remain in the same original full-profile sequence. The canonical consumer directly reuses canonical_three_nongrowth_small, retaining all three genuine terminal-carry-zero hypotheses and the exact third-output palindrome. The ordinary196 consumer rewrites exactly orbit196(t+3). The final exclusion of 12,9^k,{0,1} follows from the same flank positions with k>0 and the original three nongrowth transitions.

No blocking semantic/API correction was found. This review does not replace the implementation owner's strict compilation, same-object official replay, imported axiom audit, or immutable publication binding. It proves no arbitrary-word realization or all-time P196 conclusion.
