# Fourteen-row binary continuation — source checkpoint

Status: SOURCE_ONLY_UNCOMPILED. P196 remains undecided.

The exact fourteen-row growth word is `00011000100011`. After current output `[11,11,0,0,0,0,11,11]`, the unfiltered distinct frontiers under arbitrary further coefficients from `{0,11}` have sizes `992 -> 2000 -> 1244 -> 1232 -> 224 -> 4 -> 0`. The five-column and six-column complete frontiers have 3,536 and 760 states; neither admits a centre under the defined exact middle evaluator. No forward-prefix table or row15--18 restriction is used.

The Lean source has five complete public endpoints and a full5 type/axiom audit. The finite checks are split at the first two columns; all 64 first-two states were independently evaluated in JavaScript, with maximum per-branch frontier size 1,776 and 76,252 centre checks, all rejected. JavaScript computation is not Lean verification.

The canonical attachment is unfinished. It must preserve the SAME fourteen predecessors, m=4, current carry1 and the explicit next-palindrome premise; use the width identity H+5=L and split H>=14 from H=11,12,13. The generic centreRows definition still needs an exact actual-middle bridge. Repository agent repo_survey owns that attachment, and issue_frontier owns independent source review.

Scope correction: the existing nongrowing-W Short theorem excludes EXACT gap m=5, not all m>=5. This checkpoint does not exclude any m>=6 or either entire growth family. It targets only the m=4 cases of the 001100/001110 families. No actual occurrence, original-orbit exclusion or P196 resolution is claimed yet.

The source remains outside the verified Lean build until strict compilation, same-object official replay, full-type auditing and standard-axiom checking succeed. No sorry, admit, custom axiom or native_decide is present.
