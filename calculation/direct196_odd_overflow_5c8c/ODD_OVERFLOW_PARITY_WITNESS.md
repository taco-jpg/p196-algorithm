# Odd-overflow parity witness — source checkpoint

Status: SOURCE_COMPLETE_UNCOMPILED. No Lean process ran in this checkpoint.

The saved fixed witness is q=[16,0,13,5,18,5,13,0,16], with literal target
[7,7,4,9,14,14,9,4,7,7]. Its middle [4,9,14,14,9,4] follows the existing
ZeroGapBSecond edges in order00→01→01→11→10→10→00. The source has the odd
coefficients13 和5, while its middle coefficient18 satisfies the physical
odd-width parity condition.

The core binds every requested numerical fact to one ordinary orbit,
starting at807392608. It retains full canonical coefficient identities at
times0,1,2,4, the actual source carry1, the successor carry0, all six saved
ordinary values through time5, residue88 modulo99, divisibility by11,
the complete nonpalindromic prefix0..4, 和 the palindrome at time5.

The grammar companion uses RegularInverse.Run with direct membership in
the unchanged ZeroGapBSecond.edges. That relation is definitionally the
existing ZeroGapBFull.Edge; no replacement grammar/predicate is introduced.
This deliberately avoids importing the much larger ZeroGapBFull/ZeroGapANine
closure. The time-two literal nineWord is [14,14,9,9,9,9,9,9,14,14],
which is the defining expression of ZeroGapAFull.nineFourteen5; equality to
that named template is not a separately declared endpoint in this draft.

This eliminates the proposed all-even odd-overflow obstruction under the
recorded full-word, residue 和 finite nonpalindromicity conditions. It does
not place807392608 on the actual196 orbit. The existing actual196 language
bridge remains unresolved.

Root supplied this exact computational input after posting the parity
subquestion in issue481/comment8038587274. No additional trajectory search,
census, accepted proof execution, or source-verifier change occurred here.
All new Lean sources stay outside the active tree; no refs are changed.
