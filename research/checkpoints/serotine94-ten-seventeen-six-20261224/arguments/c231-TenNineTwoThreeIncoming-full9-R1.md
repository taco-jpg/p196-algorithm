# Exact two-mode incoming cover for [10,9,2+B]

Status: complete Lean source draft; independent and native verification pending.

For B<=1 and the SAME admissible source p and physical edge p->target, with target prefix[10,9,2+B], the proposed full9 theorem preserves the original assumptions and returns exactly two necessary alternatives:

1. Nongrowing p=[5,4,11], equal widths, low carries[0,0,1], reflected carries[0,1,B].
2. Growing p=[9,9,12+B], target width=source width+1, low carries[0,0,1], reflected carries[1,1,H], with H<=1 free.

Source width>=4 is derived using the accepted width lemma: both target head10 and second9 differ from third2+B. No caller width guard is added.

The nongrowing arm uses the even outer inverse, the exact second9 inverse, and the high-one third inverse. The latter has target third2+B and equation2+B+20=22+B, fixing source third11 and the reflected third carryB.

The growing arm must not be discarded. The outer equation10+10K=X+1 with X<=18 and K=floor(X/10) gives X9,K0; total growth then forces the first reflected carry1. The second output9 gives the same scalar equation for the second source coefficient, fixing9, low second0, reflected second1. The third output equation2+B+10(K+1)=X+10 together with its exact high quotient forces K1 and X=12+B. The last reflected bit stays free.

A preliminary expectation that target head10 excludes growth was incorrect: X9,K0 yields head10 through the reflected carry1. The source theorem explicitly keeps this mode. The separately assigned [5,4,11] five-older obstruction will remove only the nongrowing arm when its additional SAME history exists.

Five private helper bodies are exact source copies with immutable provenance; the public row definition comes from the existing imported module. The new growing scalars and full9 case split are retained in full. Six bounded local rows corroborate both B cases and both values of the final free bit; this is neither a canonical realization nor a global occurrence claim.
