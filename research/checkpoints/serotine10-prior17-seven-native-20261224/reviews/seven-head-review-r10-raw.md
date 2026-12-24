# Independent raw inverse review

Status: SOURCE/API PASS for the two private scalar guards and `seven_head_predecessor`. Native verification remains pending. The separate canonical consumer review belongs to researcher18.

Exact source SHA256 `0070e874391534cdcb1f386eaec70ff9b6c663246787ebc3350527ee52dcc9c4`, 9322 bytes. No source change or native command was made in this review.

For the nongrowth branch, the original outer quotient and the output coefficient 7 force source coefficient 3 with low/high cuts 0/1. The next source coefficient and its original reflected carry are retained in the two scalar guards. The equations `1=(a+c)/10` and output second 1 force a=10,c=1; output second 6 forces a=13,c=0. Both give actual low cut 2 equal to 1. The guards range only over the coefficient bound 18 and genuine carry bound 1; they do not assert word realizability.

For the growth branch, the original outer emission forces source coefficient 16 and actual low cut 1 equal to 1. The delayed digit is `(16+b)%10`, where b is the original high carry, and the original reflected quotient remains b=(a+c)/10. This makes output second 1 impossible. Output second 6 forces a=9,b=c=0, and the next low cut is 1. Width at least two follows from the actual growing output width; width two is then contradicted by physical source symmetry 16=9. Thus width at least three is a conclusion, not an extra hypothesis.

Every cut in `SevenCases` is one of those original carries. Nongrowth preserves both correlated possibilities; growth is retained precisely for the seven-six target. The proof does not silently force a nongrowth predecessor in that case. The actual original Foundation carry, delayed-digit and emission APIs match the supplied indices. The explicit audit expands `SevenCases` byte-for-byte in a definitional equivalence. No admission, new axiom, native decision shortcut or finite-width census is present. Strict elaboration, same-object kernel replay and imported endpoint audit acceptance remain unresolved until the assigned native gate.
