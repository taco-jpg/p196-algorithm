# Two-eleven-thirteen affine incoming profile

Status: author static checks pass; genuine peer review and native Lean acceptance remain pending. P196 is UNDECIDED.

## Complete public statement

For a canonical actual decimal orbit row at time k > 0, width W >= 4, parameters a,c in {0,1}, and first three folded columns [2,11+2a,5a+3c], the theorem constructs the SAME canonical predecessor at k-1, proves nongrowth, preserves its entire all-column transition to the current row, and proves:

- W >= 5.
- W=5 implies a=c.
- W=6 implies a+c=1.
- Predecessor columns are [1,5+a,10+floor((5a+3c)/2)].
- Its low carry cut is [0,0,0,1].
- Its reflected carry cut is [0,0,1,(a+c) mod 2].

The four parameter cases have predecessor prefixes [1,5,10], [1,5,11], [1,6,12], and [1,6,14]. These are necessary alternatives, not occurrence or realizability claims. No First228, selected phase, first-palindrome assumption, extra fourth column, or independently chosen predecessor is a caller premise.

## Argument

At W=4, reflected current columns identify 11+2a with 5a+3c. The former is at least 11 and the latter at most 8. Thus W>=5 is proved before using the accepted actual-predecessor helper, whose W>=5 premise is not assumed circularly.

For nongrowth, two accepted scalar cells give the first two predecessor columns 1 and 5+a, with low carries 0,0 and reflected carries 0,1. The third scalar cell has input between 0 and 8 and gives column 10+floor((5a+3c)/2), low carry 1, and reflected carry (a+c) mod 2. The accepted bound-7 helper is extended to bound 8 as a NEW native proof obligation; retaining its proof text does not itself establish the weaker-premise theorem.

For growth, the outer emitted column 2 forces predecessor column 11 and low carry 1. The next emitted column is at most 11, forcing a=0. The same emission forces the first reflected carry to 1; the reflected transition then forces predecessor column 18. Its delayed remainder in the third emission is at least 8, contradicting 3c<=3. Both reflected carry variables remain bounded and explicit until this deduction; no zero cut is silently imposed.

At W=5, low index2 equals reflected indexW-3, forcing (a+c) mod2=0 and hence a=c. At W=6, low index3 is that reflected index, forcing parity1 and hence a+c=1. The complete predecessor width, canonicality, admissibility, mode, nextWidth, and all-column join are returned together.

## Reuse and review qualification

Ten private declarations are literal copies of accepted SixteenNineNineFivePredecessorProfile. The bound-7 third-cell helper is taken from accepted FiveThreeSevenIncomingProfile; its exact two textual changes and new native obligation are recorded in REUSE_AND_DEPENDENCY_BINDINGS.json. The saved five-module acceptance at e1e307 is consumed without original acquisition, parser invocation, Lean replay, or scalar enumeration.

R134 identified an unused private binder risk in the uncompiled source. R1 changes only hab to _hab in that private declaration. This is a preventive lint correction, not an observed Lean error. Every proof body, the complete public type, and the audit are unchanged.

This source supplies a successor for FiveTwoSix's necessary predecessor family. It does not establish original196 Entry, a global first-palindrome classification, a First228 witness, physical realization, or nonpalindromicity of the entire orbit.
