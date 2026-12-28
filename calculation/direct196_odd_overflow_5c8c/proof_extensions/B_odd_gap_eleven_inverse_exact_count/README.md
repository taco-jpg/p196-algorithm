# Exact size of the full second-inverse fiber

Status: SOURCE_ONLY_UNCOMPILED. P196 remains undecided.

This completes the existing unformalized formula in the8e7 FirstInverse
packet; it does not repeat an inverse search.

Let C(m) be the length of fullOddPreimages(firstInverseHalf(m),5).
The imported complete-membership and nodup theorems identify this with
the number of distinct full canonical nongrowing coefficient words.
The new source statement is the integer identity

  2*C(m) = fib(m+1) + delta(m mod6),

where delta on residues0,1,2,3,4,5 is[-1,1,2,1,-1,-2].
The statement includes m=0, when the right side is1-1=0.

## Argument

The existing exact transfer is N(a,b,c,d)=(c,a+b,c+d,b).
The fixed target prefix[5,15] sends the initial count to(0,0,0,1).
The suffix[15,5,5] followed by the centre5 selector returns a+c.
The existing leading5 local equation forces the source outer coefficient
to be positive, so canonical filtering removes no word. This retains
the complete fiber rather than a restricted construction.

Write v=N^m(0,0,0,1). Its coordinate sum is fib(m+1). The donor helper
obtains this directly from the existing nineRun_total theorem:
flip(a,b,c,d)=(d,c,b,a) commutes with N and sends the original initial
state to(0,0,0,1). No Fibonacci recurrence is reproved.

The signed differences A=a-d and B=b-c evolve as(A,B)→(-B,A+B).
Starting at(-1,0), the six pairs are
(-1,0),(0,-1),(1,-1),(1,0),(0,1),(-1,1), then return to(-1,0).
Thus A-B has the displayed correction. Arbitrary-m induction uses
this exact recurrence. Finally2(a+c)=(a+b+c+d)+(A-B).

## Provenance and verification

Root authored the signed recurrence and complete-count assembly.
repo_survey supplied the exact total-transport helper; its1367-byte
fragment is inserted literally. The fixed prefix/suffix and positivity
argument is reused from source38b5, with no duplicate novelty credit.
issue_frontier reviews the combined theorem independently of that donor.

The full1 audit asserts the entire theorem type plus the public
phaseCorrection signature. Definitions carry zero theorem credit.
Sixteen authored text/interface checks pass; these are not native
elaboration receipts. All imported execution/admission status remains
with the owner inventory. No proof holes or axiom declarations occur.

The exact count describes inverse branching. It neither selects the
actual196 predecessor nor excludes the odd-gap-eleven branch.
The explicit centre14/centre4 witness packet is a separate compatible
construction. Native compilation, complete imported-axiom reports and
remote publication remain pending. The verified source tree and frozen
count425 cohort are unchanged.
