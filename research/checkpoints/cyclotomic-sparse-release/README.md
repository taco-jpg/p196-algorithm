# Cyclotomic sparse rank release and two palindromic-quotient roles

Let T=10^a, a≥1, and 1≤d≤9. Define
```
N_d=(T²−1)(T²+dT+1)
S=11T(T³−1).
```
Then f(N_d)=S exactly for every d. All N_d have actual width 4a+1, and S has width 4a+2. All are nonpalindromic. In particular N_2=(T−1)(T+1)^3. The low-to-high normalized base-T blocks of N_d are [T−1,T−d−1,T−1,d−1,1]. Their ordinary reversal is 10T⁴−dT³+(d−11)T+1; summing with N_d gives S, independently of d.

The Pal9 source T(T³−1), width 4a, has f(T(T³−1))=N_1 because T³−1 is a literal palindrome; it is safe (trailing zeros).
For odd a=2k+1≥3, let r=2a−1, X be the literal word (90)^k 9^a, and P=X|9|reverse_r(X). Then P is a literal palindrome. Exact 11X=T²+T−11 and 11 reverse_r(X)=11·10^r−T−1 give 11P=N_1. Thus the other safe source 10P, width 4a, has the exact same next N_1. This is the exceptional k=12 in the odd-r pal quotient divisor equation; it does not extend the arbitrary-C nonzero-payload even selector.

All source aliases lie in one safe finite component, with actual old factor T²−1 dividing every N_d and actual new T³−1 dividing S. For a≥3, T²−1 does NOT divide S. Indeed S+11(T−1) is a multiple of T²−1, and 0<11(T−1)<T²−1.

**Scope:** this establishes a finite positive rank release and same-next relation, not a link to the canonical old-rank source, and not a renewable component. In particular the C=0 sparse contact does not follow the nonzero-payload pal cascade. No Lychrel existence conclusion.

## Verification
Exact Lean blob fa4bcd20ce4a7280d74993bf444d4b82ef30cd41: strict Lean4.19 + independently replayed official lean4checker PASS all nine endpoints, only standard axioms. Compile with the existing original dependency path and CompressedRankBridge (research/checkpoints/compressed-rank-relay, exact 0ad15817952104d8324601507c50724a422ed291), P196.Foundations.Pal5ComplementAncestor and P196.Foundations.PalHighTailAlias.
`node check.js` is an independent literal finite sample regression, not an all-time argument.
