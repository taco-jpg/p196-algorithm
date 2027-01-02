# Aligned mixed-cap scale and residual reset
Put y≥5, Y=10^y, h=p+1≥y+6, T=10^h, R=10^p, M=T²−1. Write N(A,B)=M[A(T²+1)−BR]. Under the explicit aligned guards (A<R, 0<B<10T, A−1 true d digits, d≤p, B−1<10^(d+2)), exact decimal reversal maps coefficients to C=10^d−reverse_d(A−1), D=10^(d+2)−reverse_(d+2)(B−1). Thus actual f(N(A,B))=N(A+C,B+D). This specializes, rather than replaces, the mixed-pulse oracle.

## Original steps
```
j   A                B
0   10Y−1            200Y−20
1   11Y              220Y−11
2   11Y+99           1320Y+869
3   22Y+88           2640Y+638
4   44Y+66           5280Y+176
5   88Y+22           9570Y−649
6   176Y−66          19030Y−308
7   836Y+363         99330Y+7601
```
All displayed actual vertices are nonpalindromic; their physical widths are 4h+y+1 at j0, 4h+y+2 at j1..5, and 4h+y+3 at j6..7.

## Exact same-next roles
Define Qλ=M(T²−λT+1).
- (10Y−1)Q2 is j0. j2, 22Y Q12 and (12Y−1)Q21 have exactly the same next j3. These are safe actual integers of width 4h+y+2.
- At j3, another safe source with exactly the same next j4 is N(22Y−22,440Y−484). Its central coefficient is 20A−44 (bounded residual relative to λ2).
- At j6, another safe source with exactly the same next j7 is N(150Y+414,3000Y+7631), **same actual width 4h+y+3**. In the new scale Y′=10Y this is A*=15Y′+414, B*=300Y′+7631=20A*−649. It increases the outer scale by one decimal digit and resets the main λ2 coefficient with bounded debt.

This is an actual finite same-component scale reset, **not a rank renewal**. The factor M and support p remain fixed. In particular aligning another scale event cannot indefinitely retain separation; continuing the scalar state later gives a B precision mismatch as noted in the research coordination. No all-time existence claim.

## Verification
Original Lean4.19 strict warnings-as-errors and official independent lean4checker PASS exact source blob 42667e5d5fdfe2b7b3c9f25d673561a48c5aaf34, all fourteen printed endpoints only propext, Quot.sound. The module imports original CompressedRankBridge (research/checkpoints/compressed-rank-relay) and P196.Foundations.PalHighTailAlias. The generic mixed-pulse provider is independent (research/checkpoints/mixed-precision-pulse-reset). The included literal checker confirms the formulas and safe true widths on multiple scales; it is not the proof.
