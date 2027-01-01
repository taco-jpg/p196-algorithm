# Anti-factor overlap: direct exponent-doubling obstruction

**Scope.** For (Q=10^k), (k\ge3), (0<E<Q), let
[
N=(Q-1)(Q+E+1)=Q^2+(E-1)Q+(Q-1-E).
]
No nonpalindromic trajectory starting from this overlap row can reach a nonpalindromic integer (j(Q^2\pm1)), (1\le j\le99), while its digit width is at most (2k+2). The assertion does not cover other moduli, later wider rows, or arbitrary decimal seeds. This is an exact computational graph obstruction with algebraic reduction, not a Lean/kernel theorem or a Lychrel existence theorem.

## Source and target reduction

The source has decimal blocks (	exttt{1} | (E-1)_k | operatorname{comp}(E)_k). Its width is (2k+1). Writing (e) for the units digit of (E), its outer raw coefficient is (a=10-e), and its true center is (18-2a) when (a<10), or 18 when (a=10). The other raw coefficients are (9+d_{i-1}-e_{k-i-1}), with (d=(E-1)_k), (e=E_k) in most-significant-first order. The two-sided graph reads the two subtraction-borrow ends of (E-1), not a bounded collection of candidate digits. This includes arbitrary trailing zero borrows and padded leading zeroes.

A fixed-width folded predecessor of a given positive next integer is unique if it exists: at each outer pair, the known low carry, known high-out carry, and two next digits determine the old raw coefficient and inward carries. For the two-digit cap (j=10u+v), the following are all relevant target families.

* Minus, (u+v=10): true flat predecessor raw ([u,9-u],9^{k-1}), with no center.
* Minus, (u+v=11): true flat predecessor raw ([u-1,19-u],18^{k-1}), with no center.
* Minus, true growth predecessor only for (j=11): raw ([9]18^{k-1}), center18. Such a predecessor is already ((a_0+1)(Q^2-1)) for some leading digit (a_0\in\{1,\dots,9\}), since every interior digit is 9 and its two outer digits sum to 9. None can be a first new larger-factor row from this source: for caps 2 through 10 their shorter possible predecessor has width below the source or does not exist. Cap 1 is palindromic and narrower. The overlap source itself has a larger factor only at (E=0), excluded.
* Plus, (j=10,\dots,18): true growth predecessor raw ([j]0^{k-1}), center0. Cap 11 is palindromic and omitted; the other two-digit flat candidates have repeated cap digits and are palindromic. One-digit plus caps are palindromic; one-digit minus caps have no predecessor of sufficient width.

For detail, in the minus case the final two digits of (Q^2-j) are (9-u,10-v) for (v>0); its first two digits are (u,v-1). Requiring the high-out carry to be zero forces (u+v=10) or 11. In the two cases the second coefficient forces its carry pair to be respectively matched00 or matched11, and all remaining digits are 9. For a growth predecessor the leading digit must be 1; only cap 11 is accepted (the apparent cap 16 outer candidate fails at the second column). For the plus case compare the same two outer digits (u,v) against the reversed pair; flat requires (u=v), and growth requires (u=1,v\le8). These comparisons are independent of (k\ge3).

## Complete clock cases

A flat head evolves (q_0'=2q_0+b); a growing head evolves (q_0'=q_0\bmod10+1). Thus at most four flat clocks can precede the first growth from a positive head, and at most three flat clocks can follow growth before a target flat predecessor with head at most 9. The minus predecessor width (2k+2) forces exactly one growth, so all calendars are (F^rGF^s), (0\le r\le4), (0\le s\le3), before its final target flat. The plus growth predecessor has the source width and thus only (F^r), (0\le r\le4), before its final growth.

The checker constructs the forward local column stack and its exact backward column inverse for each such possible source/target head. It pairs left and right ordinary columns, retaining both actual terminal borrow ends and the complete actual center computation at every clock (including the one new ordinary column at odd growth). It then computes the entire reachable paired graph and all possible even/odd meeting gates. No graph is cut off in the recorded run; all 160 minus cases and 28 plus cases have empty acceptance.

| cases | paired states | edges | caps | max states in one case |
|---|---:|---:|---:|---:|
| minus160 | 1325 | 1102 | 0 | 68 |
| plus28 | 0 | 0 | 0 | 0 |

Run `node check.js`. Exact source blob `40111c54f34c93ac7ca17cc93958353719f09db1`, independently hash-checked and replayed successfully by the coordinator. No finite input-width scan underlies the rejection.
