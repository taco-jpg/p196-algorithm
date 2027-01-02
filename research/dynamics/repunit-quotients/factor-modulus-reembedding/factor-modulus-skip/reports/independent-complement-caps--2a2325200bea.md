# Independent complement-cap dynamics above a shifted-palindromic binary payload

A direct original arithmetic theorem for arbitrary-width payloads; it preserves nonpalindromicity throughout every admissible scalar step. The scalar guards have NOT been proved invariant indefinitely. It is a conditional all-time criterion, not a Lychrel existence proof.

## Literal family and scalar guard

Let B=10^b with b≥1, m≥3, P=B^m, and let W be a base-B binary word of m coefficients w_0,...,w_(m−1), indexed from the least significant position, satisfying

    w_0=w_1=w_(m−1)=1,
    w_i=w_(m−i) (1≤i<m),
    at least one w_i is zero.

In particular 0<W<S_m(B)=(P−1)/(B−1). For integers D0,K, put

    N = D0(P−1)+K(B−1) W.

Take the Euclidean division D0=c(B−1)+A, and define L=D0−cB+K−1=A+K−c−1, ell=len(c), J=10^ell, D=K−1. The sole scalar guard used for the following literal block formula is

    0<c<B, 1≤K≤B, 0≤D<J, 0≤L<B.

In particular **A+K<B is NOT required**: the earlier affine-level normalization would have imposed an unnecessary guard and failed at wrap. Throughout, R_b is padded b-digit reversal, while rev without a subscript is ordinary unpadded reversal.

## Exact real decimal blocks; no hidden carry choices

Expanding the integer against B,

    N = D0 B^m − D0 + K sum_(i=0)^m (w_(i−1)−w_i) B^i,
    w_(-1)=w_m=0.

Since −D0=−cB−(A−c), the least-significant signed coefficient is −(L+1), which lies in [−B,−1]. Its normalized digit block is B−L−1 and it borrows one from the next block. The next coefficient is −c because w_0=w_1=1, so with borrow its normalized block is B−c−1 and the outgoing borrow remains one.

For every interior block i=2,...,m−1 the incoming **block borrow** is w_(i−1). The signed value is K(w_(i−1)−w_i)−w_(i−1); normalizing gives the next borrow w_i, since 1≤K≤B, and the digit block

    f(u,v) = (K−1)u + (B−K)v,  u=w_(i−1), v=w_i.

This is checked by the four possible bit pairs, including K=B (zero signed value at the 1→0 pair after normalizing the positive block B−1). At the leading block the incoming borrow is w_(m−1)=1, so the top integer is D0+K−1=cB+L. Consequently the exact ordinary decimal numeral is the following concatenation, with every displayed block except c padded to exactly b digits:

    c | L | f(w_(m−2),w_(m−1)) | ... | f(w_1,w_2)
      | B−c−1 | B−L−1 .

All block values lie in [0,B−1] and c>0. This proves canonical width (m+1)b+ell, with the real center determined by this width. Decimal reversal of this exact numeral, rather than a chosen carry trace, is used next.

## Exact same-form reverse-and-add

Let U=R_b(K−1), V=R_b(B−K)=B−1−U, and

    lambda = J − rev_ell(D) = J − (J/B) U,
    Dr = J(B−1−R_b(L)) + J−lambda−rev(c).

The equality for lambda is valid even if D has leading zeros in ell padding: D<J≤B, and padded b-reversal appends b−ell zeros to rev_ell(D). In particular 1≤lambda≤J≤B.

The four interior digit blocks reverse exactly to Uu+Vv by complementarity. Reverse the concatenation above and put j=m−i. The shifted-palindrome property converts the interior sum into

    sum_(j=1)^(m−2) (U w_(j+1)+V w_j) B^j
      = U(W−1−B)/B + V(W−1−B^(m−1)).

Together with the two actual end blocks, this gives

    rev(N) = J[(B−1−R_b(L)) B^m
                 +(U−R_b(c)) B^(m−1)
                 +(U/B+V) W
                 −U/B−(B−1)+R_b(L)] + rev(c).

Here R_b(c)=(B/J)rev(c). Since U/B+V=(B−1)(1−U/B), combining the high and constant terms gives the exact ordinary reverse

    rev(N) = Dr(P−1)+lambda(B−1)W.

Thus the actual original step is exactly

    F(N)=(D0+Dr)(P−1)+(K+lambda)(B−1)W.

Only the two scalar parameters change; the entire arbitrary binary payload W and rank B remain fixed.

## All-admissible nonpalindromicity

Assume D=K−1≡1 modulo9 initially. The update preserves this residue: D'=D+J−rev_ell(D)≡1 (mod9), including the case of padded leading zeros. This is independent of the clock and payload.

If an admissible literal N were a palindrome, comparison with its actual reversal, division by B−1, and the strict bound on W give

    a S_m(B) + b0 W=0,
    a=D0−Dr, b0=K−lambda, |b0|<B.

If b0≠0, a and b0 have opposite signs and |a|<|b0| because 0<W<S_m. Hence |a+b0|<B. But the units blocks of S_m and W are both one, so a+b0≡0 modulo B and therefore a+b0=0. The displayed equality would then force W=S_m, forbidden. If b0=0 it directly forces a=0. Thus every possible palindrome would require K=lambda. That implies D+rev_ell(D)=J−1, contradictory modulo9 (left residue2, right0).

Thus every source satisfying the scalar guard and D≡1 mod9 is nonpalindromic, with no assumptions about a fixed clock, finite horizon, or palindrome-test approximation. If the scalar guards could be proved renewable forever, an actual positive Lychrel seed would follow.

## Two independent cap trajectories

Define T=D0+K−1=cB+L. Its canonical width is b+ell and the reverse is J R_b(L)+rev(c). The exact scalar update gives

    D' = J + D − rev_ell(D),
    T' = 10^(b+ell) + T − rev(T).

These are independent complement-cap maps; the only coupling is the true scalar guard, which can be tested without the payload W. If both guard caps retain their allowed ranges and width relation the same arbitrary W is carried exactly. A genuine boundary reset when K or c reaches B, or L leaves its permitted interval, is still open.

## Actual input from the balanced five-clock family

Fix even p≥4, Q=10^p, B=Q². In balanced-singleton-disjoint-release.md choose the palindrome V with outer pairs 10 (high) and 01 (low), and all interior base-Q pairs equal 00 or 11. Their pair-bit word is palindromic, with first and last pair11. The singleton masks are balanced (only the two outer active singletons and two outer singleton gaps).

If their pair-bit word has m−1 positions, define W from it by adjoining a low bit1. Then W satisfies the above shifted-palindrome and endpoint conditions. Exclude W all ones (that case uses the disjoint cap connection separately). Direct base-Q division, or multiplication to verify, gives

    V/(Q+1) = (B−Q) S_m(B) + W,
    (S−G)/(B−1) = (Q−1) S_m(B).

Thus the genuine N5 from the prior verified macro is EXACTLY

    N5 = D0(B^m−1) + K(B−1)W,
    K=K3, D0=(Q−1)(QK3+99Q/10).

This corrects the low block normalization: D0 S_m includes c(B^m−1), hence H=N5/(B−1)−1 contains the indispensable LOW −c−1. Treating it as only −1 would falsely conclude a terminal-only borrow obstruction.

For the actual example and all tested p, the scalar pair proceeds through a variable number of exact guard-safe clocks until the first boundary. The companion checker verifies the FULL literal N0→N5, each original subsequent reversal, exact block normalization, two cap identities, and nonpalindromicity at every admissible state. Tested p=4,6,8,10,14,20: respective protected guard lengths after N5 6,11,15,20,30,43, independent of the tested W. Overall 132 payload cases, 2750 further protected actual transitions (plus the initial 660 clocks). The diagnostic stops at the FIRST guard failure; no general assertion of these lengths is needed for the exact theorem. No Lean proof or all-time reset is claimed.
