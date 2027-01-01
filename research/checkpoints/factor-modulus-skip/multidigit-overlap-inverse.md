# Multidigit overlap inverse reset arithmetic

Scope: exact algebraic identities, and separately finite symbolic diagnostics. No recursive safe family is established.

Let Q=10^p, U=10^u, 10^(u−1)≤J<U, e=UA+d<Q with e≥J and 0≤d<U. Let R_j be padded radix-ten reversal at width j. Put N=(JQ+e+1)(Q−1). Its actual digit split is
N=(JQ+e−J)Q+(Q−e−1).
The high block JQ+e−J has p+u digits (the leading J is nonzero), and the low block Q−e−1 has p padded digits. Thus
rev(N)=(Q−1−R_p(e))·UQ+U R_p(e−J)+R_u(J).
This is the original literal reversal, not a padded whole-numeral substitute.

Write b=1 if d<J and b=0 otherwise, d′=d−J+bU. If b=1 require A>0 and let v=v10(A), T=10^(v+1); b=0 uses T=1 (no debt). Then
R_p(e)=Q/U·R_u(d)+R_(p−u)(A),
R_p(e−J)=Q/U·R_u(d′)+R_(p−u)(A−b).
For b=1 the exact decimal borrow reversal identity is
U[R_(p−u)(A−1)−R_(p−u)(A)]=Q−11Q/T.
Indeed the suffix of v zero digits becomes v nines; the next nonzero digit decreases by one. This also holds v=0.

Set Δ=A−R_(p−u)(A), K=J+U−R_u(d), M=d+1−R_u(J),
τ=R_u(d′)+R_u(J)−R_u(d)+b, C=KQ+M+UΔ.
Straight expansion and collection gives the exact original reverse-and-add:
F(N)=C(Q−1)+Qτ−11bQ/T.

For L=10^s, s≥1, multiplication by L modulo LQ−1 is invertible. Therefore divisibility of F(N) by LQ−1 iff there is an integer k with
(L−1)C=k(LQ−1)+τ−11bLQ/T.
When this holds, collecting terms gives exact new cap
F(N)/(LQ−1)=[k(Q−1)+τ−11bQ/T]/(L−1).

Equivalently, the old middle padded digit discrepancy must satisfy
U(L−1)Δ = [kL−11bL/T−K(L−1)]Q + τ−k−(L−1)M.
The unique antisymmetric coefficient vector, if any, can be found by recursive outer signed-digit peeling. A signed digit difference δ∈[−9,9] is chosen by the units residue, with remaining signed magnitude less than the next power of ten. If b=1, the lower v digits of A must be zero and digit v nonzero; each mirrored pair can be chosen independently subject to its difference and these exact local constraints.

For palindrome A, Δ=0. Sufficient coefficient conditions are
K(L−1)=L(k−11b/T), (L−1)M=τ−k.
Then the new cap simplifies to KQ/L+M. Example u=2, J=11,d=9, A a nonzero-units padded palindrome, Q=10^p:
K=21,M=−1,b=1,T=10,τ=11,k=20,L=10,
F(N)=(21Q/10−1)(10Q−1).
Root independent 243 exact positive original numeral examples p=4..30, repdigit A=1..9, all source/target nonpal.

The one-digit case u=1, d=J−1, Δ=0, T=L gives canonical cap11Q/L. The raw realization and its actual preceding two G clocks are independently Lean/kernel verified in FactorSkipRaw.lean (main72b264f..., exact96ba924...).

Finite diagnostics (not all-width exclusions): palindrome-A local coefficient conditions u=1..3, s≤u+2, v≤u+3 yielded 117 distinct (K,M,s). Non-palindrome A exact skew tests u=2,s≤4,v≤4,p=18..24 yielded 75 additional distinct rational cap types. Catalog total192. Exact paired p48..59 and p+12 original numeric forward until first old-factor loss or large overlap, target common future v≤3: 5724 edges,72 positive modulus steps, all positive destinations canonical, no directed SCC. Finite source catalog and finite horizon/overlap stop only.

New nonpal-A types: u2,J10,d9,s2,v1,k20 gives Δ antisymmetric alternating ±1 at even padded length and cap (1989Q−900)/9900. More generally observed sparse skew ±a with spatial period s, and leading zero padding s−2. Exact local formula above provides these candidates. No recursive renewal established.

Exact symbolic continuation through old factor loss using existing coefficient reversal engine source a6b8d333ca59fba4535d2e367ab2ed45aacdc313, with periods1,2,3,4 and denominator10^period−1. Normalized roots114,278,417,656; distinct exact symbolic transitions7891,16386,23460,32675; stopped at coefficient digit length>70, actual palindrome, or decomposition failure (UNKNOWN). No normalized coefficient cycle. Canonical alone: exact116 symbolic steps until complexity>70, only early precontact common futures. These are computational bounded-complexity diagnostics; not kernel certificates and not an impossibility result for future or wider coefficients.
