# Exact bounded two-digit rank-role collision graph

Scope only: finite safe component-edges among literal two-digit cap families and paths through **three** clocks, plus the independently proved special 75→11 rank+1 four-clock edge. No all-time nonexistence or no-finite-DFA claim.

Let X=10^p, R=100X, p≥24, r=p+2. Initial role a (10≤a≤99) is actual positive N_a=(R−1)aX, true width2r. This focused test addresses the missing same-rank edge N_11↔N_75. The latter has exact physical F,G,F,G path to S1 at rank r+1 and exponent p+1; thus a genuine same-rank common-future connection would give a repeating rank-gain component. Its proof is separate from this graph.

## Uniform symbolic original reversal

Represent a numeral by integer P=[A,B,C], value A X²+B X+C. For all computed rows coefficients are bounded by107800, far below X. Normalize from low to high: if C<0 interpret the low block as X+C and decrement B; if adjusted B<0 interpret middle block as X+B and decrement A. This gives a positive high block E and two p-digit padded blocks. True decimal width is 2p+digits(E).

For a nonnegative signed block z, its p-digit reversed value is αX with α=R(z)/10^digits(z). For negative z, the block is X+z=(X−1)−(−z−1); reversal is αX−1 with α=1−R(−z−1)/10^digits(−z−1). These identities are literal padded reversal and digitwise complement, not carry approximations. Write low rev as α_l X+β_l and middle rev as α_m X+β_m, e=digits(E). Full original reversal polynomial is
  10^e α_l X² + 10^e(β_l+α_m)X + 10^e β_m + R(E).
Adding coefficientwise gives the exact next P, including when a cap crosses the rank (no separated-cap assumption in this engine). The checker verifies every produced coefficient integral, true positive E, and literal agreement at X=10^24 independently.

Reject any row whose P equals its reversal polynomial and stop that source. Otherwise the polynomial difference from reversal is nonzero; the checker obtains the uniform Cauchy root bound≤92, so no accidental palindrome at any X≥10^24. The only exact pal stops are role25 at age3 and role50 at age2: P=[10000,0,−1] gives all9. All paths used have every row nonpal, including endpoints.

## Exact collision graph and result

For each safe role row at ages0,1,2,3 compare actual polynomial P to all others at the same rank, and also to the neighboring-rank rows (replace X by10X, so P=[A,B,C] becomes [100A,10B,C]). Since from initial width2r each row has at most3 true growths, no |rank displacement|≥2 can share a literal endpoint. Nonidentical integer polynomials cannot coincide at X≥10^24: their absolute coefficients after this substitution/difference are bounded by2·10^7, so their Cauchy root bounds are below10^24. Thus exact polynomial equality exhausts actual collisions in the stated scope, not merely sample widths. Each equality is a genuine safe undirected component edge, labelled by rank displacement; its reverse is also checked/recorded.

Add the separate exact N75 F,G,F,G→N11 rank+1 edge; its endpoint is already a role row at the next rank. The graph has 357 safe rows and 70 directed edges (including this special pair). All ordinary collision edges have displacement0. From role11, reachable labels with relative rank are {11:0,22:0,44:0,88:0,75:−1}. Checking every edge against this unique rank potential finds no nonzero-rank cycle; in particular no same-rank role75. This is a scoped bounded-architecture failure. Other ages, broader cap roles, nonliteral/mixed-pulse ancestries, or genuinely changing-width paths remain open.
