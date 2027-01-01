# Exact variable-rank ternary borrow-tape obstruction (2027-01-01)

Scope: original decimal reverse-add H(n)=n+rev(n), genuine width, arbitrary positive ranks, no finite-horizon existence claim. Independent of the fixed stripe relay in the supplied #965 premise. This is a pen-and-paper result, not a Lean-checked theorem.

## 1. Exact polynomial rigidity

Let n=(10^m-1)U, m>=2, U>0 with k ordinary digits u_i (little endian), u_i=0 outside 0..k-1. Put L=k+m. Write U(x)=sum u_i x^i, R(x)=x^(k-1)U(1/x).
Set e_0=0 and for 0<=i<L,
    e_(i+1) = [u_(i-m)-u_i-e_i < 0],
    d_i = u_(i-m)-u_i-e_i+10e_(i+1).
Then d_i are actual padded product digits, e_L=0, and L-delta is true width, delta in {0,1}. This follows from 10^(k-1)<=U<10^k and (10^m-1)>=0.9*10^m. Let E(x)=sum_{j=1}^{L-1} e_j x^(L-1-j), the reversed borrow tape with explicit zero padding. Reversing the padded digit polynomial and evaluating at 10 gives
    10^delta H(n)=(10^m-1)(10^delta U-R(10))+99 E(10).
For a target H(n)=(10^r-1)V with r>=2 and ordinary quotient V(x), both U and V with digits in {0,1,2}, the numerical identity lifts uniquely to
    x^delta (x^r-1)V(x)
       = (x^m-1)(x^delta U(x)-R(x))+(x^2-1)E(x).       (P)
Proof: the difference polynomial has each coefficient in [-7,7] (4 from first product, 1 from tape, 2 from target), and vanishes at 10. Any nonzero lowest coefficient would be a nonzero multiple of 10, impossible. This is exact, not a formal substitution of a decimal equality. More generally the same proof works for digit maxima A,B with 2A+B+1<=9, including 2->3 and 3->2.

Differentiate at x=1:
    r * s(V)=2 * E(1)
where s(V) is digit mass. Thus arbitrary re-ranking must obey a literal borrow-count constraint. For isolated support, the borrow interval length is m for each nonzero digit; more generally e_j=1 implies the interval [j-m,j) meets the support of U (otherwise the shifted low prefix dominates), so E(1)<=m*|supp U|.

## 2. Endpoint identities, arbitrary rank changes

Assume both quotient lengths >=3, ranks m,r>=2. Write h,p for first two source digits and t,q for last two (t units); H,P,C for first three target digits and T,Q for units and tens. All digits ternary.

If delta=0, t=0 is impossible: the constant coefficient of (P) gives T=t-h+e_(L-1)<=0. If it is negative no target exists; if zero, both n and H(n) end in zero, impossible since rev(n) ends in the nonzero leading digit of n. For t>0, e_1=e_2=1 since m>=2. The degree-L term of (P) is e_1=1, hence target rank plus length is L+1. Comparing coefficients at degrees L,L-1,L-2,0,1 yields
    H=1,
    P=1+h-t,
    C=p-q+e_3-1+[r=2],
    T=t-h+e_(L-1),
    Q=q-p+e_(L-2).
If e_(L-1)=1 then p=0 and e_(L-2)=1: at i=L-2 only the shifted digit p is present.

If delta=1, h=1 and p=0 (a head >=2 or second digit >=1 exceeds the short-width threshold 10^(k-1)/(1-10^(-m))). Constant coefficient gives e_(L-1)=1, hence e_(L-2)=1. Degree L gives target rank plus length L, and degrees L,L-1,1 give
    H=1+[t>0], P=e_2-t, T=t+1.
Consequently t<=1. If t=1, e_2=1 and P=0. If t=0, P=e_2 in {0,1}.

## 3. Uniform bound on long ternary chains

These identities imply at most FIVE successive edges for which every quotient length >=3 and every rank >=2. All inequalities are independent of the ranks, and there is no cutoff in length.

* A full step with t<h requires h=2,t=1,e_(L-1)=1 and outputs (H,P,T)=(1,2,0). This is full and cannot take another edge.
* A full step with t=h outputs (1,1,e_(L-1)). This is full. If units=0 it stops; if units=1, the next full step has penult-of-high-end p=1 so e_(L-1)=0 and yields (1,1,0). Thus at most two full edges starting here.
* A short step with t=1 yields (2,0,2), a full t=h state; at most three edges including the short step. A short step with t=0 yields (1,e_2,1), which can take either a short t=1 edge or a full t=h edge; at most four edges including the first short step.
* The remaining full step has h=1,t=2. If e_(L-1)=0, it outputs (1,0,1), after which at most three more edges are possible. If e_(L-1)=1, then p=0 and e_(L-2)=1, and it outputs (1,0,2), with Q=q+1 and C<=1-q (indeed C=-q+e_3-1+[r=2]). For q>=2 no edge is possible. For q=1 the target must have r=2 and C=0, so its quotient begins 100 and the width is short at rank 2; t=2 rules out continuation. For q=0, Q=1. Any next successful edge must be full (short t=2 impossible) and the same third-digit formula, with p=0,q=1, forces the next target rank to be 2 and C=0. Its first two digits are 10 and its units are 1 or 2. At rank 2 a prefix 100 necessarily makes the product short, so either the path stops (t=2), or takes a short t=1 edge followed by at most two full edges. Total <=5.

Note carefully that prefix 100 does NOT force short width at arbitrary large ranks; in the proof this conclusion is used only after the coefficient condition forces rank 2.

## 4. Short quotients cannot supply recurrent escapes

If a chain encounters a quotient of length 1 or 2, it must belong to {1,2,10,11,12,20,21,22}. For every m>=2, direct original steps at the same rank give:
    1: (10^m-1) is already palindrome.
    2 -> 11 -> 110;
    10 -> 11 -> 110;
    11 -> 110;
    22 -> 110;
    12 -> 101 -> 1100 (m>=3);
    12 -> 101 (m=2), where 99*101=9999 is palindrome.
    20: full source, t=0, so no next ternary quotient at any rank>=2.
    21: full source, h=2,t=1,p=1, hence e_(L-1)=0 and target units coefficient would be -1.
The same-rank arrows follow from the borrow formula above (for 101 at m>=3 the tape is x^2*[m]_x). The terminal 110 and 1100 are full sources ending in zero, so no next ternary quotient at ANY rank>=2, regardless of which alternative representation is used. The constant coefficient argument does not require target length>=3. Consequently any safe ternary chain has at most eight successful edges: at most five long-to-long edges before first short quotient, one transition to that quotient, at most two subsequent edges. A chain of nine edges of nonpalindromic states with rank>=2 and ternary quotients is impossible. This rules out all-time safety for this particular recoding grammar, including arbitrary rank switching; it does not rule out intermittent nonternary roles or rank 1.

## 5. Sparse binary recoding forces palindromic quotient

Let U be binary, with successive support distances >=m. The intervals of borrows associated to each 1 have length m and are disjoint (possibly touching); at the shared endpoint borrow continues. Hence E(x)=[m]_x R(x), [m]_x=(x^m-1)/(x-1). The finite geometric sum bound U < 10^(k-1)/(1-10^(-m)) makes delta=1. Therefore exact physical H(n)=(10^m-1)(U+R(10)), with digit-valid palindrome quotient P(x)=U(x)+R(x). For any alternate rank r with ternary quotient V, (P) cancels x and implies
    (x^r-1)V(x)=(x^m-1)P(x).
Since both factors x^j-1 are antireciprocal and P reciprocal, V is reciprocal at its actual length. Also, with g=gcd(m,r), the monic polynomial (x^r-1)/(x^g-1) divides P in Z[x], so r/g divides 2*s(U). Thus isolated binary recoding cannot produce a nonpal ternary quotient simply by changing rank. This restriction concerns quotient palindrome, not necessarily palindrome of n.

## 6. Verification and remaining route

Independent Python arithmetic sanity checks: 22,488 sources, including all ternary quotients of lengths 1..7 for ranks 2..9 and 5,000 seeded variable-length random sources (ranks 2..50), with 5,320 admissible target-rank edges. Verified padded normalization, true width, numerical recurrence, exact coefficient identity, and all applicable endpoint equations. These checks are not the proof or a cap-grid search for seeds.

Next constructive route must leave the excluded corridor: rank-1 episodes or an intermediate wider alphabet. In particular the 2->3->2 alphabet shuttle is still polynomial-rigid (bound 2A+B+1<=9), so variable simultaneous defects can be treated as exact polynomial equations with digit-valid borrow constraints. No all-time family or bounded-root arbitrary-horizon construction obtained. Lean 4.19 was not available in the local execution environment; no sorry/admit/native_decide or claimed checked theorem. No scheduling changes.
