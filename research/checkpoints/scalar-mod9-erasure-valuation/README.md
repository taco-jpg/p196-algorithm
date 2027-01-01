# Scalar-tail mod-9 valuation, exact erasure inverse, and FG four-port construction

2026-12-31 Pacific. Paper proof / exact integer controls. NOT a Lean-kernel-certified result or a decimal Lychrel existence proof. Original reverse-and-add only. This is a spatial-degree approach, not a fixed-cap search or a sparse carry-band synthesis.

## 1. Physical conventions

Index columns exterior to center, starting at 0. An eventually scalar raw row has q_i in 0..18 and q_i=2r sufficiently far in, 1<=r<=8. Set k=floor(2r/10) and s=2r-9k, so 1<=s<=8. The actual carry equations (same as the original folded carry transducer) are

    a_i=q_i+l_i-10 l_(i+1), b_i=q_i+h_(i+1)-10 h_i,
    l_i,h_i in {0,1}, a_i,b_i in 0..9.

The deep carry is k on both streams. The true exterior l_0=0 and h_0=g determine the actual clock. F emits q'_i=a_i+b_i. G emits q'_0=a_0+1 and q'_i=a_i+b_(i-1) for i>=1. On either clock the deep output is 2s. No artificial carry choices at a finite center are made in this calculation.

Let D(q)=max{i:q_i!=2r}, E(q)=max{i:q_i!=2r (mod 9)}, with max(empty)=-1. For S(z)=sum_i(q_i-2r)z^i, these are deg S and deg(S mod 9), treating the zero polynomial as degree -1 for this note.

## 2. Exact G erasure theorem (not merely a leading-coefficient test)

For a cut j>=0, q'_i=2s for all i>=j+1 **if and only if** q_i=2r mod 9 for all i>=j. In the latter suffix,

    q_i=s+9 l_(i+1), h_i=l_(i+1),
    a_i=s+l_i-l_(i+1), b_i=s+h_(i+1)-l_(i+1).

Proof backwards from a sufficiently deep scalar cut. The invariant at cut i+1 is b_i=s+h_(i+1)-l_(i+1), obtained from q'_(i+1)=2s and a_(i+1)=s+l_(i+1)-l_(i+2). Substitution gives q_i=s-l_(i+1)+10h_i and a_i=s+l_i-l_(i+1)+10(h_i-l_(i+1)). If h_i differs from l_(i+1), the last expression is outside 0..9 because 1<=s<=8. Thus h_i=l_(i+1), yielding the claimed equations and continuing the induction. Conversely if q_i is congruent to 2r, its only possible values are s or s+9. For either value the carry out of the cell is exactly the associated bit, irrespective of the incoming carry, since s is neither 0 nor 9. The displayed formulas then imply a_i+b_(i-1)=2s at every interior cut. This also proves uniqueness of the high carry and validity for every free binary suffix of finite extent.

Consequently, on a genuine G,

    D(q') = E(q)+1.

For E>=0 this follows by using the suffix theorem at successive cuts. If E=-1, the whole raw row is congruent to 2r. At the true head h_0=1 forces l_1=1, hence a_0=s-1 (since l_0=0) and q'_0=s. All later q'_i=2s. Thus D'=0, including the zero-mod-9 case. This exact equality is independent of cap width, the positions of carry jumps, or the initial number of non-scalar cells.

## 3. Flat valuation and periodic erasure budget

If D=m>=0, then D' is either m or m+1 on F. In fact put d=q_m-2r, and denote carry deviations from k by L,H. The only possible new defect beyond m is q'_(m+1)-2s=L_(m+1). If it vanishes, H_m=0 as well: for q_m!=9 the two outgoing carries coincide, and for q_m=9 the high outgoing carry with deep incoming k equals k. At m the remaining defect is 2d+L_m, which is nonzero since |L_m|<=1 and d is a nonzero integer. If D=-1, the only true F has k=0 and the whole row stays scalar; a true G instead gives the reset above.

For a periodic raw cap with D>=0 at every phase, let e_t=D_t-E_t on each G, and f_t=D_(t+1)-D_t in {0,1} on each F. Telescoping the exact degree laws yields

    sum_(G phases) e_t = G + sum_(F phases) f_t.

Here e_t is the exact length of the terminal mod-9-null part of the finite defect span (including its zero coefficients). In particular each G with e=0 advances the boundary, e=1 leaves it stationary, e>=2 retreats it; every F is nonretreating. This is an all-width necessary modular condition for polynomial periodicity, including non-sparse carries. A bounded-width nonperiodic rational defect cannot avoid this constraint indefinitely by being genuinely aperiodic: there are only finitely many (r, leading/trailing digit prefixes) with bounded support, and the original ray update is deterministic. It must eventually cycle.

## 4. Constructive FG inverse with all four left carry ports

Fix the initial scalar phase r, then s=2r mod9 and v=2s mod9 (represented in 1..8), with baseline carry bits k and k1. Desire a scalar output after one genuine local F followed by one local G. On an interval i=0..n-1, choose binary symbols B_i, with B_(n-1)=k1, continuing as k1 on the infinite tail. On G input set

    e_i=v+9B_i, h^G_i=B_i, l^G_(i+1)=B_i,

and freely choose l^G_0. The G inverse theorem gives scalar output whenever the pending digit at the left cut is p=v+h^G_0-l^G_0. This pending digit is always in 0..9 and is a required matching condition, not a free physical head. At the right cut all carries and pending are the deep scalar values.

Now invert F. Write L_i,H_i for its actual binary carries. Starting at L_n=H_n=k, set

    L_i=H_(i+1) XOR (e_i mod 2),
    H_i=L_(i+1),
    q_i=(e_i-L_i-H_(i+1))/2+10L_(i+1).

Every q_i is an integer in 0..18: e_i in 1..17 and the subtracted parity term is 0,1,or 2. Its two actual output digits are (e_i+L_i-H_(i+1))/2 and (e_i-L_i+H_(i+1))/2, both legal. Thus the formula constructs a genuine local F inverse, not a formal polynomial solution. It is unique given the right ports and e_i: parity fixes L_i; any choice H_i!=L_(i+1) forces a-b of magnitude 9 or more, impossible unless e_i=9; e_i here is never 9. The right scalar ports continue through the collar.

For n>=4, fix B_3,...,B_(n-1) with B_(n-1)=k1. The three free bits B_0,B_1,B_2 independently control (H^G_0,L_0,H_0): H^G_0=B_0; L_0 is the alternating-parity XOR over even positions plus its fixed boundary term; H_0 is the alternating-parity XOR over odd positions plus its fixed boundary term. Thus B_2 and B_1 tune L_0 and H_0 after B_0 is fixed. Together with free l^G_0 this realizes **all 16 left-port combinations (L_0,H_0,l^G_0,h^G_0)**, with the corresponding required pending digit p. For n>=5 choose B_(n-2)!=k1 as well. This produces arbitrary prescribed erasure depths n-2 while keeping the same four left ports, since the last non-scalar G-input cell differs by 9 and the F inverse at that position differs from its scalar baseline. There are 2^(n-5) binary witnesses per left-port quadruple with that last bit fixed. This is an exact arbitrary-length binary erasure reservoir, not yet a recurrent resource: its reverse construction does not imply forward regeneration.

## 5. Full reset restriction and canonical phase traces

If E=-1 at any genuine G, the next raw row is (s,2s,2s,...). Its future is uniquely determined by the raw row and true exterior carries. Seven phases have short palindrome certificates. A notation [a,b,...]_r means that finite prefix followed by the uniform raw value 2r. These exact traces use the true h_0 to choose F/G:

    [1]_1 --F--> [2]_2 (palindrome)
    [2]_2 --F--> [4]_4 (palindrome)
    [3]_3 --F--> [6]_6 (palindrome)
    [4]_4 --F--> [8]_8 (palindrome)
    [5]_5 --F--> [11,1]_1 --G--> [2,3,3]_2 --F--> [4,6,6]_4 (palindrome)
    [6]_6 --F--> [13,5]_3 --G--> [4,9,11]_6 --F--> [9,9,3]_3 --F--> [18,18,6]_6 (palindrome)
    [7]_7 --F--> [15,9]_5 --G--> [6,6,1]_1 --F--> [12,12,2]_2 (palindrome).

For each final F, every output raw column is even; since a-b=l_i-h_(i+1)+10(h_i-l_(i+1)), even a+b forces equal digits (an even nonzero difference here would have magnitude 10, impossible). This proves palindrome after actual finite gluing with enough scalar middle for the listed clocks, regardless of initial digit splits. Thus a safe scalar 3/6 periodic exterior cannot contain a full mod-9 reset; among all other phases only s=8 is not excluded by this argument. The phase-8 reset starts [8]_8 F [17,13]_7 G [8,12,9]_5 F [17,5,0]_1 G [8,13,5,2]_2. No all-time conclusion about it is asserted.

## 6. Exact remaining renewal / finite seed gate

The local FG inverse allows arbitrary depth and all four boundary carry bits, with one explicit pending-digit condition. To make this constructive at the rational-orbit level, a candidate repeating true clock must supply the same erased binary reservoir anew, satisfying the degree budget above and the true exterior constraints. For a finite seed one must also have the original actual center. A bounded periodic raw cap would suffice only if all its transitions use the true head, its emitted digit streams are unequal at every phase, and there is positive total growth. One can then choose an actual finite word with a scalar middle longer than twice the maximum cap depth plus a collar, and use the uniform deep carries to preserve the genuine center at either parity. The next ray phase determines the actual paired output digits, so a predecessor phase provides a nonpalindromic initial word. Without a closed cap or an all-time controlled moving-front construction no such seed is claimed.

This note establishes a modular valuation identity, arbitrary-length exact erasure inverse and a local four-port cover. It does not rerun fixed-cap enumeration or assert a safe periodic pair. The attached Python control checks the degree formula and all 16 ports in every scalar phase; the proof above is independent of these finite tests. Lean 4.19 / lake are unavailable in this session; no kernel verification is claimed.
