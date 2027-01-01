# Immediate future rank retention obstruction for the auxiliary-skew contact

Scope: every separated rank-117 source split of the **fixed** auxiliary contact with \(p=117\), \(Q=10^{117}\), \(D_0\) the 110-digit P53 skew in the checker, \(M=\Phi^{11}(D_0)+1\), \(\Phi(a)=10^{\ell(a)}+a-\operatorname{rev}(a)\). The proposed target has rank 118 and the same 110-digit auxiliary skew as \(D_0\). This includes the original and the later prior-compatible contact witnesses, but imposes neither witness's chosen digit split. It concerns *immediate literal* rank retention only, not subsequent delayed or same-next gauge reentry.

Write \(T=M(Q-1)=A+L\) with genuine source \(n=AQ^2+L\), \(w=230\) digits in the cap, \(A\) full width and \(L\) padded. An actual same-width contact into rank 118, with \(Q'=10Q\), requires
\[
H=A+\operatorname{rev}_w L,\quad J=L+\operatorname{rev}_w A,\qquad
A'=H/100,\quad L'=J,\quad T'=A'+L'=(D'+1)(Q'-1),
\]
where \(H\) has two zero suffix digits, \(J\) is padded with two leading zeros, \(A'\) has 228 digits, and \(D'\) has length 110 and the same digit skew as \(D_0\). The genuine integer next step is precisely \(A'Q'^2+L'\), due to the zero middle gap.

## Complete digit carry gate
Use most-significant-first indices. For each paired source index \(i,j=w-1-i\), record six boundary bits for the three ordinary decimal additions \(A+L=T\), \(A+\operatorname{rev}L=H\), \(L+\operatorname{rev}A=J\). The two input sums \(v_i=a_i+l_i,v_j=a_j+l_j\) are forced by the chosen carry bits for \(T\). The cross sums \(x=a_i+l_j\) and \(y=l_i+a_j=v_i+v_j-x\) determine the four output digits and their carries for \(H,J\). The exact feasible range of \(x\) is the interval obtained from
\[
\max(0,v_i-9)\le a_i\le\min(9,v_i),\quad
\max(0,v_j-9)\le a_j\le\min(9,v_j),
\quad x=a_i+v_j-a_j.
\]
At the outermost source read enforce \(a_0>0\). The checker enumerates every feasible \(x\), taking one realizing split since later columns only depend on the carry outputs, not on the particular split. For \(i<2\), enforce \(J_i=H_j=0\). All three carry pairs meet at the true cap center. These are ordinary integer additions with no overflow because both sums (H,J) fit 230 padded digits at contact.

The target cap sum is
\(T'=D'\mid 9^8\mid \operatorname{comp}_{110}(D')\), hence its normalized digit-pair sums at folded target indices \(r<110\) are \(9+D'_r-D'_{109-r}\). For \(r<55\) these are \(9+\delta_r\), for \(55\le r<110\) they are \(9-\delta_{109-r}\); the last four folded target pair sums are 18 and each corresponding digit is 9. The target carry scan computes \(A'_r+L'_r=H_r+J_{r+2}\) with a two-column lag. At source read \(i\ge2\) the completed target pair is \(r=i-2\), with unnormalized sums \(H_{i-2}+J_i\) and \(H_{w-1-i}+J_{w+1-i}\). Keep the four lag digits \(H_{i-1},H_{i-2},J_{w-i},J_{w+1-i}\) and the two current carries of the target sum. At the last source pair, verify the one remaining target pair (\(r=113\)) and true target carry meeting. All normalized digits must be 0..9, with positive first target sum digit. This is an exact necessary finite gate for all contact witnesses. The pair-sum checks do not enforce all cross-prefix digit links between D′ and its complement, so the contact gate is a deliberate overapproximation, not sufficient to establish such a contact. Every genuine contact must pass it; the negative uses only this necessity.

## Rank condition at the next literal step
Let \(c_i\) denote target cap addition carries at cuts \(i=1,\ldots,227\) in high-first orientation. The reflected carry tape \(W'=\sum_{i=1}^{227}c_i10^{i-1}\) has binary digits. The reflected sum normalization identity gives
\[
\operatorname{rev}_{228} A'+\operatorname{rev}_{228} L'
=\operatorname{rev}_{228} T'+99W'.
\]
Both \(T'\) and its padded reversal are divisible by \(Q'-1\): specifically
\(\operatorname{rev}_{228}T'=(Q'-1)(10^{110}-\operatorname{rev}_{110} D')\).
Since the literal next integer is
\((A'+\operatorname{rev}_{228}L')Q'^2+
 L'+\operatorname{rev}_{228}A'\),
it retains rank 118 iff \(99W'\equiv0\pmod{Q'-1}\).

Reduction of \(W'\) modulo \(Q'-1\) adds two disjoint binary blocks, at most one extra bit per column, so there are no decimal carries and every residue digit is at most 2. Digits at exponents 109 through 117 have only one bit. Because \(118\) is even, divisibility by \((Q'-1)/99\) means the residue digit string consists of a repeated two-digit multiplier \(b\), \(0\le b<99\). The singly covered columns contain both parities, hence only \(b\in\{0,1,10,11\}\) are possible. In fact the complete target carry gate has exactly three final edges, and all target carry bits at cuts 113 and 114 are zero. These cuts have singleton coverage and opposite parities, ruling out \(b=1,10,11\). The remaining \(b=0\) forces every bit of \(W'\) to vanish. Repeating the very same gate with zero target carries gives no states after source pair 61 (0-based), max 5 reachable states. The unrestricted maximum is 438. No contact split in this architecture therefore retains rank 118 at its next actual step.

This does **not** rule out a coalescent rank alias, a contact of a different auxiliary phase, another rank, an overlapping cap, or a delayed return. It is not a proof of Lychrel existence. Checker: exact blob 402c1b7a13851ec33f5cd5f0a592548d8c323dcb.
