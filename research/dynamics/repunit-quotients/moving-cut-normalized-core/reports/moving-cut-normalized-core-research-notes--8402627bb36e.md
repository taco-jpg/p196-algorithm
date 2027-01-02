# Moving-cut normalized inner recurrence

This is a conditional arithmetic reduction for constructing one finite decimal Lychrel seed. It does not assert existence of the required joint path. The original numeric block step, opposite-cut safety criterion, neutral peel and its commutation are checked in the Lean modules `P196.RepunitQuotients.MovingCutComplement`, `MovingCutSafety`, and `MovingCutVariableSign`. No new conjecture-level claim is made here.

## Variables and true step

Let (P=10^k,Q=10^m), (k,m\ge1), and (n=A P Q + W P + Z), with (P/10\le A<P), (0\le Z<P), (0\le W<Q). Use padded reversal (R_j), set (V=P-1-Z), (D=R_k(V)-A), (E=V-R_k(A)). The low incoming carry into (W) is (l=[E<0]), since (Z+R_k(A)=P-1-E).

Use normalized (K=W) when (l=1), otherwise (K=Q-1-W). Put (S=K+R_m(K)+1). The true high carry out of (W) is (1-l) iff (S<Q). The following construction assumes this guard at every row.

At this opposite cut define (X=P-l-D), (g=[X\ge P]), (A'=X) if (g=0), else (A'=\lfloor X/10\rfloor). The true new low exterior is (Z'=(Z+R_k(A))\bmod P), (V'=E+lP). If (D\equiv0\pmod{10}), the true G delay is (X\bmod10=9l). Define (E'=V'-R_k(A')) and (l'=[E'<0]). The exact inner update at fixed cut is
$
(m',K')=(m+g, S+9gQ)\quad(l'=l),\qquad(m+g,Q-1-S)\quad(l'\ne l).
$
The Lean adapter checks this block identity against original reverse-add. Nonpalindromicity of the actual successor follows from the original palindrome characterization: FullLow contradicts the opposite cut; the exceptional raw head11 with only 0/11 coefficients has true G and cannot have the immediately preceding raw coefficient9, which the opposite cut and true G delay9l require. This works regardless of next sign.

## Neutral cut movement

If the outermost normalized K pair sums to9, absorb the corresponding true digit pair (u,v) into the two exterior caps, so (A\mapsto10A+u,Z\mapsto vP+Z,P\mapsto10P). At the same original integer, (E) is unchanged and (D\mapsto10D); the sign remains, the normalized core loses its outer two digits, and the guard commutes. The original true step and subsequent neutral peel commute (see verified variable-sign adapter). Only retain positive inner width; width zero cannot satisfy (S<Q). Greedy peeling may therefore be done after every clock or deferred through the exact guarded macro. Total true decimal width (2k+m) increases exactly (g) before/after either representation.

## Autonomous scaled exterior choice

Keep consecutive nonnegative magnitudes (x=e_{t-1},y=e_t), and signs (a=l_{t-1},l=l_t), with (E=y) when (l=0) and (E=-1-y) when (l=1). Define
$
b=\begin{cases}x-y &(a,l)=00\\x+y+1 &01\\x+y&10\\x-y-1&11.\end{cases}
$
Require (b\ge0), and (b\bmod10\ne0) if (a=0) or \(b\bmod10\ne9\) if (a=1). These are exactly the proper leading conditions of the canonical exterior below.

Let (d=\max(\operatorname{digits}x,\operatorname{digits}y,\operatorname{digits}b)\), with digits(0)=1, (B=10^d). Choose (k\ge d+1) initially. Canonical caps are
$
(V,A)=\begin{cases}(x,R_k(b))&a=0,\\(P-1-x,P-1-R_k(b))&a=1.\end{cases}
$
Direct substitution gives the prescribed (E), and
$
D=(P/B)\delta,\quad\delta=\begin{cases}R_d(x)-R_d(b)&a=0,\\R_d(b)-R_d(x)&a=1.\end{cases}
$
No future step requires that after neutral peels the physical caps equal these canonical representatives; only the same scaled (D,E) identities are needed.

The true independent exterior update is
$
g=\begin{cases}[\delta\le0]&l=0,\\[\delta<0]&l=1,\end{cases}\qquad
r=\begin{cases}R_{d+g}(B-\delta)&l=0,\\R_{d+g}(\delta+9gB)&l=1.\end{cases}
$
Indeed, writing (X=(P/B)(B-\delta)-l), division at G yields (R_k(A')=r\) for (l=0\), and (P-1-r\) for (l=1\); the assumption (k\ge d+1\) justifies the padding and division. Also (V'=y) for (l=0), else (P-1-y). Thus (E'=y-r\) for (l=0\), (r-y\) for (l=1\). Set (L=[E'<0]\), (z=E'\) when (L=0\), otherwise \(-1-E'\). The new tuple is \((l,L,y,z)\), with the new (b=r), and the same scaled relation for (D'\), as follows by reversing (V',A'\). It is admissible whenever the new rank fits: nonnegative (r,z\) are manifest, and the actual proper leading (A'\) follows from the original positive width nondecrease. At a same-sign flat the magnitude decreases strictly (\(z=y-r<y\) because (r>0\) for (l=0\); (z=y-r-1<y\) for (l=1\)).

In fact every abstract G flips sign, independently of the inner K. Write \(H=y+l\), with (u=x\) if (a\ne l\), else (u=x-y-l\). Then \(\delta=(-1)^l(R_d(u+H)-R_d(u))\), with (0\le u\le u+H<B\). If (H>0\), let (j\) be the largest original decimal digit position where \(u+H\) and (u\) differ. The digit difference there is strictly positive and all higher digits equal; hence \(H<10^{j+1}\). In each G branch the number reversed to compute (r\) is a multiple of (B\) minus \(R_d(u+H)-R_d(u)\). All its low positions before the reflected (j\) vanish, and at that position the digit is \(10-\Delta\ge1\). Reversing at width (d+1\) gives \(r\ge10^{j+1}>H\ge y\), so (L=1-l\). If (H=0\), necessarily (l=0\), \(\delta=0,r=1\), also flipping.

## Exact sufficient condition and rank debt

Take a single finite initial admissible tuple, (m,K\), and its deterministic autonomous exterior tuple sequence. At every time require the normalized inner guard (K+R_m(K)+1<10^m\); update the normalized core as above and peel any neutral outer pairs while retaining positive width. Let (p_t\) denote the total number of peels made before clock (t\), and (d_t\) the exterior rank. If
$
\sup_t(d_t-p_t)<\infty,
$
choose one initial (k\) at least (1+\sup_t(d_t-p_t)\) and make the finite original canonical caps. By induction the same true integer is represented after each clock and each neutral peel; (k_t=k+p_t\ge d_t+1\). Every guarded true step produces a nonpalindrome. Thus its first successor is an actual finite positive Lychrel seed in the convention requiring even the initial seed nonpalindromic. This is a constructive conditional reduction; **no tuple and core satisfying all-time conditions is known from this work**.

## Exact inverse relation on the exterior

For a target (y,z,l,L\), the value (r=b_{next}\) is fixed by the above four cases. A candidate prior (d,g\) determines \(\delta=B-R_{d+g}(r)\) for (l=0\), or \(R_{d+g}(r)-9gB\) for (l=1\). Let (H=y+l\). The decimal addition \(u+H\) has internal carries \(c_i\in\{0,1\}\), with (c_0=c_d=0\), and the exact reflected difference
$
R_d(u+H)-R_d(u)=R_d(H)-99\sum_{i=1}^{d-1}c_i10^{d-1-i}.
$
This follows by reflecting the digit equality \((u+H)_i=u_i+H_i+c_i-10c_{i+1}\) and collecting internal carry positions. Consequently the required carry code is uniquely determined by (H,\delta\); it must be a binary decimal tape with those endpoints. At each digit independently, the allowed (u_i\) satisfy (0\le u_i\le9-H_i-c_i\) for (c_{i+1}=0\), or \(10-H_i-c_i\le u_i\le9\) for (c_{i+1}=1\), intersected with \([0,9]\). Previous same/flip signs then give (x=u+H\) or (x=u\), and the proper leading gate above finishes the exact selector. This is not a recurrence proof by itself: predecessor choice must also preserve true inner guard, jointly enforce the growth/flip calendar, and reach uniformly finite roots.

## Exact computational checks (not a kernel proof of the conditional criterion)

`validate.js` checks 7,022 admissible outer states, 639,002 literal original reverse-add steps with independently reconstructed numbers, and 80,968 exact neutral peels. Both the integer step and the scaled D/E identity at its new moving cut agree. There are 104 same-F, 2,995 flip-F, 3,923 flip-G, zero same-G exterior cases. The analytic derivation above has no bounded-digit hypothesis; finite checks are a consistency receipt only.

## P29 fixed-macro relation exclusions

The authentic exterior interface P29 has a repeating eleven-clock calendar `00001110001` and normalized low sign sequence `00111010011` (0=F,1=G in the calendar; the final next sign wraps). These are the exact port data of the P29 phase family from the independently checked prior release. This statement is conditional on that actual repeating exterior waveform: it is not a claim that every actual head realizes it forever.

`p29-stationary.js` checks the complete all-spatial-width local temporal column relation, without a width or work cap. The normalized inner update is carry-correct: at each phase the temporal port stores incoming units carry e, inward high carry c, and high digit p pending at G. For a paired source sum s, independently choose the next inward high carry d in {0,1} satisfying floor((s+d)/10)=c. Its units carry is floor((s+e)/10), emitted digits are (s+d) mod10 and (s+e) mod10, complemented when sign flips, and the new paired sum is their sum at F or the old pending p plus the emitted low digit at G. There are exactly four G clocks. The last true unpaired digit, or empty even terminal, is checked by literal finite padded reversal with carry at each phase and the actual pending digit; two new paired columns are generated at the center, with parity unchanged.

We check only the following stationary use of this relation: after the full eleven clocks, defer all neutral peels until the end, and require the retained old source tape to occur unchanged (not merely share mass or modular residue). For p=0,1,2 peeled pairs this imposes output at each source column of 9 in the first p columns, and then the source sum p columns earlier. The finite state is exactly the chronological port stack and the p-symbol delay queue. The no-peel gate relaxes the requirement on the two new terminal pair sums, the one-peel gate relaxes the final terminal extension, and the two-peel gate checks the full delayed queue and exact center. Even the relaxed graphs are empty at the true terminal. Reachable graph sizes (vertices/arcs): 17/16, 409/408, 894/893, respectively, zero accepting terminal in every graph. Independent Node replay agrees. This excludes precisely these fixed eleven-clock stationary-tape resets under the P29 sign/calendar; it does not exclude variable or nonstationary tape evolution, another cut, another exterior, or decimal Lychrel existence.

Exact source identities independently replayed: validator `2844e2e0a990c7ba43d663b54227ea032007aebb`, P29 graph `2da66f33a9a2eabf058223bcfd1579a094082502`. Lean source identities for original arithmetic pieces: `316a333553fe22c16603e77e6c5f9b9ad85628ef`, `37ee7afeae899be3dbdc53fcaaa7eda4541f99bf`, `8f71828d65faa59dc7245f0b555da71d8c9a8070`. Root independently checked strict Lean 4.19 and official kernel replay for those three Lean modules only. The autonomous exterior proof/rank-debt induction in this note is mathematical, not claimed as an additional kernel theorem.
