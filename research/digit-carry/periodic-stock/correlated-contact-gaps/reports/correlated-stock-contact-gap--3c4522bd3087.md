# Correlated P53 stock rays: geometric contact gaps and terminal bottleneck

2026-12-31 Pacific. **PAPER PROOF and exact arithmetic replay, not Lean-verified. No decimal Lychrel existence theorem.** The original definitions and decimal operation are unchanged. This analysis does not implement the separate growth-SCC reverse-cover search. It addresses thin correlated stock families, which are not excluded by the previous positive-entropy counting argument.

Pinned source: [Recovery962P53PeriodicAncestralAlphabet.lean](../centered-stock-relay/Recovery962P53PeriodicAncestralAlphabet.lean), exact Git blob 13a851a7415318c4bd68a19ee1a22047559f299f. Its existing five-step complete physical ancestry is G,F,F,F,G with true center coefficients 10 and 18. The present argument uses the phase-5 endpoint, not the rootless prescribed phase-0 ancestor. The local front formulas agree with [P53 neutral split front balance](../centered-stock-relay/p53-neutral-split-extreme-front-balance.md) and [P29 odd resource exchange](../centered-stock-relay/P29-odd-resource-exchange.md); the new conclusions concern arbitrary alternative return histories to a sparse affine ray and the quantitative obstruction to a contact reset.

## 1. Geometry of the actual endpoint ray

Write A,B,C for the pinned literals; A,B have length 52, C length 53, and B=reverse(comp A), comp x=18-x. None of A,B,C,comp A,comp B contains 0 or 18. The actual phase-5 endpoint has entry

    A 9^(u+7) B 18^(v+8)

followed by an arbitrary fixed ordered list of long and short tiles, then 18^5 and true center coefficient 18:

    L = comp A 9^(a+7) comp B 0^(b+5) A 9^(c+7) B 18^(d+8)
    S = C 0^(a+9) A 9^(b+7) B 18^(c+8).

Absorb the final 18^5 into the terminal high stock. All maximal paired extreme runs are precisely these stocks, alternating 18,0,18,...,18, and the terminal stock is genuinely centered (middle digit 9). The outer coefficient is 1. All variable stock lengths may be affinely correlated in one nonnegative integer parameter n with nonnegative integer slopes, rather than chosen independently. Put M(n)=M0+S*n for the half-width (S>0). The actual digit width is 2*M(n)+1. The special case all source parameters equal n with l long and s short tiles gives

    M(n)=124+235*l+181*s+(2+4*l+3*s)*n.

In that case all extremes grow, and their minimum length is at least n+5, regardless of the fixed tile order.

## 2. Geometric contact-gap theorem (arbitrary genuine clocks)

Use the literal original carry equations, with q the paired sum, l_i the low entering carry and h_i the high leaving carry. At each pair,

    a_i=(q_i+l_i)%10, l_(i+1)=floor((q_i+l_i)/10)
    b_i=(q_i+h_(i+1))%10, h_i=floor((q_i+h_(i+1))/10).
    F: y_i=a_i+b_i.  G: y_i=a_i+b_(i-1).

The initial delayed digit on G is the real overflow 1. The ordinary terminal equations, not a fictional continuation, handle the parity change. For a maximal extreme E^r, E=0 or 18, with r>=2, pass to the complement convention when E=18: replacing q,l,c_out,d by 18-q,1-l,1-c_out,9-d preserves the column equation. This is local complementation, not a claim that the complemented full numeral has a valid exterior.

In the zero convention let a in 1..18 be the nonzero boundary coefficient, c in {0,1} its carry from the nonextreme side, and kappa=floor((a+c)/10). On F the front advances into the stock by one if kappa=1 (new front rank 1); otherwise it stays (new rank 2a+c). On G the exterior front advances one, the interior front stays at its old coordinate, and their new rank is a%10+kappa. These follow because the extreme side supplies carry zero: if a sends a carry into the extreme, the adjacent extreme emits a 1; otherwise the boundary itself emits a nonzero coefficient. The G shift uses the previous high digit, yielding a%10+kappa at the new front. Both boundaries stay nonextreme. Thus distinct tracked maximal runs stay separated and ordered until one reaches length <=1. In the centered case the same exterior law holds; the true center stays extreme because the stabilized terminal carries are both 0 (or both 1 under complement). The total pair count grows by at most one on G, so the centered stock is also nonincreasing, losing at most one per clock.

For quantitative erosion put p(1)=3, p(2..3)=2, p(4..7)=1, p(8..18)=0. The local F inequality is 4*d+p(a)-p(a')<=1, where d is front advance; on G, p(a)<=p(a'). The 36 possible rank/carry pairs verify both inequalities (see replay). Summing for both fronts, for F flat and G growth clocks up to first contact,

    4*(r_initial-r_final) <= 2*F+4*G+6.

For a centered stock the single-front bound minus the increase in pair count is no larger than this two-front bound. This holds through the first transition from length >=2 to length <=1.

There are at most four consecutive F clocks at any positive width >=2. Indeed for a flat step the positive outer sum q is at most 9 and the new outer sum is 2q+b >=2q, with b in {0,1}; four consecutive doublings leave q>=16, forbidding a fifth. Hence F<=4*(G+1) on any segment. At first contact of any initial extreme of length r, necessarily

    4*(r-1) <= 12*G+14.

Suppose two actual phase-5 endpoints of the same fixed ray are connected forward, at parameters n<n', and every extreme length increases with n. If no tracked run reaches length <=1, each remains maximal and nonincreasing. Since the endpoints contain exactly the same number and ordered polarities of extreme stocks (no extreme inside any collar), the surviving runs must match the target stocks in order. This contradicts increasing target lengths. Some contact is therefore necessary, so with r_min(n) the initial minimum extreme length and actual G=2*S*(n'-n),

    24*S*(n'-n) >= 4*r_min(n)-18.                 (1)

This is independent of the calendar during return, the intermediate tile species, or the source's choice of prior ancestor. If r_min(n)>=alpha*n+beta, alpha>0, consecutive sufficiently large parameters on one orbit differ by at least a positive fixed fraction of n. In particular each fixed root visits O(log K) distinct ray endpoints with n<=K. A finite root set visits only O(log K) such endpoints. Thus the entire affine ray, or any positive-density subset of parameters, cannot be an inverse cover with uniformly bounded roots. The result is stronger for this family than merely excluding a bounded-decrement inverse rank: it excludes even full coverage of a slender ray with exactly one endpoint per width. It leaves open an exponentially sparse selection, nonaffine stock correlations, or a different endpoint language.

## 3. Exact protected macro for arbitrary pure-long tile lists

For the pure-long subalphabet the accompanying replay proves a parameter-uniform physical macro, not by extrapolating a finite scan. Use all stock lengths at least 12 in the starting word (the extra tail 18^5 is absorbed). The exact T24 calendar is (FFFG)^6, with true odd center 18 restored. Every nine stock gains 6, every nonterminal extreme stock loses 6, and the terminal 18 loses 3. Total paired width increases 3, as required.

The code constructs rows with all initial stock lengths 12 and m=0,1,2,3 long tiles. At each of the 24 steps the actual full symmetric raw word is normalized from zero low carry and with the genuine final carry. The initial and final centers are actual doubled middle digits. A direct integer reverse-and-add control independently reproduces every base row. For each individual stock, the marked interior column has exactly equal original cut state on entry and exit: (overflow,low,high,delay,started). It is therefore a true repeatable Walk loop in every clock. Insert arbitrary independent extra copies at these fixed marked columns. Simultaneous induction over clocks preserves the exact physical exterior and terminal (their states are unchanged), and repeats the emitted stock in each row. The final marked positions lie inside their required returned stocks. Every phase contains an odd paired sum in the fixed first 52 columns, so every physical realization is nonpalindromic. The verification with two and three long tiles checks equality of full ports at cuts 128+256*i, i=0,...,m-1, and equality of each repeated interior 256-column block at every input phase. Thus that interior block is itself a synchronized 24-clock loop, permitting arbitrary repetition or deletion, leaving the final terminal tile and actual center unchanged. This establishes the macro for arbitrary finite pure-long lists with independent stock padding, not only the checked tile counts.

One may iterate p laps by choosing sufficient starting stocks to maintain these reserves. This is a safe finite trajectory with exact variable-time correlated contact scheduling, but it has negative extreme drifts and is not an infinite witness.

## 4. Terminal bottleneck for sublinear postcontact reset

Consider an affine ray with fixed stock pattern, terminal high length r(n)=b*n+c (b>0), and total half-width slope S>=b. Suppose p protected T24 laps are followed by H ordinary contact/reset clocks, of which g are actual growths, returning to the same ray at n'>n. The all-long certificate supplies exactly the following facts while its stock reserves persist:

    terminal high after protected stage r_p=r(n)-3*p,
    preceding nine stock length at least 6*p,
    fixed terminal wall B of length 52,
    total growth in the protected stage 6*p.

The proof below also applies to mixed long/short lists if the same actual suffix and calendar laws are independently established through the protected stage; no periodicity of the short C wall is assumed. Let q'=n'-n. The exact endpoint width relation gives

    S*q'=3*p+g/2,    0<=g<=H.

Because the target terminal high is longer than the old r(n), its centered predecessor run must reach length <=1 during the reset; otherwise it stays centered and nonincreasing. Since that run loses at most one per clock, r_p<=H+1.

A homogeneous paired block has an exact finite-speed protected core. For a constant q, carry maps on {0,1} are idempotent: constant 0 if q<=8, identity if q=9, constant 1 if q>=10. Therefore both low/high carry streams stabilize throughout a block except at its ends. Under either F or G (previous high digit used), the interval with one column trimmed from each end emits a homogeneous block. Iterating H clocks leaves a homogeneous core of length at least 6*p-2*H from the last long nine stock, whenever this lower bound is positive. The right of the core is a suffix of length at most 52+r_p+H+ceil(H/2) <= 54+(5/2)*H: one column per clock trimmed at the inner end and at most ceil(H/2) new pairs from real growth. This proof permits any clocks or intermediate homogeneous coefficient, and uses the actual center.

The returned terminal high length is

    r(n')=3*p+r_p+(b/S)*(3*p+g/2)
         <= 3*(1+b/S)*p+(1+b/(2*S))*H+1.           (2)

It is at least 3*p. If the returned extreme stock does not overlap the surviving homogeneous core, its length is at most 54+(5/2)*H. Hence H >= (3*p-54)/(5/2). If it does overlap, the core must be 18, and maximality of the terminal stock includes the entire core, so

    6*p-2*H <= r(n').

Combining with (2) yields

    H >= [3*(1-b/S)*p-1]/[3+b/(2*S)].             (3)

If the protected core disappears altogether, H>=3*p, which also gives a linear lower bound. These alternatives prove that for S>b, an unbounded protected epoch cannot be followed by an o(p)-length reset into the same affine family. For any nonempty pure-long list, an unbounded protected epoch requires a growing nonterminal extreme reserve as well as the terminal reserve; therefore S>b is necessary. In the degenerate no-tile ray with only terminal stock varying (S=b), the obstruction vanishes; it does not itself provide the reset for that special case.

This identifies a concrete target for a geometric inverse rank: a genuine **linear-duration** contact/reset that either redistributes macroscopic homogeneous cores or changes the protected calendar before the terminal reserve drains. A constant-length regeneration after arbitrarily many protected laps cannot close this correlated mixed-stock architecture. Neither (1) nor (3) rules out all alternative histories or claims that a linearly long reset exists.

## 5. Reproduction and status

Run:

    python3 research/checkpoints/correlated-stock-contact-gap/replay.py research/checkpoints/centered-stock-relay/Recovery962P53PeriodicAncestralAlphabet.lean

The local replay (without optional source filename) passed: 36 local front rank cases, 38 complement identities, and the four T24 certificates (2/6/10/14 independent stock loops per clock; 0/1/2/3 tile ports). All 96 whole-integer steps agreed with the paired arithmetic. The A/B/C literals were also inspected directly from the pinned blob; none contains an extreme letter. Local replay SHA-256 930c4dec89126c2405c5252abef07aad77b981ca15e2c3960d83df03dac51f97, Git blob 18348a95ca38b30670d6af297a83a2c985fdef63. No Lean 4.19 executable or lake was available in this session. There is no new kernel-checked declaration and no new axiom. The mathematical proof obligation still outstanding is an actual safe inverse family with uniformly bounded roots, or a real forward-closed positive seed.
