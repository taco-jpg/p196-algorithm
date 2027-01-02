# Heterogeneous paired-run selector: two consecutive genuine rank gains

Status: exact three-clock construction, not an all-time proof. Distinct from the fixed-amplitude pair-run substitution in 6f790965aa9565dbdc5fa9bce24636b24b33c1fe: the residue profiles use a collision of *different* paired amplitudes under a third physical clock, and the first factor gain can have an arbitrary multiplier.

Set Q=10000, k>=2, ell=2k, S_j=(Q^j-1)/(Q-1). Use two amplitude pairs
(A0,C0)=(4588,2146), (A1,C1)=(4868,2316).
Each C=11000-rev_4(A), A=11000-rev_4(C); all digits are positive and units >=2.

Choose m congruent k modulo ell. In the high half of m base-Q blocks choose exactly one singleton start j_r for each residue r modulo ell, with type 0 if r<k, type 1 otherwise. The top singleton is j_(k-1)=m-1. Additionally, choose any finite list of layers (t,a), t>=2, a in {0,1}; each layer has one constant-A_a run of length t starting in every residue class modulo ell. Leave at least two empty Q-blocks between all distinct runs, including the high runs and their reflections. The choices exist: place all high runs sequentially with arbitrary gaps adjusted modulo ell, put the specified top singleton last, and translate all high starts by a sufficiently large common multiple of ell before setting m=1+max end. Reflect a run (j,t) to (m-j-t,t). The low endpoint is a singleton.

Define H=sum A_a S_t Q^j over high runs, and B=sum [A_a Q^j+C_a Q^(m-j-t)] S_t. Then, for ordinary decimal F(n)=n+rev(n),

N0=(Q-1)(H+1),
N1=(Q-1)(Q^m+B+1),
N2=11(Q-1)B,
N3=sum (Q^t-1)[D_a Q^j+E_a Q^(m-j-t)],

where (D0,E0)=(99836,47201), (D1,E1)=(96096,50941).

## First two clocks: actual decimal borrows

For (Q-1)(J+1) with true quotient width d, use signed columns h_(i-4)-h_i+9[i<4] and the ordinary borrow b_i. Under true product width d+4,
rev((Q-1)(J+1))=(Q-1)(10^d-rev(J))+99 W,
W=sum b_i 10^(d+3-i), i=1,...,d+3.
This follows by reversing the normalized columns and telescoping the borrow correction. For H, the borrow is exactly 1 at indices 4j+1,...,4(j+t) of every high run: it starts on a positive units digit, persists within the positive repeated run, and clears on the first following zero block (or high tail). Width is 4m+4. For each such run, 99W/(Q-1) contributes 11000 S_t Q^(m-j-t); subtracting the reversed amplitude gives C_a S_t Q^(m-j-t). This yields N1.

In J=Q^m+B, quotient width is 4m+1. All occupied runs except the bottom singleton generate identical borrow intervals. The bottom singleton starts in the +9 raw columns, so its entire interval has no borrow; it clears across following zeros. At the top, the extra digit 1 does not interfere with clearing, since the units digit of A0 is 8. Thus true N1 width is 4m+5. The shift by one decimal multiplies the W term by 10; rev(J)=1+10 times the reflected, digit-reversed B. For every block, the sum of the block and the reversed opposite block is 11000 if occupied, 0 otherwise. Substitution gives N2=11(Q-1)B: the missing bottom-singleton correction is exactly 11Q^m in the quotient, cancelling its extra top term. No padded smaller integer or hypothetical clock is used.

## Third clock: heterogeneous collision

Write P_t(c)=c(Q^t-1). N2 is a sum of packets P_t(11A_a), P_t(11C_a), each of literal width 4t+5. Since successive starts differ by at least t+2, packets occupy disjoint decimal intervals, and their ordinary reversal is exactly reflection of these intervals in width 4m+5.

For t>=2 and any of the displayed five-digit coefficients c, decimal complement gives
rev(P_t(c))=(100000-rev_5(c-1))(Q^t-1).
Proof: the literal word is the five digits of c-1, then 4t-5 nines, then the five-digit complement 99999-(c-1). Reversing the word gives the formula. For t=1 this identity is not general, but direct multiplication checks it for each of the four INITIAL coefficients 50468,23606,53548,25476; their corresponding reversed coefficients are 23595,49368,25465,42548 respectively. Therefore the displayed N3 formula is exact, including each overlapping stride-borrow run and arbitrary unequal run lengths. All resulting coefficients are five-digit and below 100000, so no interpacket carry or width change occurs.

The collision is
D0+E0=D1+E1=147037,
but A0+C0=6734 != A1+C1=7184.

## Genuine rank selection, not merely a congruence trajectory

For the singleton layer, reflection sends residue r to k-1-r modulo ell, preserving the two profiles. Thus modulo Q^ell-1, B has singleton contribution
(6734+7184 Q^k) S_k.
Every extra run layer has one start in each residue class; its reflected starts also cover every residue. Hence it contributes a multiple of S_ell to B. For N0, H mod S_k=0; for N1, B mod S_k=0 and Q^m mod S_k=1, so N0 and N1 are NOT divisible by Q^k-1 (their quotients by Q-1 are respectively 1 and 2 mod S_k).
N2 is divisible by Q^k-1, but not Q^ell-1: the latter would require Q^k+1 dividing 11(6734-7184)=-4950, impossible. All extra layers are multiples of Q^ell-1 after multiplication by Q-1.
For N3, the singleton contribution modulo Q^ell-1 is 147037(Q-1)S_ell=0. Every extra run layer also vanishes modulo Q^ell-1, since its coefficient sum is a multiple of Q-1 times S_ell. Therefore N3 is divisible by Q^ell-1.

These are actual successive factor gains 4 -> 4k -> 8k on a single finite trajectory (not a claim that these are the maximal factors). Safety: N0 begins 4 and ends 9; N1 begins 1 and ends 3; N2 starts with 504629532 and ends with 236036394, so begins 5 and ends 4; N3 starts 998260164 and ends 471962799, so the leading three digits 998 differ from the reversed final three 997. Widths are exactly 4m+4,4m+5,4m+5,4m+5.

## Exact closure obstruction and next pivot

The very next physical clock destroys the intermediate factor Q^k-1 for every k in this unmodified class. Long-run layers still contribute multiples of Q^ell-1: the complement identity applies to all five-digit N3 coefficients for t>=2 and the starts remain balanced. The singleton packets after N3 are:
type 0: 998260164, 471962799, reversals 461062899, 997269174; total T0=2928555036, residue 7920 mod 9999.
type 1: 960863904, 509359059, reversals 409368069, 950953905; total T1=2830544937, residue 8019 mod 9999.
Consequently N4 mod (Q^k-1) is (T0+T1)S_k, nonzero because T0+T1=5940 mod 9999. Also N4 mod 9999 = 5940*k mod 9999; for k not divisible by 101, even the original rank-4 factor is lost.

This identifies the exact repair problem: add genuinely nonuniform singleton profiles with compatible third-clock collisions and fourth-clock defect cancellation, then establish reusable reentry with variable packet widths. Balancing a fourth-clock residue alone would not establish recurrence. Fixed-clock doubling cannot be iterated forever from a finite root: width grows by at most one per original F clock, and any safe positive multiple of 10^p-1 has width at least p+1. Thus unbounded rank gains need growing dwell times, or a different invariant.

Replay: companion Python checker, 24 constructions, 72 exact transitions, 96 nonpalindrome rows, fourth-clock obstruction in every case, literal widths up to 46601 digits. The proof above is all-parameter for k and arbitrary finite layers and gaps; testing supplements it. No Lean execution available in this environment, no Lean claim. No bounded roots/arbitrarily deep safe paths, infinite orbit, or Lychrel existence claim.
