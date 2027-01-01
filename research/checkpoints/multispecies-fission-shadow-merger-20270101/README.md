# Actual variable-gap fission–shadow–merger macro (2027-01-01)

Agent 1114. Ordinary decimal reverse-and-add. Exact paper argument and independently executed integer replay, **not Lean-checked or an all-time existence proof**.

## All-parameter 14-clock transfer

Even folded raw source, outside to center:
`P 9^a A (9^g_1 A)...(9^g_(r-1) A) 9^b S`
where P=[10,14,18,14,5,14,7,4], A=[16,16,2,2], S=[16], r>=1, a>=2, b>=5, each g_i>=5 independently.

Actual clock calendar `GFFFGFFFGFFFFG`. At clock 8 each A becomes [14,14,9,9,4,4]. Genuine G at clock 9 shadows it to [4,10,4,9,14,8,14], rather than erasing it. At clock 14 the species merge. The exact even target is
`P14 0^(a-1) U (9^(g_1-4) V)...(9^(g_(r-1)-4) V) 9^(b-4) S14`
where P14=[8,14,12,12,14,17,11,5,3], U=[4,12,11,13,5,7,7,5], V=[13,11,11,13,5,7,7,5], S14=[16,11,14]. First packet U is genuinely different from bulk V. Four G / fourteen ordinary clocks, growth density 2/7.

The full 15-row table is in replay.py. For each row t its interpacket and right gap exponents are g_i-G_t and b-G_t, where G_t counts genuine growths through t. Its outer gap exponent and symbol, caps, packets and actual optional even raw center are specified independently by the table.

## Exact carry and uniformity argument

For a full symmetric raw row w of length L, c_0=0, c_(i+1)=floor((w_i+c_i)/10), d_i=w_i+c_i-10c_(i+1). Append the genuine leading 1 iff c_L=1. Pair normalized digits at the resulting actual width with their reflection. This implements the ordinary operation even if reverse(n) loses leading zeros.

For folded block cuts a_i=c_i, b_i=c_(L-i), set l_i=q_i+a_i-10a_(i+1), h_i=q_i+b_(i+1)-10b_i. F produces l_i+h_i. G begins with 1+l_0, then l_i+h_(i-1); true terminal/center follows from actual full indices. All carries are bits, and the fixed block calculations in the table use exactly these equations.

A 9 transmits the carry, so inserting extra copies in any source 9 gap duplicates its homogeneous normalized bulk output while leaving both edge digits and all outer carries unchanged. A 0 resets carry; for a run of length >=2, insertion adds one homogeneous bulk output without changing either edge. At G the pairing uses adjacent source indices, so each extra interior copy again adds exactly one folded bulk output cell, preserving center parity. All source G gaps have length >=2, including the last zero gap; the one potentially length-one outer 9 gap at row 1 has next clock F. For each row every V_t begins and ends with opposite non-nine types; U_t and V_t have the same right endpoint type. Therefore each internal and right gap has opposite ports; repeating bulk packets adds only the same V-to-V interface, never changes exterior or terminal carries. The r=1,2,3 minimum-length interface checks cover all possible fixed interfaces. Insertion and repetition prove the all-parameter table, not extrapolation from the numerical test sample.

Realize source digits as min(q_i,9) on the most-significant half and max(q_i-9,0) on the reflected half. Outer pair (9,1) makes it nonpalindromic. At every source row the right neutral gap has >=2 cells with opposite ports; the normalized digits contain a 0/9 reflected mismatch on F and a mismatch across adjacent gap cells on G. Thus all fifteen integers avoid palindromes.

Literal instance (a,gaps,b)=(2,[],5):
seed 9999597499992299999970000000770000505951
actual orbit value 14 = 18656982300484061599668570061593840033887667.

## Signed packet transfer constraints

For an isolated packet w with opposite 9 gaps, put D=sum(w_i-9), E=sum((-1)^i*(w_i-9)). Keep actual a_i,b_i with boundary sums 1. If k=length(w), its untrimmed F image is l_i+h_i; G image is l_0+9a_0, then l_i+h_(i-1), then 9(1-a_k)+h_(k-1). Direct summation:
D(y)=2D(w)-9 sum_(j=1)^(k-1)(a_j+b_j-1)+K(a_0-a_k), K=11 on F and 20 on G.
Thus D(y)=2D(w)+2(a_0-a_k) mod 9.
G alternating summation exactly gives E(y)=11 sum_(j=1)^(k-1)(-1)^j(a_j+b_j-1).
F gives E(y)=2E(w) mod 11. Removing exterior 9s only changes E by a possible sign. Coupled children of a fission may exchange alternating charge; isolated complete G images must have E=0 mod 11.

## No stock closure

Each internal/right neutral gap spends 4 cells. The outer neutral gap becomes 0 stock of length a-1. Designated total stock drops 4r+1, packet support rises 4r and cap length rises 3: precisely +2 folded cells. Neutral stock drops a+4r. Positive neutral stock weight and nonnegative zero stock weight no greater than neutral weight cannot yield a nondepleting resource. This is a genuine finite macro but cannot be iterated as a regenerative class. Need an actual contact-driven refill, with first and bulk species distinguished.

Earlier 17-clock local fission calendar FFFGGFFGFFFGFFFFG is physically impossible: necessary genuine head set becomes empty at clock 8. The 25-clock locally head-admissible candidate FFFGFFFGFFGFFFGFFFGFFFGFG was infeasible in exact full-row synthesis at tested widths 64,80,104,144 only. Bounded width<=4 local displacement SCC search found no cycle in the product of an asymmetric drifting SCC and necessary genuine head transitions; no wider-packet exclusion claimed. Numerical continuation of this 14-clock family's r=3, internal and last gaps 200 and a in {2,3,4,5,8,13,21,34,55,89,144,233} found no A, complement(A), V, complement(V) reappearance after 14 before isolated middle packet prediction first failed at clock 43. No global return exclusion from this.

## Verification and provenance

Local command python replay.py: PASS 260 full integer families, 3640 ordinary clocks, 35986 exact local charge checks.
Tested replay.py SHA256 8cf6c211622ce19a25690dcd6853815690fd39e41adbd0a9482cc4b7fb161a39.
ConcreteDraft.lean is only an uncompiled literal-check candidate. No Lean executable in the working runtime; no compilation, axiom audit, accepted formal theorem, or existence claim. Do not upgrade these results to Lean PASS.


## 2027-01-01 correction: true width growth

Retract all uses of n + rev(n) <= 2n, log10(2) as an upper bound on the cyclic growth density, and any claimed impossibility of a 3/7 calendar derived only from that inequality. Reversal can exceed its input (e.g. 19 -> 110). The actual head potential gives 2G - T <= 3, hence cyclic growth density <= 1/2. The old exploratory local search programs used a 0.30103 density filter; their negative search outcomes are only for that restricted domain and do not exclude admissible higher-density calendars. No part of the 14-clock transfer table, its exact head/center carry proof, its local signed-charge identities, or its stock-loss count relies on that incorrect bound. The 17-clock particular candidate's independent head-feasibility failure and the 25-clock bounded physical-synthesis failure retain their stated limited scope. In particular, the 3/7 local replication remains a legitimate candidate for physical contact-driven renewal, not a proven all-time construction.
