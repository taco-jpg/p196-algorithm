# Run 27 fixed-family growing ancestor cannot retain its signed rank

2027-01-02. Exact finite prefix relation for the published P U^k V family of run27.md at immutable blob 568f0e0e97963e6ed2a2ec5e9a10c91b55ddc05e. Distinct from the forward Z/Vnext analysis. This does **not** exclude the valid growing ancestors, or their same-next rank-s signed aliases; it rules out the literal growing image N2 itself carrying that factor for this fixed raw family. It does not exclude other product words or later recurrence.

## 1. Physical tape decomposition and rank carry

Use h=20+4k, s=2h+4, L=3s−2, labels (a_i,b_i,e_i) for P U^k V, i=0..h−1, and a_h=b_h=7. Let lowercase g denote the word called a in run27: g=[a_0,...,a_(h−1),7,b_(h−1),...,b_0]. The original raw q=(1+x^(s+1))(g | 4,14,4 | reverse g) has true length L, symmetric ordinary folded half (zero-indexed) exactly

    a_0,...,a_(h−1),7,b_(h−1),...,b_0,4,14,4,b_0,
       a_0+b_1, a_1+b_2,...,a_(h−1)+7 .

The first a_0=10 and b_0=4. This is actual ordinary folded half, length L/2=3h+5; no padding, no extra central slot. For any true growing predecessor X of width L−1 with N2=T(X) and raw(N2)=q, let the ordinary G inverse state be (p,a,b) where p is previous raw(X), a the low outgoing bit, b the high outgoing bit. Its next state (r,c,d) consuming folded symbol v obeys
    c=floor((r+a)/10), b=floor((p+d)/10),
    r+a+p+d=v+10(b+c).
The actual lower digit emitted in this step is r+a−10c; upper digit p+d−10b. All raw symbols 0..18 and carry bits0/1; because a is an actual outgoing low bit of previous p, p≤9 if a=0, p≥9 if a=1. The initial state is (9,0,1): N2 growth leading1, raw head10, units9, so raw X head9 with outgoing low0 and high1. This is the entire exact possible G inverse relation. We do not require any auxiliary product-port or prescribed signed e bits, making the exclusion stronger than a fixed J loop.

Suppose N2 divisible by R_s=10^s−1. Fold its actual digits into residue sums t_j, j mod s (at most3 digits each). Each rotated residue evaluation is a positive multiple of R_s, so the cyclic outgoing rank carries c_j=(Σ_i t_(j+1+i)10^i)/R_s are positive integers satisfying t_j+c_(j−1)=10c_j. A maximal c has 9c≤max t≤27, hence every c in {1,2,3}.

For 1≤j≤h, the actual t_j is the sum of three digits:
* lower digit output at q_j=a_j (high traversal moving inward through a symbols);
* lower digit output at q_(s+j)=a_(j−1)+b_j (overlap traversal);
* upper digit output at q_(s−3−j)=b_(j−1) (backward traversal). Indeed the third residue j+2s reflects about L−1=3s−3 to s−3−j=2h+1−j.

Its reflected residue j'=s−3−j has t_j+t_j'=Q_j=a_j+a_(j−1)+b_j+b_(j−1), from the fixed raw sums. Rank carry states moving inward along the two residue sides therefore update as follows. Given left c_l=c_(j−1), right c_r=c_j', and the previous backward traversal's emitted upper digit bh, use the three G transitions consuming A=a_j forward hi, B=b_j **backward** lo, and a_(j−1)+B forward overlap. Form t=(forward lower)+(overlap lower)+bh; then
    t+c_l=10 c_l',    Q_j−t+c_r'=10 c_r .
Both new carries must be in {1,2,3}. The new stored bh is the upper digit of the backward transition, needed for the NEXT residue column. This one-step lag is essential. No prescribed signed payload e_j is used.

## 2. Exact initial frame

The five consecutive G transitions from the unknown lo state before b_0 to the state o after the fixed frame consume [4(b_0),4,14,4,4(b_0)] and emit (low_i,high_i), i=0..4. The start hi state is fixed (9,0,1). In the true residue column frame:
    t0 = 9+low_4+high_1,
    t_(s−3) = 18−t0,
    t_(s−2) = low_2+high_3,
    t_(s−1) = low_3+high_2.

The last two columns have only two positions, reflected to each other. Enumerate the three rank carries cA=c_(s−3), cB=c_(s−2), cC=c_(s−1) and c0, r0=c_(s−4), all positive ≤3. Impose the four real cyclic equations
    t_(s−2)+cA=10cB,
    t_(s−1)+cB=10cC,
    t0+cC=10c0,
    t_(s−3)+r0=10cA.

Store (hi,lo,o,high_0,c0,r0). This finite state retains every possible actual growing inverse rank-s path; it may include paths that fail later physical center constraints, but no accepted physical path can be lost. This is a necessary-prefix relation, not an assertion that every finite state extrapolates to a genuine complete predecessor.

## 3. Fixed prefix kills every rank-compatible G ancestor

The exact local finite state closure gives:
    physical G states40;
    frame paths6;
    rank-compatible frame choices2;
    distinct initial states2;
    after labels P[1:] = (0,4),(4,10),(3,1),(3,11),(3,10),(4,10):
       4,8,2,4,0,0 states.

Thus the required relation is empty before any copy of U, independently of k and independently of physical terminal center. Every actual complete predecessor must satisfy the relation, so this is a proof for all k≥0 by prefix contradiction. There is no general graph exploration or rank/seed grid. Neither the selected J state nor the path extracted by run27_witness.py is assumed; all original G ancestry paths of the fixed raw word are included. A distinct product word, a shorter/longer physical route, an actual later rank regain, and the genuine same-next alias N=(10^s−1)H are untouched.

The failure also gives an exact redesign constraint: after P[1..4] the four candidate states have stored bh=9 and both rank carries1, lo=(18,1,1), hi=(3,0,0) or (13,1,0), overlap=(4,0,0) or (14,1,0). A state with raw13/14 and high outgoing0 admits no next G transition (even with incoming bit0). For the remaining hi3/overlap4, any next label (A,B,E) gives t=A+B+5−d1−d2 where d1,d2 are new high bits. The required fifth E=1 label forces A+B=13 and Q=27, so the rank equations demand t=19, but t≤18 for every label with that sum. An E=0 replacement would have A+B=4,Q=18,t=9 and require d1=d2=0. Then nonnegative emitted lower digits require A≥3,B≥1, uniquely suggesting (3,1,0). But the backward transition consuming B=1 into lo=(18,1,1) has emitted lower digit at least 18−10=8, exceeding its folded symbol1. Hence even that uniquely forced E=0 alternative is impossible with the same preceding rank prefix. One must redesign before this label (or leave the rank-s literal-ancestry requirement), not merely change its terminal e bit.

For illustration, the published J→J four-label U loop itself has two internal paths, differing in its hi second state [4,0,0] versus [13,1,1]. Its actual rank digit-column sums on successive internal cycles are [17,10,9,9] or [17,9,10,9]; t=10 already violates 10c=t+c_prev with positive c_prev≤3. The stronger prefix closure above does not require these ports.

## 4. Adjacent larger minus rank excluded at the same width

Since Y has the actual plus factor 10^u+1 with u=s+1, the directly adjacent larger minus factor is a natural selector. For any width-L same-raw representative, fold its actual digit columns modulo u. Residue j=s−2 contains precisely positions j and j+u=2s−1, which reflect into each other about L−1=3s−3. Its column sum is thus the fixed marker q_(s−2)=14. As before, all cyclic carries are positive ≤3 because every column has at most three digits. But 14+c_prev∈15..17 cannot be divisible by10. Thus this width-L representative cannot carry 10^(s+1)−1, regardless of its ancestry. The existing actual plus factor at Y is unaffected. No other rank or alternate true width is asserted.

## 5. Verification and status

Standalone local Lean exact finite certificate `Run27RankAncestor.lean` blob 165f27002502c65f35ac1139aba6b15daeeaf158 enumerates the 40 carry states, frame relation and both rank directions, then proves all six emptiness counts with ordinary `decide`. Paper supplies the original-word indexing and cyclic carry adapter. Strict Lean4.19 and official kernel replay pending (normal executor unavailable). No native_decide, no changed original definitions.

Independent executable JS blob 15ad00e7fd36e0739671d4fedde0c7e214fb54cd derives the same counts by direct finite transitions. It also constructs an arbitrary actual growing predecessor on the literal k0 raw word, obtains true widths X129,N2/Y130, validates every reflected raw sum, verifies each j≤h digit-column sum against all three traversal indices and all four frame residues against direct digit folding. At this control the actual beginning residue sums are [9,9,9,9,9,18,10], the four frame column sums are [9,9,9,9], and N2 mod (10^44−1) is 809999909090909990909090999991900000. X,N2,Y are all literal nonpalindromes. This verifies the local indexing; proof of all-k rank exclusion is the exact prefix relation above, not a finite trajectory extrapolation. No further clocks are taken.
