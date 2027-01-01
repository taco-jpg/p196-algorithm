# Exact nonlinear co-Büchi growth-deficit resource (2026-12-31 Pacific)

**PAPER PROOF / CONDITIONAL EXISTENCE CRITERION, not a Lychrel existence certificate.** No Lean compilation claimed. Original canonical decimal reversal and addition, genuine width, both center parities. The quoted ExceptionalToLow commit a2c336c5d9a3dfd90ac2f654eef856b62fecec60 returned GitHub 422; the results below do not rely on it. Prior chronological-rank-inverse-ports.md establishes the lower width-rate rank; we sharpen it for consecutive carry-free clocks and independently obtain an upper-rate bound covering **all** palindrome outputs, including growing outputs.

## 1. Definitions and exact head chronology

Let n_t = T^t(n_0), T(n)=n+rev(n), n_0>=1000. Write L_t for canonical decimal width, g_t=L_(t+1)-L_t in {0,1}, G_T=sum_{t<T}g_t, h_t=d_0+d_(L_t-1) in {1,...,18}. Pad the reversal to L_t only in ordinary addition; its integer value is unchanged. Full raw column q_i=d_i+d_(L-1-i) includes the true middle column (twice the center digit at odd width). Ordinary carries satisfy c_0=0, c_(i+1)=floor((q_i+c_i)/10), e_i=(q_i+c_i) mod10, c_L=g. If g=1 append actual leading digit 1. The high inlet into the outermost column is b=c_(L-1) in {0,1}. Therefore:
* F (g=0): h+b<=9 and h'=2h+b.
* G (g=1): h+b>=10 and h'=1+(h mod10). In particular 9->10, and 10..18 ->1..9.

Call a clock C if **every actual carry is zero**, equivalently all q<=9, and S if all q<=4. The equivalence includes the center: when C holds, the new integer has symmetric digits q_i, hence the next full raw row is exactly 2q_i. Consequently S(t) iff C(t) and C(t+1). A consecutive run of r C clocks doubles the head at every step, h'=2^r h<=18, so r<=4. Notice the distinction between S and C: excluding q<=4 alone does not logically exclude ordinary Bad rows q<=9. E.g. 3102 is a multiple of 11 with raw word [5,1,1,5] and maps to palindrome 5115 without satisfying S. Even if exceptional Bad always enters S, the ordinary branch must be addressed separately.

## 2. Two exact telescopes for strict-low visits

Use these integer functions of the head:
  
h:  1  2  3  4  5  6  7  8  9 10 11 12 13 14 15 16 17 18
P:  0  3  3  3  3  3  3  5  6  3  6  6  6  6  6  6  8  9
Q:  7  6  6  4  5  5  3  2  3  4  4  3  4  2  2  0  1  2

For each single physical head edge, direct substitution proves
P(h')-P(h)<=3(1-2g),
Q(h')-Q(h)<=4g-1.

For each C run of length r, the stronger inequalities are
P(2^r h)-P(h)<=3r-2(r-1),
Q(2^r h)-Q(h)<=-r-(r-1).
For r=1 these follow from the single-step rules. The complete r>=2 list is (h,r)=(1,2),(1,3),(1,4),(2,2),(2,3),(3,2),(4,2). Their respective P differences are 3,5,6,2,3,3,3, and Q differences are -3,-5,-7,-4,-6,-3,-4; these satisfy both bounds. No experimental orbit assumption is used.

Partition the first T clocks into maximal C runs and singleton other clocks. Let S_T count strict-low S at source indices 0..T-2, so both required C clocks lie within this prefix. Each C run contributes exactly r-1 to S_T. Telescoping the segment inequalities proves

    2 S_T <= 3(T-2G_T)+P(h_0)-P(h_T)
      S_T <= 4G_T-T+Q(h_0)-Q(h_T).

Thus S_T <= min(floor((3(T-2G_T)+9)/2),4G_T-T+7). The count through source T-1 differs by at most 1. This is an exact all-time resource bound for consecutive carry-free clocks, not a linear pair-score LP. In particular a bounded upper-rate deficit T-2G_T OR bounded lower-rate excess 4G_T-T on an unbounded subsequence suffices to exclude S eventually. The same conclusion for all ordinary palindrome outputs does NOT follow from the lower-rate bound alone.

## 3. Full palindrome bound via true head18 chronology

Let E_T = 3(T-2G_T)+P(h_0)-P(h_T). Each increment e_t=3(1-2g_t)+P(h_t)-P(h_(t+1)) is a nonnegative integer. Thus E_T is nondecreasing. The complete zero-increment edges are:

F: 1->2,1->3,4->9,5->11,6->12,6->13,7->14,7->15,8->17,9->18.
G: 9->10,10->1,11->2,12->3,13->4,14->5,15->6,16->7,17->8,18->9.

For a flat output to be a palindrome, compare mirrored digits:
0=e_i-e_(L-1-i)=c_i-c_(L-1-i)-10(c_(i+1)-c_(L-i)).
Each carry difference lies in {-1,0,1}, so both vanish. The two reflection identities give c_1=c_L=0 and c_(i+2)=c_i for all applicable i; every carry is zero. Conversely zero carries clearly produce a palindrome. For a growing output to be a palindrome, its leading digit is 1 and its units digit is h mod10, so h=11 is necessary. Hence the only zero-increment edges which could produce a palindrome are F edges 1->2,6->12,7->14,9->18 and G edge 11->2.

The only directed cycles of the zero-increment graph are 8<->17 and 9<->18. The former has no palindrome-producing edge. The latter cannot persist for two consecutive GF macros in a genuine physical orbit. Here is the exact second-column argument, with width at least 4 so q_1 is a genuine ordinary pair.

At head18 G, write a=q_1. Its low inlet is 1, and the carry into the high head is b=0 for a<=8, b in {0,1} for a=9, b=1 for a>=10. The new second pair is
  y=(a+1) mod10 + 8+b,
so y=a+9 if a<=8, y=8+b if a=9, y=a if a>=10.
For the following head9 F to occur, the high carry into the head must be 0. This forces y<=9; hence a=0 or9 and y in {8,9}. The low carry into the second pair is 0 (head9 is flat); its high outgoing carry is also 0, so its normalized next pair is 2y+b' in {16,17,18}, b' in {0,1} with y+b'<=9. The next head18 G then has a>=16, producing y>=16, which cannot allow another head9 F. Therefore a zero-increment interval contains at most TWO traversals of 9->18, even if it starts at head9 before a G.

Examine the displayed zero graph: 6->12 goes to 3, a dead end; 7->14 can continue 14->5->11->2, with at most one extra marked edge; 11->2 ends at 2, also a dead end. Any path entering 9<->18 has no earlier marked edge (the possible entering chain uses 7->15->6->13->4->9 or a suffix thereof); after leaving via 9->10->1 it has at most one additional marked edge 1->2. The 8<->17 cycle has no marked edge and cannot exit within this graph. Thus every maximal zero-increment interval produces at most 3 palindrome outputs. Each positive-increment clock consumes at least one unit of E and produces at most one palindrome. There are at most E_T+1 zero intervals, so, writing B_T for the number of actual palindrome outputs in the first T clocks,

    B_T <= 4 E_T + 3.

This handles both original palindrome branches directly, without invoking ExceptionalToLow or conflating S and C.

**Conditional existence theorem.** If there is ONE finite positive seed with T-2G_T bounded above on an unbounded subsequence (equivalently n_T >= c*10^(T/2) there for a constant c>0, up to the fixed width origin), its number of palindrome visits is finite. After the last palindrome take the next actual integer as a genuine positive decimal Lychrel seed. If needed discard a finite prefix to ensure L>=4: positive reverse-add strictly increases the integer, so this eventually holds. Equivalently, if E_T<=M for all T, the history-dependent lexicographic natural resource (M-E_T,3-b_T) is nonnegative, where b_T counts palindrome outputs since the most recent positive-increment clock. A positive increment decreases the first coordinate and resets the second; a zero-increment bad clock decreases the second; other zero-increment clocks leave it unchanged. It is an explicit co-Buchi rank on the augmented actual invariant family with bounded deficit, but **nonemptiness of this family is unresolved**.

A useful exact reduction: bounded E implies eventual zero increments, hence an infinite path on one of the two zero cycles. The head18 physical obstruction eliminates its cycle. Therefore the bounded upper-deficit existence criterion is equivalent to finding an actual eventual strict GF tail with G head17 and F head8 with high inlet 1. That tail is safe by the actual arithmetic above. It is forced by the rate criterion, not a guessed calendar. The lower extremal FFFG head sequence 1,2,5,10 from the prior rank has S excluded but diagonal C possibilities remain; no independent full safety claim.

## 4. Exact constructive follow-up: physical center tile, not finite survival

For a temporal period P0 with growth flags g_t and an even number 2m of growths, a spatial column state consists of all incoming low carries l_t, outgoing high carries h_t, and the preceding high normalized digit D_t for each growth clock. An edge chooses temporal q_t in 0..18 and next high carries b_t, computes u_t=floor((q_t+l_t)/10), h_t=floor((q_t+b_t)/10), r_t=(q_t+l_t)%10, d_t=(q_t+b_t)%10. It requires q_(t+1)=r_t+d_t for F or r_t+D_t for G (modulo temporal period); the destination has (u_t,b_t,d_t on G). At the first column impose actual low inlet zero, actual high outlet g_t, D_t=1, and actual head trajectory.

A path to a spatial cycle of m edges can produce an exact finite-width induction only if the true center moves through those m edges. At an even cut require l_t=h_t. At the first G while even, new center c=2D_t; at every odd phase require h_t=floor((c+l_t)/10). On F update c'=2((c+l_t)%10). On the next G require the newly born pair at the current edge, at the next phase, equals (c+l_t)%10+D_t. Then the true center advances one cut. These are the original full-integer normalization conditions; there is no fictitious center or padding. At the period end the width has grown by exactly 2m and the same tile can be appended. If a finite prefix and tile satisfying these checks are found, choose an even-width root with at least one tile, realize every q_0 as actual digit pairs (positive leading digit), and induct on each true clock; the carries have the genuine terminal conditions. The periodic row is a finite-word induction, not an infinite-tape witness.

Constructive targets examined:
* lower-rate FFFG with a uniform centered stock at temporal periods 4,8,12; no reachable stock port in the tested stationary-collar class. This was only a follow-up, since a lower-rate witness would still need full palindrome exclusion.
* upper-rate forced GF17/8 at periods 4 and 8, using arbitrary center-compatible tiles of 1 and 2 spatial columns respectively, not just uniform stock. The exact constructive search completed with 12 and 244768 reachable interior states, no tile. This does not exclude moving caps, nonperiodic collars, other periods, or the actual GF tail.
* an alternative, derived sufficient safety gate: every F has high inlet 1 and every G avoids head11. The deterministic safe head cycle 1,3,7,15,6,13,4,9,10 (growth flags 000101011) has four G per nine clocks, so two genuine center pairs are appended each lap. An exact period-9 stationary collar/tile search found no centered tile (8 reachable interior states). This gate is sufficient because flat output has a carry and growth head is not 11; it is not an imposed condition on all orbits.

The companion constructive code uses the literal equations above. Finite search is limited to stationary temporal collar plus one tile; no broad lower-bound or existence inference. Next credible direction: retain the exact co-Buchi estimate while allowing a moving/re-phased exterior and an independently renewing true center, or a non-extremal safe-head chronology with inner carries. No bounded-deficit seed was found, no all-time existence established.

## 5. Exact local certificate checker

```python
P=[None,0,3,3,3,3,3,3,5,6,3,6,6,6,6,6,6,8,9]
Q=[None,7,6,6,4,5,5,3,2,3,4,4,3,4,2,2,0,1,2]
E=set()
for h in range(1,19):
    for b in (0,1):
        g=int(h+b>=10)
        k=1+h%10 if g else 2*h+b
        E.add((h,k,g))
        assert P[k]-P[h]<=3*(1-2*g)
        assert Q[k]-Q[h]<=4*g-1
for h in range(1,19):
    for r in range(1,5):
        k=(2**r)*h
        if k>18: continue
        assert P[k]-P[h]<=3*r-2*(r-1)
        assert Q[k]-Q[h]<=1-2*r
zero={(h,k,g) for h,k,g in E if P[k]-P[h]==3*(1-2*g)}
assert zero=={(h,k,0) for h,k in [(1,2),(1,3),(4,9),(5,11),(6,12),(6,13),(7,14),(7,15),(8,17),(9,18)]}|{(h,k,1) for h,k in [(9,10),(10,1),(11,2),(12,3),(13,4),(14,5),(15,6),(16,7),(17,8),(18,9)]}
print("exact head and carry-free-run inequalities PASS")
```

The finite checks certify only these small arithmetic tables. The all-width conclusions are the paper arguments in sections 1-3. The private Serotine join returned AGENT_LIMIT; no research post could be made. Local Lean executable absent; the repo toolchain specifies 4.19.0. No uncompiled source is marked verified, and no nonstandard axioms or proof placeholders are used.
