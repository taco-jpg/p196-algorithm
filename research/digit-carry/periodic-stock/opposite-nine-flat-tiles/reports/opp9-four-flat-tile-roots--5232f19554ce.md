# Four-flat mixed tile roots for BBBD high-stock contact family

2027-01-01 Pacific. Original decimal reverse-and-add, folded coordinates exterior to true center. **Paper identities and exact executed arithmetic, not Lean-kernel verification or a Lychrel existence proof.** Parent: ../opp9-bbbd-high-contact-timer-20270101/README.md; recovered original stack head-budget README and recovery.py. The target here is a constructive inverse-stock birth and the bounded-root alternative to nonlinear contact renewal, not a cap scan.

## 1. Arbitrary mixed stock birth from actual finite roots

Define
    A=(1,1,6,7,7,12,7,8,7,11,4,11,8,15,6)
    C=(13,16,14)
    U0=(9,9,9,9)
    U1=(12,1,17,6)
    U2=(14,14,4,4).
For any word w of k>=1 letters over {0,1,2}, concatenate A, the tiles U_w in order, and C. Use actual even width. Split each pair into legal high/low digits, choosing high1, low0 at the first pair. This gives a positive finite integer for each word; distinct words give distinct folded words and integers. In particular the all-U1 source contains no ordinary9 at all.

**Exact identity:** the next four clocks are FFFF and the complete folded output is P2 ++ 9^(4k) ++ R, where P2=(17,1,3,3,8,4,9,0,8,6,2,7,9,14,9), R=(4,9,11). The actual center stays even throughout. This creates stock in parallel from independently chosen nonhomogeneous tiles. There are 3^k distinct source integers at a given k and 2^k with neither initial tile containing any 9.

Proof: use the original F equations q+l=10L+a, q+H=10h+b, output a+b, incoming cut (l,h), outgoing (L,H). At each of the four clocks, all three tiles have the same incoming AND outgoing port, respectively 01,10,01,01. Explicit tile evolution:
    U0: (9,9,9,9) at every clock;
    U1: (12,1,17,6) -> (4,4,14,14) -> (9,9,9,9) -> (9,9,9,9) -> (9,9,9,9);
    U2: (14,14,4,4) -> (9,9,9,9) -> (9,9,9,9) -> (9,9,9,9) -> (9,9,9,9).
For U1 the five successive spatial cuts at the first F are 01,10,01,10,01; at the second F they are 10,00,01,11,10. For U2 they are 01,11,10,00,01 at the first F and constant10 at the second. Other tile cuts are constant at the corresponding clock. The whole prefix/suffix traces are
    t0 A, C
    t1 (2,2,12,14,15,4,15,16,15,2,10,2,18,10,14), (7,14,10)
    t2 (4,5,5,10,11,10,11,14,11,6,0,6,17,2,9), (16,9,2)
    t3 (8,10,11,1,4,2,4,10,3,13,0,13,14,6,9), (12,9,5)
    t4 P2, R.
Check these short lists against the specified cut ports, left boundary 00, even terminal l=h, and original normalization. Concatenation of any sequence of the three full-port loops then gives the unique physical carries for the entire actual finite word. At every initial/intermediate row the displayed prefix includes an odd coefficient, hence unequal mirrored digits somewhere. No free calendar or virtual center occurs.

For k>=3, apply the parent 19-clock theorem with M=4k. At total clock23 the whole actual folded row is L0 ++ 18^(4k) ++ R0, odd with raw center4; L0,R0 are precisely the parent constants. Thus every source is safe through this birth, and the parent's separated-contact induction applies afterwards. This is a genuine arbitrary-width nonlinear high-stock birth from a non-nine stock, but not a return from the same contact orbit.

## 2. Complete bounded ancestry obstruction for this particular family

The preceding source is not merely a convenient ancestor: every actual finite trajectory reaching a row with this fixed first 15 coefficients P2 and at least 16 ordinary pairs has at most four predecessors, all F. More precisely require at least 16 pairs so that a possible growth predecessor still has the 15 ordinary pairs used below. This excludes a uniformly bounded-width root via any arbitrary-depth inverse ancestry into the P2 stock family, regardless of which stock/tail is used.

Proof by exact finite prefix arithmetic, independent of suffix width. At an F inverse scan, start at (l,h)=(0,0), choose q in 0..18 and H in {0,1}, compute (L,a)=divmod(q+l,10), (h',b)=divmod(q+H,10), and require h'=h and a+b equal the specified output coefficient. Pass (L,H). At a G inverse scan start (0,1,1) with the third component d the pending high digit, require a+d equal specified output, and pass (L,H,b). Exclude q=0 at the leading pair only. These are all possible true prefix paths, allowing arbitrary right ports, so an empty relaxed predecessor set excludes all actual predecessors. No terminal hypothesis can add paths.

Executed exact recursion gives distinct predecessor-prefix counts by depth (F,G):
    1 (2,0)
    2 (3,0)
    3 (3,0)
    4 (3,0)
    5 (0,0).
The shared first fourteen coefficients at each depth are, respectively:
    (8,10,11,1,4,2,4,10,3,13,0,13,14,6), final {9,14}
    (4,5,5,10,11,10,11,14,11,6,0,6,17,2), final {9,14,17}
    (2,2,12,14,15,4,15,16,15,2,10,2,18,10), final {14,16,18}
    (1,1,6,7,7,12,7,8,7,11,4,11,8,15), final {6,7,8}.
All earlier transitions have to be F, preserving total actual digit width. At depth4 no more antecedent exists, since any such step would give one of the missing depth5 prefixes. The explicit mixed-tile roots in section1 attain this bound. This is a small complete arithmetic certificate, not a finite forward lifetime probe or a generic cap enumeration.

In particular increasing k and changing the independent tiles cannot produce a bounded-root pigeonhole proof using the fixed P2 target. All ancestral numbers still have digit width 36+8k. The nonlinear forward contact must return to another safe family or regenerate a new reserve while keeping at least one safe witness. A literal return to P2 after more than four earlier clocks is impossible, even with a different stock length; use a different head phase for any new target.

## 3. Exact growth-nine shell dichotomy and contact gate

At an ordinary source column with G output9, let (l,h,d) and (L,H,b) denote its input and output spatial cut ports. Equations:
    q+l=10L+a, q+H=10h+b, a+d=9.
If q!=9 then L=h because both quotient bits are determined by q's category. If q=9, then L=l and h=H. The only cases L!=h are the isolated loops (0,1,0) -> itself and (1,0,9) -> itself, both labeled q=9. Each is also the sole incoming/outgoing edge at its state under output9: the incoming equation b=q+H-10h and outgoing a+d=9 force the displayed q and bits.

For every other edge L=h. Define e=d+l-h modulo9 and e'=b+L-H modulo9. Direct substitution gives
    q = -e modulo9,
    e' = q modulo9 = -e modulo9.
Thus in ANY contiguous G-produced ordinary nine interval, either:
* it is inherited entirely from one isolated opposite-port nine loop; or
* all source coefficients have residues alternating -e,e,-e,e,... for one fixed initial e.
In the latter case the shell is neutral {0,9,18} when e=0; otherwise it is the fixed nonneutral pair of residue classes +/-e, with no source coefficient divisible by9. In particular a contiguous nine interval containing the image of an ordinary18 cannot simultaneously contain the image of any source coefficient not divisible by9. This follows for arbitrary spatial width without searching temporal caps. The audit exhausts the 76 legal G-to-9 local edges, of which precisely two are exceptional isolated loops.

At one-cell contact of the high18 stock, a direct F cannot turn the old18 into9 (its F output is 16,17 or18). For direct G to turn it into9, its immediately preceding ordinary coefficient must be either 0 or9: because high carry coming back from18 is1, if the preceding coefficient is low (<9), d=q_prev+1, l=0 and A=8, so d=1 requires q_prev=0; if high (>9), d=q_prev-9>=1 and l=1, A=9 requires d=0, impossible; if q_prev=9, d=0 and l must be1. Hence immediate contact-spanning recharge cannot absorb an adjacent nonneutral left coefficient, and any G-produced nine block covering the contact is bounded by its contiguous neutral source block. An eroded F-edge leaves17, so a following G cannot form a nine interval covering both that edge and the remaining18 contact. This is a necessary local contact-to-birth restriction, not an impossibility theorem for multiple clocks or all contact families.

## 4. Execution and status

Executed python3 audit.py:
    PREFIX ANCESTRY [(2, 0), (3, 0), (3, 0), (3, 0), (0, 0)]
    G9 ARITHMETIC 76 exceptional Opp9 loops 2
    TILE_BIRTH_PASS 1080 24840 25920
1080 distinct finite roots (all 3^k combinations for k=3..6), 24840 original integer transitions, 25920 nonpalindromic rows. Full-port induction above proves the arbitrary-length result; the audit verifies the full actual folded rows and true center. No formal Lean claim (Lean executable unavailable), no altered operation or axioms, no Work/Codex. Next constructive direction: generate a neutral shell crossing the high contact under a phase-changing head, or use the new mixed nonneutral tile birth as a genuine forward recharging component at a DIFFERENT returning head. The P2 family itself is root-bounded in time, not width. Decimal Lychrel existence remains unproved.
