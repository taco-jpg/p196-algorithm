# Asymmetric Opp9 CBB macro: exact finite-stock translation and returning-head obstruction

2026-12-31 Pacific / 2027-01-01 UTC. **Paper argument and executed exact arithmetic certificates; not Lean kernel checked, no all-time decimal Lychrel seed.** This follows the analytic A/B obstruction in ../opp9-ab-head2-obstruction-20270101/README.md, which precludes recurrent GFFFF interspersed solely with GF. We pivot to C=GFFF, B=GF, allowing the normalized tip to change during C. The native local stack-learning lane is not duplicated.

## 1. Arithmetic creation of an asymmetric push/pop block

On the normalized left flank, let the tip be4. G pushes it by one and leaves normalized tip4. If p is its old predecessor, the normalized new predecessor w is 14-p for p<=8, 23-p for p>=10, and 5-l for p=9. A single F pop exposing normalized tip8 with opposite orientation requires w=5, low-in0 at w, and therefore p=18 or p=9 with incoming0. Use the latter. The actual ordered stack [1,6,9,4] behind a zero stock realizes the pop. Following flats carry the new tip through8,0,2. A G from2 creates normalized6, and its next nonretreat F with low-in1 returns normalized4; no pop can occur at tip6. A final GF single-pop reset restores4. Left pop count: two, one at the opening F of C and one at the last F of CBB.

Independently, reflecting spatial coordinates (with G shifting the reflection axis by one) and complementing to normalize the right flank gives the same local tip equations. Choose [7,1,4] behind its own zero stock. It realizes the missed-pop route 4->8->0->2 during C, then the same nonretreat GF recovery, then a single-pop GF reset. Right reflected pop count: one. In physical exterior-to-center coordinates its right-front advance is exactly that pop count: G does not move the first off-nine right tip. The two flanks are intentionally not complementary reflections of each other.

This creates a net left-front advance of 3 G - 2 pops = 1 and right-front advance of 1, with opposite port categories at each clock. Unlike the old symmetric motif, the C block uses a changed tip, not a false three-flat direct reset to4.

## 2. Genuine finite decimal family, autonomous head and true center

For independent L,M,N>=24 define the ordinary folded even word
    P=[11] ++ 0^L ++ [1,6,9,4]
    R=0^N ++ [7,1,4]
    q=P ++ 9^M ++ complement(reverse(R)).
Split each paired coefficient z into high digit min(9,z), low digit max(0,z-9), and take the high digit list followed by the reversed low list. This produces a concrete positive finite integer with no leading zeros. Its initial leading/trailing digits9 and2 differ.

The exact calendar comes from the true leading carry, not an imposed local mask. It is GFFF GF GF. The following trace is independent of the three stock lengths; x0=L+4, y0=x0+M+1. The last column is the raw center coefficient, twice the actual middle digit, or '-' for even.

    t  head pair0,1  x-x0 y-y0  left right  center
    0  (11,0)         0    0       4    14     -
    1  (2,2)          1    0      14     4    18
    2  (4,4)          0    0       8    10    18
    3  (8,8)          0    0      18     0    18
    4  (16,16)        0    0      16     2    18
    5  (7,14)         1    0       6    12     -
    6  (15,8)         1    0      14     4     -
    7  (6,14)         2    0       4    14    18
    8  (13,9)         1    1      14     4    18

Thus both tips return to normalized4, both physical fronts advance one, and the gap exactly returns to length M. Actual folded pair count grows by one, with an odd center9. Both front translations fit the genuine width, not an artificial terminal. The initial-to-final gap depletion is zero, and maximum temporary depletion is two.

For a width-uniform proof, use the reference L=M=N=24 and cuts 13, x0+1+12, y0+3+12 in the zero, nine and eighteen stocks respectively. At every source clock the two consecutive symbols at the cut are the stated stock coefficient and the original low/high carry bits are unchanged by reading it. On G, the delayed high digit is also unchanged. The emitted ordinary coefficient equals the source stock coefficient. These are 24 exact full-port self-loops, with the physical head, started state and true terminal unchanged when inserting any number of them. The final row still contains the corresponding stock at each cut. Induction over insertions then over the eight clocks proves the displayed trace for all independent L,M,N>=24, not just the sampled integers. At the middle cut, the actual emitted digits differ (0 and9), including the delayed digit on G; hence every output row is nonpalindromic. The source row is nonpalindromic by its outer digits. The executed audit separately compared the folded map with whole-integer n+reverse10(n) on 343 concrete seeds, 2744 transitions, 3087 safe rows. It is not an extrapolation of the finite tests.

## 3. Why repeating CBB by fiat cannot work

A C source has p=10 or11 because after G three flats are required. For p10, C ends at p<=15, so two consecutive B blocks cannot return to10 or11 (the first gives at most13, the second at most9). For p11, C ends at16..18. Two B blocks can return to10 or11 only by 16->14->10/11. This requires the three flats in C to have incoming head bit0, so head sequence2,4,8,16. Let r be the second folded coefficient immediately after the first G. It is at least1, and during the three flats the second coefficient evolves r'=2r+b without wrap (incoming head bit0). Therefore after C the second coefficient is >=8.

For the first B after C to take16->14, its intermediate G output second coefficient (s+1) mod10+6+c must be <=9, where s is the second coefficient at the C endpoint and c the actual carry from it into the head. The allowable s are exactly 0,1,2,9,10,11 (necessary for some c consistent with s). With s>=8 this reduces to9,10,11. The three doublings imply r=1. The opening G from p11 produces r=(q1+1) mod10+1+c, so r=1 requires q1=9 and c=0. Consequently every CBB segment followed by another C starts (11,9). In an infinite literal repetition CBB CBB ..., every macro therefore both starts and ends (11,9).

Now derive the exact spatial product of the eight original clock carry equations. At a spatial cut let the eight temporal ports be (l_t,h_t,d_t), where l is ascending incoming low, h descending outgoing high, and d the pending high digit for G (zero on F). Initial head ports are (0,g_t,g_t). For a candidate initial coefficient a_0 in0..18, choose b_t in{0,1} with floor((a_t+b_t)/10)=h_t; put

    l'_t=floor((a_t+l_t)/10)
    u_t=(a_t+l_t) mod10
    v_t=(a_t+b_t) mod10
    a_(t+1)=u_t+(d_t on G, v_t on F)
    h'_t=b_t; d'_t=v_t on G, 0 on F.

This is a complete ordinary-column transition for every actual finite row, independent of the later true center. At the first two columns impose initial and final coefficients11 and9 respectively. The resulting six temporal port states start the reachable set. Compute its closure under every unrestricted ordinary column. The exact arithmetic checker finds 238 states and 256 edges and rechecks closure. Each state has at least one temporal layer with equal low/high bits. Histogram by number of diagonal layers 1..7:
    4,25,60,75,52,19,3.
No reachable cut has opposite carry bits on all eight clocks. This is an induction over arbitrary spatial width, not an enumerated bound on cap lengths. It rules out the recurrent CBB head with any persistent Opp9 gap that has a shared ordinary cut throughout the macro. In particular the exact asymmetric trace in section2, with gap length M>=24, cannot be glued to a returning (11,9) head on both ends. More generally a persistent gap initially wide enough that its left advance (at most three) never reaches a shared interior cut has the same obstruction. It does not exclude moving contacts or variable blocks without a returning (11,9) head.

## 4. Remaining constructive gate

The exact finite macro is nondepleting and correctly asymmetric, but head (11,0)->(13,9) is not recurrent. Its final normalized left penultimate coefficient11 is not the initial9 and its right penultimate3 is not the initial1. The strict CBB calendar cannot host the required persistent gap with recurrent head. The next target is a genuinely variable concatenation using C alone, CB, CBB and additional clocks, with a new shared-gap orientation law and complete stack replenishment. In particular do not search larger fixed CBB caps; the all-width port closure already excludes the relevant returning-head configuration. Contact-based nonlinear renewal remains possible and is not excluded by either head obstruction.

Original reverse-and-add and definitions unchanged. No Lean 4.19 or lean4checker executable in this runtime; the source and checker are paper/computational research, not a verified Lean theorem. No Work or Codex.
