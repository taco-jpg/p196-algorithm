# Seventh-clock reflected carry charge and paired-compensation obstruction (2027-01-02)

Status: universal paper proof, executed exact integer diagnostics, source-only Lean arithmetic lemma. Not an all-time renewal. Continues compensation_stock_cost.md and compensated_rank.md rather than expanding the finite rank construction. In the five-tile alphabet C/A/B/D/H, the existing paired D-versus-AA / BB-versus-H compensation loses every retained rank m>=3 except m=4 at the very next actual transition.

## Exact additional carry coordinate, including the true center

Let the half-word P begin with C; all subsequent tiles are arbitrary, including a final C. Use the actual M0,...,M6 and palindromic X of compensated_rank.md, W=width(M0), so M5=11X has width W+1 and M6 has width W+2. Write x_i for the W digits of X, units first, with x_-1=x_W=0. The physical multiplication by 11 has raw columns x_i+x_(i-1), and binary outgoing carries f_i, with f_-1=f_W=0. Denote its digits by y_i, i=0..W. For the next ordinary reverse-and-add the raw columns are q_i=y_i+y_(W-i). Since X is a true palindrome, these are exactly
    q_i=2*(x_i+x_(i-1))+f_(i-1)+f_(W-i-1)-10*(f_i+f_(W-i)).
The reflected coordinate W-i, not W-1-i, is essential. Let b_i be the carry OUT of raw column i in this addition. At every internal tile boundary i the two multiplication carries entering the adjacent-sum column are both one, as are the two outgoing carries (all tile endpoints >=5; the last forced carry of each oriented tile is one). Hence q_i=2*(x_(i-1)+x_i)-18, an even number. Its outgoing carry is independent of its own incoming carry, and equals [x_(i-1)+x_i>=14].

The following table supplies each entire interior raw q word (omitting its first boundary column) and the interior outgoing b tape. Strings of X and b are units-first. c means the high, reversed orientation of C; the other tiles are symmetric.
    tile    X       interior q          interior b
    C       8420095 5,13,4,1,9,9       010000
    c       5900248 9,9,1,4,13,5       000010
    A       77      10                 1
    B       838     4,4                00
    D       8448    5,18,5             010
    H       845548  6,0,2,0,6          00000

These columns follow by substituting the local multiplication carry strings (C:1100001, c:1110001, A:11, B:111, D:1101, H:111111) into the displayed q equation. The c initial boundary always has q<=8 (its first x=5 and the previous endpoint <=8), so b=0 before both interior 9 columns. This justifies its interior b word even at the true center. The first C interior q starts at 5 or 4, then 13,4,1,9,9, so no incoming carry ambiguity occurs. All other table entries are forced independently of the incoming boundary carry.

At the physical units q_0=17, q_1=4 rather than the interior-table 5; by q symmetry q_(W-1)=4 and q_W=17. The altered 4 has the same outgoing carry as 5. The cyclic tile boundary convention for column 0 also yields b_0=1 because X starts and ends in 8. The real extra column W has b_W=1. Thus the complete b tape for i=0..W-1 is exactly the concatenation of the displayed interior words preceded by each boundary bit [previous endpoint + current first >=14], using the cyclic convention at units. The true center is simply one more such boundary, including C followed by c when the last low tile is C; no doubled seam correction is permitted.

Define B as the integer whose ordinary most-significant-first digit string is b_0...b_(W-1), retaining any zeros. The complete reflected carry tape is 10B+1, not B. To see the next physical reversal, write M6 digits z_i=q_i+b_(i-1)-10b_i for i=0..W, with z_(W+1)=1, b_-1=0, and take q_(W+1)=0,b_(W+1)=0. Reversing this exact positional equation at width W+2, the symmetric raw word contributes 10M6; the carry terms contribute -99(10B+1). Therefore
    M7 = 11 M6 - 99(10 B+1).
This is a universal exact seventh-clock signed charge, with no period or rank assumption on P. The physical C exterior gives M6 low digits 7,5,3 and high digits 1,7,5, so the next outer sum is 8 and there is no overflow. At index 1 the raw sum is 12, forcing a carry. Equivalently direct normalization gives outer digits M7=9...8 (high/low); its width is W+2 and it is nonpalindromic. All M0..M6 are safe by the prior physical proof. Actual calendar FFFGFGF, 2G-T=-3, and both original unequal-width predecessor paths satisfy the stated bound at every prefix. No claim about clocks after M7.

## Obstruction for arbitrary paired replacement placements

Take a rank m>=3, Q=10^m-1, W divisible by m. Start with a baseline P0 of the same physical width, beginning in C, whose B charge B0 is zero mod Q. Make nonoverlapping AA->D replacements at low starts p and H->BB replacements at low starts s. Assume replacements have non-C neighbors on both sides, and match them bijectively so p=s+1 mod m. Their reflected copies are mandatory, not independently inserted. These conditions are met by the polynomial-stock construction; the original exponentially enlarged three-superblock construction has the same local conditions. The endpoints before and after replacements are 7 or 8, so all surrounding boundary bits remain exactly one. The b words in these two slots are
    AA:1111 -> D:1010; H:100000 -> BB:100100.
The reflected local integer changes are -101 and +100, respectively. In B the two orientations of a D change therefore contribute -101*(10^p+10^(W-p-4)); the H replacement contributes +100*(10^s+10^(W-s-6)). Modulo Q their combined change is -91*(10^p+10^(W-p-4)). Put Z=sum of 10^p+10^(W-p-4) over the actual D replacements. Hence B=B0-91Z mod Q. This is a statement for arbitrary matched placements, not a coefficient-grid search.

The compensated six-clock charge identity gives 99*(1+100Z)=0 mod Q whenever M0,M1,M4,M5,M6 retain Q and there are no other D tiles. In particular Q divides M6. From the new exact M7 identity,
    10*M7+9999 = 110*M6-9900*B0+91*99*(1+100Z) mod Q = 0 mod Q.
Since 10 is invertible modulo Q, this implies
    gcd(M7,Q)=gcd(9999,Q)=10^gcd(m,4)-1.
Every inherited rank m>=3 other than m=4 is lost at the seventh transition. Increasing the baseline stock or altering matched slot locations cannot repair it. Rank 4 is not excluded at this clock. Later loss/regain or a different seventh-clock charge remains possible.

For the polynomial-stock baseline in compensation_stock_cost.py the low half is repetitions of the single block C B AA B H pad(L-23), with pad ending in A or B, and the high half is repetitions of its reflected orientation. The b tape is likewise periodic separately on each half: all block/seam boundary bits agree with the internal-period values (C starts in 8, low blocks end in 7/8, reflected blocks begin in 7/8 and end in 8). If g=gcd(L,m), the number of copies is a multiple of (10^g-1)*(m/g). The sum of positional weights over these copies is zero modulo Q by the geometric sum over all m/g distinct shifts by L. This applies to the reversed b tape too. Thus B0=0 mod Q. The slot matching in the polynomial plan is p+2=s+3 mod m, exactly the required condition. The three-superblock baseline in compensated_rank.md similarly has each type occur Q times at block length 6m, with identical boundary bits across blocks; its B0 also vanishes. The argument is unchanged under phase-balanced reordering satisfying these hypotheses.

## Verification and consequence

Independent exact Python implementation executed 981 arbitrary first-C words (including all 781 with up to four trailing tiles and 200 randomized longer words). It checked the complete actual b tape, M5=11X, literal M7 arithmetic, width and safety at all eight clocks. The existing polynomial-stock plan was replayed for all m=3..32 (30 cases), verifying original rank retention through M6 and the predicted seventh-clock gcd. For example m=3 gives residue 99 modulo 999, m=4 gives zero, m=5 gives 9000 modulo 99999. These are diagnostics; the universal result follows from the carry derivation.

The sixth-clock compensation is not an autonomous renewal. A viable mechanism must additionally control this independent reflected carry tape at the seventh clock (or allow true loss and subsequent recovery). Repeatedly enlarging the same paired stock cannot sustain unbounded rank. This does not exclude arbitrary five-tile words lacking the pairing or zero-baseline hypotheses, nor strict-GF continuation or any other orbit. No finite positive Lychrel witness established. Local Lean 4.19 runtime unavailable; SeventhClock.lean.txt proves only a conditional arithmetic lemma if compiled. Serotine registration still returned AGENT_LIMIT. Current root README and current public references still report the problem open.
