# CRT complementary-packet rank relay through three true growth clocks

Status: exact paper construction, independent executable controls; NOT a closed infinite invariant, NOT a decimal Lychrel existence proof. No modification to the original reversal/step definitions. Distinct from factor-modulus-skip/literal-rank-increment-and-gauge.js (99ed99beb4ca177a6300e73da5b877dc1b025467). Reviewed cyclic-residue-mass-renewal, repunit-reembedding-cyclic-debt, multistock-coalescent-rank-transfer and sparse-contact-latent-stock-birth. This construction uses independent CRT alignment of complementary physically separated packets at several actual clocks, rather than the two fixed caps of #966.

## 1. Arbitrary parameter family

Let m>=3 be odd, b>=2 even, and put
    r=2(m+b), s=2(m+2b), t=s+5, u=s+10.
Require pairwise gcd(r,s)=gcd(r,u)=gcd(s,u)=2 and gcd(r,t)=gcd(s,t)=gcd(t,u)=1. These have infinitely many solutions, e.g. b=2+30k, m=b+1 for every k>=0: gcd(m,b)=1, gcd(m+b,2b+5)=gcd(2b+1,4)=1, gcd(m+b,b+5)=gcd(2b+1,9)=1, gcd(m+2b,5)=1.

Use full raw decimal pair sums q_i=d_i+d_(L-1-i), units first. On the left half put six separated packets, grouped in three complementary pairs:
* A length m, species (18,13^(m-1)) and (0,5^(m-1)).
* B and C each length b, species 4^b and 5^b.

The two species of each group have independently chosen physical positions, but their starting exponents must agree modulo each indicated rank, with the following residue table:
                  r       s       t        u
 A                0       0       0        0
 B                m       m       m+1      m+2
 C                m       m+b     m+b+2    m+b+4
The first three even moduli are pairwise gcd 2, and their prescribed residues agree modulo 2; t is coprime to all three. General CRT therefore supplies each group with an arithmetic progression of admissible positions modulo M=lcm(r,s,t,u). Choose A's first species at position 0; all other species can be placed in order at independently chosen sufficiently large positions in their progressions, separated by at least 12 zeros. Choose an even L divisible by M large enough to leave at least 12 zero columns between the last left packet and its exact reflected partner. Insert the exact mirror of every packet, starting at L-a-length. The full word is symmetric, in [0,18], with q_0=18 and a genuine zero center. No infinite tape or padded physical numeral is used.

## 2. Exact physical packet operators and seam profiles

For a finite local word w (including its virtual leading/trailing zeros), let D(w) be its low-to-high normalized decimal digits starting with carry 0, including the final carry as one extra digit even when zero. Then the isolated-packet update at a genuine growth (G) is
    G(w)=D(w)+reverse(D(reverse(w))).
Both summands have length |w|+1. At an actual flat (F) the update is
    F(w)=(0:D(w))+(reverse(D(reverse(w))):0),
starting at the old position minus one. All sums are componentwise. This follows by normalizing every physical packet separately: zero gaps absorb the possible outgoing carry, and reflection in the new true width L+1 or L pairs precisely the indicated normalized words. The mirrored packet starts stay fixed under G; both ends of a packet may extend by one under F. The stated separation prevents contact throughout the displayed macro. At the true ends the extra columns beyond the physical width on F vanish, and the leading extra digit on G is the actual final carry. The true center remains zero.

Write O for the sum of the two ordinary species when aligned in residue space, and A for the sum of the two special species. These are virtual sums, NOT physical superposed digit words. Exponents denote repetitions. Applying the two local operators gives:
 clock       O (length parameter b)                    A (length parameter m)
 0           9^b                                       18^m
 1 G         9,18^(b-1),9                              9,18^(m-1),9
 2 G         9,18^b,9                                  10,8,18^(m-1),9
 3 G         9,18^(b+1),9                              1,9,17,18^(m-1),9
 4 F         19,17,18^(b-1),17,19                      2,19,15,18^(m-2),17,19
 5 F         1,19,16,18^(b-1),16,19,1                  5,19,12,18^(m-2),16,19,1

All profiles start at the original position except ordinary profile 5, which starts one earlier; zero padding is omitted. Reflected groups use reflected profiles in the true width. For example the two ordinary species at clock 1 are (4,8^(b-1),4) and (5,10^(b-1),5); at clock 2 they are (4,12,16^(b-2),12,4) and (5,6,2^(b-2),6,5). For b>=3 at clock 3 they are (4,7,10,14^(b-3),10,7,4) and (5,11,8,4^(b-3),8,11,5); b=2 instead gives (4,7,6,7,4) and (5,11,12,11,5). For the special species at clock 2 the words are (10,3,12,16^(m-3),12,4) and (0,5,6,2^(m-3),6,5); clock 3 for m>=4 is (1,4,6,10,14^(m-4),10,7,4) and (0,5,11,8,4^(m-4),8,11,5); m=3 gives (1,4,6,6,7,4) and (0,5,11,12,11,5). The remaining two F rows follow by normalization of these explicit runs: for a constant x, the update c->floor((x+c)/10) is idempotent on {0,1}, so only the first column of a run may differ from its stabilized emitted digit. This is an arbitrary-length column computation, not interpolation from a finite parameter scan.

Physical outer raw heads at times 0..5 are 18,9,10,1,2,4. At time 0 high outer column forces G; at time 1 the second column of the first species is 13 and propagates carry through the outer 9, so G; at time 2 outer 10 forces G. At times 3,4,5 head<=4 forces F. Each G output has leading 1 and units 8,9,0 respectively, hence is nonpalindromic. Each F at times 3,4,5 has an interior high column (ordinary species have respectively 11,11,17); a flat addition with any carry cannot be palindromic: comparing reflected digits forces matching incoming and outgoing carries, then two-periodic carries with both boundary carries zero force all carries zero. Source is nonpalindromic since it has odd raw pair sums. All actual widths at times 0..6 are L,L+1,L+2,L+3,L+3,L+3,L+3. This argument covers all centers and every intervening physical clock in the macro.

## 3. Three strict migrations

For a true raw word define Q_j=sum of q_i over i congruent j modulo the rank. At clock 0 the A group covers m residues with coefficient 18; B,C coincide in residue space, jointly covering b further residues with coefficient 18. Their reflected copies cover the other half, so Q=18 at rank r.

At clock 1 use rank s. All group profiles have 9 at both ends and 18 between. Consecutive groups start at the previous effective length (their original length), so neighboring seam 9+9=18; the reflected groups tile the other half and close the outer seam. Thus Q=18 at rank s.

At clock 2 use rank t. The ordinary effective length is b+1. Special A has start 10,8, interior 18, final 9; all regular seams overlap one column (9+9=18). At the outer seam the reflected special profile ends 8,10, overlapping the start 10,8 in two columns, also 18 in both. In the residue table this is exactly t=2m+4b+5, not a rounded physical width. Consequently Q=18 at rank t.

At clock 3 use rank u. The ordinary effective length is b+2. A starts 1,9,17 and ends 9; the mirror ends 17,9,1, and the three-column overlap gives 18,18,18. All regular seams overlap one 9 column. This is exactly u=2m+4b+10. Thus Q=18 at rank u.

A canonical same-width alias with digit aggregates V_j=9 exists whenever Q_j=18: reflection pairs residues j and phi(j)=L_current-1-j modulo rank. For distinct residue pairs, orient each physical mirror pair toward j. Its digit can range over the integer interval [max(0,q-9),min(9,q)]. The sum interval is centered at 9, contains 9, and every intervening integer is realizable. For self-reflected residues the aggregate is already 9, including any true even raw center. Leading positivity can be imposed: split the positive outer pair as evenly as possible, assigning the ceiling to the leading digit, and select the corresponding floor/ceiling midpoint in the remaining interval. Thus digit aggregates are 9 exactly, and summing modulo 10^rank-1 proves divisibility. Equal raw words at equal true widths give equal exact numerical next values. In particular a source alias at rank r is an actual finite positive seed, and subsequent aliases at s,t,u share the same actual next integers; no clock is skipped. The three strict increases are 2b,5,5. Literal divisibility of the actual physical intermediate integers by the NEW rank is not asserted.

## 4. Two subsequent F clocks: positive-debt carry balancing

At clocks 4 and 5 retain rank u. Define the seam centers
    E={1,m+2,m+b+4,m+2b+6,m+3b+8,m+4b+10} modulo u
and e_j=1 on E, else 0. These are separated by >=4 and invariant under phi(j)=2-j modulo u (true width L+3).
At clock 4 each ordinary seam overlays 19+19=38, with the neighboring 17 coefficients. At the special seam (15,19,2)+(2,19,15)=(17,38,17). Clock 5 extends the seam overlap by two: ordinary (16,19,1)+(1,19,16)=(17,38,17), and special (12,19,5)+(5,19,12)=(17,38,17). All other residue columns are 18. Therefore exactly
    Q_j=18+20 e_j-e_(j-1)-e_(j+1).
The target digit aggregate is V_j=9+10 e_j-e_(j-1), so V_j+V_phi(j)=Q_j. Moreover sum V_j 10^j=0 mod (10^u-1) by cyclic telescoping. At ordinary seam centers Q=38; clock 4 the raw individual contributions are 8,11,8,11 (split interval [4,34]), clock 5 they are 17,2,17,2 (interval [16,22]); hence V=19 is realizable. The outer special seam and central seam are fixed residue classes, automatically splitting Q into 19+19. Other columns Q=17 or18 need only midpoint 8/9 or 9, always realizable; the positive outer raw pair of value 2 or4 can be split equally. This gives true same-next aliases divisible by 10^u-1 at both F rows. Debt d=sum e=6, independent of all lengths and independent physical gap choices. This explicitly extends the multiple-rank construction beyond the third G without assuming debt-zero persistence.

## 5. Actual global barrier and remaining open step

The preceding macro is not a recurrence returning to its source. Keeping all the packets physically isolated forever is impossible: let B be the rightmost nonzero position of an interior packet in the lower half, away from the true center. At any F its right edge cannot retreat (if its last raw column is >=10, forward carry reaches B+1; otherwise backward normalization supplies a nonzero digit at B). At any G its edge advances exactly one: at B+1 either the forward carry is 1 or the backward-normalized last digit is nonzero; for last raw value 10 the former is forced. The true half-width increases by at most one per two G events. Every positive actual orbit has infinitely many G events since each step increases the positive integer and widths are unbounded. Hence a finite initial center clearance must eventually be exhausted. This rules out an all-time argument that merely keeps CRT-aligned separated packets independent; actual contacts must be resolved, and changing residue labels cannot change the deterministic physical orbit. The adjacent F stock now has a signed seam debt, not the initial 4/5 and 13/5 packet source. No return regenerating the three-group grammar through contact has been proved. No finite-horizon survival assertion is offered as evidence of all-time existence.

## 6. Executed controls

packet_rank_migration.py: 369 admissible parameter pairs (m odd 3..75, b even 2..44) tested with exact sparse packet normalization, CRT placement, all six alias aggregate/split checks and true center. One independent ordinary Python integer replay for m=3,b=2, ranks 10,14,19,24, initial true width 175560, all seven physical states nonpalindromic, literal same-next equality and rank divisibility at times 0..5. Observed heads [18,9,10,1,2,4,9]. The arbitrary-parameter argument above is independent of these checks. A standalone Lean draft of the local arithmetic and seam equations is supplied separately; no Lean/lake executable is available here, so no kernel acceptance or full formalization is claimed.
