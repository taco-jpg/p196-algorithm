# Opp9 migrating anti-complement packet train

2027-01-01 Pacific. Paper composition argument and executed exact integer arithmetic. No Lean kernel proof and no Lychrel existence claim. Distinct from fixed-front local stack learning: the packet is an interior two-front regenerative object; it migrates at precisely the true folded width growth rate.

## Exact local substitution

Let q be an ordinary folded packet between two separated 9 gaps with identical opposite carry ports (a,1-a). The packet has first and last nonnine coefficients of opposite categories, with the last category a. If A_i and B_i are its exact ascending and descending normalized digits, the flat output on the packet is A_i+B_i. The growth output on its L+1 cells is A_i+B_(i-1), extending A_L=9-9a, B_(-1)=9a. This includes both boundary columns. A flat can trim leading/trailing 9s; growth adds one column. If q_i+q_(L-1-i)=18, uniqueness of carry propagation with the opposite incoming bits gives A_i+B_(L-1-i)=9. Consequently both F and G preserve this anti-complement relation, with the reflection axis shifted by half a column under G. Trimming paired 9s also preserves it. Complementing q and both port bits commutes with these two local operations, since 18-q+1-e=19-(q+e).

The following exact cycle is found by reachability from two-cell anti-complement packets in the product with the necessary genuine head recurrence, not by generic cap enumeration. Here a is the ascending gap carry at both boundaries. All entries are actual coefficients, not normalized orientations.

t | q | a | clock
---|---|---|---
0 | 15,10,9,8,3 | 0 | F
1 | 11,1,9,17,7 | 0 | G
2 | 1,3,11,7,15,17 | 1 | F
3 | 3,7,2,16,11,15 | 1 | F
4 | 7,14,5,13,4,11 | 1 | F
5 | 16,8,12,6,10,2 | 0 | G
6 | 6,15,11,9,7,3,12 | 1 | F
7 | 14,11,3,9,15,7,4 | 0 | F
8 | 3,8,9,10,15 | 1 | -

At the last flat the untrimmed result is 9,3,8,9,10,15,9. Thus the packet is complemented and moves one ordinary column inward; it has its original length. The next eight clocks repeat the calculation with complements, giving the original packet at displacement +2. This is a genuine nondepleting local 16-clock substitution, conditional on the matching external clocks and ports. Each copy behaves identically, so any number of identical copies separated by 9 gaps of length >=4 preserve every interpacket gap length at macro boundaries. During the macro the length increases by at most two, so each gap retains at least two cells. This avoids the previous fixed-front period restriction: the tracked fronts move inward by one per eight clocks, with nonretreat flats, and the actual physical pair count also grows by one per eight clocks.

## Concrete physical double return

Use P=(5,2,4,18,13,4,4,9), U=(15,10,9,8,3), S=(9,15,14,0,5,0,6,9). Start even, with q=P 9^g0 U 9^g1 U ... U 9^gr S for any r>=1, all gaps >=4. Realize this as a decimal integer by splitting each pair q into high max(0,q-9) and low q-high, except outer 5 split into 1 and 4.

The full physical calendar for the first 16 clocks is (FGFF)^4, with genuine head (5,10,1,2) repeated four times and terminal head 4. The true center raw values for clocks 0..16 are
None,None,18,18,16,14,None,None,None,None,2,4,10,2,None,None,None.
At clock 8 every packet is complemented and shifted +1. At clock 16 all original packets are restored shifted +2, with precisely original interpacket stock lengths. Physical width has increased four digits. Every clock through 16 is nonpalindromic: the initial outer pair has odd sum; subsequent rows contain the 0 and 9 digits emitted on an interior opposite-port pair (choose a pair of adjacent 9 cells for G).

The finite local identity for P and S, including the genuine center and matching carry ports at both packet cuts, is reproduced by audit.py on the minimal two-packet word. At every phase the two immediate gap cells on both sides of each packet are 9. The arbitrary-gap extension follows from inserting a 9 within a gap: its ascending and descending digits are 9-9a and 9a, and the predecessor high digit in a G is also 9a; therefore its new folded coefficient is 9 and the same two ports are transmitted. The rest of the word is merely translated by one pair on the inward side, including the true center (physical width +2). This is an induction on inserted cells simultaneously through the displayed 16-clock trace. Repeating a packet with its adjacent gap at any compatible cut works by the same two-port composition, since both boundary ports match at every phase and the local output length/shift is the same. Thus the identity is all spatial widths and all positive packet counts, not a finite-only extrapolation in time.

Concrete seed for r=2 and all g=4:
1009400000006100000006100000000650000096050999999938999999938999999994499424

Executed independent direct decimal replay: 360 words (r=1..4, each gap independently 4..6), 5760 original steps, 6120 nonpalindromic rows. Targeted 16-clock terminal carry constraints give the displayed S with the required orientation schedule. A targeted 12-clock head constraint gives P; full direct audit unexpectedly verifies both physical packet returns. The final head is 4, not 5, so repeating this calendar by fiat is invalid. A 16-clock head constraint including terminal 5 timed out at widths 9 and 12; width 7 was reported infeasible by the MILP solver, not a certified exclusion. No broad cap enumeration and no claimed infinite realization. Need nonlinear replenishing outer prefix and genuine center ports for all time; the interior train itself has zero net interpacket depletion and exact center-speed migration. Lean/lake unavailable. No Work or Codex.
