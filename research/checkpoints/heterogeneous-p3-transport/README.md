# Heterogeneous p3 orientation-to-amplitude transport

**Scope:** Exact actual finite GGF relay for three independently variable orientation stocks, opposite nonzero wall charges that cancel in total, and a scoped shortest-body-return obstruction. No actual reciprocal whole-row return or Lychrel existence, no Lean claim.

## Asymmetric switch geometry

For arbitrary orientation bits s_i consider local p3 blocks (s_(i-1),s_i):

    00: [2,16,9]
    11: [14,4,9]
    01: [2,4,9]
    10: [14,16,9].

Every end9 is genuinely Opp, with strict category of second cell 1-s_i and next first cell s_i. These switches use independent low amplitudes u=2,v=4 and mirrored complementary high amplitudes; 2u+v=8 permits one clean q9 after the next two G clocks, unlike symmetric switch.

The first exact G gives the following blocks (now viewed in their same spatial positions):

    00: [12,9,6]
    11: [4,9,14]
    01: [12,6,14]
    10: [4,12,6].

For any bi-infinite periodic/tape interior, canonical G symbols z=q-10h+l_next are ordinary q-9e on strict/matched cells and -1/10 on the opposite q9 wires; emitted q'_i=z_(i-1)+tau(z_i), tau swaps extrema. The first shadow in these four blocks depends only on previous orientation (3 or4), and the last depends only on current orientation (6 or5). Thus their inter-block next G first sums are exactly9. The second G gives

    00: [9,2,16]
    11: [9,14,4]
    01: [9,9,11]
    10: [9,7,9].

At separated switches (each run length at least3), the subsequent F flips the two pure species into a common orientation, with opposite wall charges. Far bodies are (9,6,12) in orientation0 and (9,8,10) in orientation1. At 0→1, including the modified neighboring blocks, the true collar is

    [9,6,13,0,0,4,0,9,10]

with total51 instead of 3*27=81, charge -30≡-3 mod9. At 1→0 the true collar is

    [9,8,9,18,14,18,18,5,12]

with total111 instead of81, charge +30≡+3 mod9. These are exact local matched11 zero and matched00 eighteen births. Their total charge cancels, but that fact alone does not prove either wall is renewable.

## Actual whole seed and exact independent pumps

For any independent u,v,w>=4 take original folded source

    [9] (14,4,9)^u [14,16,9] (2,16,9)^(v-1)
        [2,4,9] (14,4,9)^(w-1), true c18.

This is a real odd-width positive integer: choose high digits min(9,q_i), corresponding low digits q_i-min(9,q_i), and center digit9. Head raw9 and next strict14 force the first G, next head10 the second G, and then head1 the F. The true centers are c18→even→c16→c14. The actual third arrival is

    [2,11,8,10] (9,8,10)^(u-2)
        [9,8,9,18,14,18,18,5,12] (9,6,12)^(v-3)
        [9,6,13,0,0,4,0,9,10] (9,8,10)^(w-2)
        [7], true c14.

Every source/arrival has an odd raw coefficient among its first four cells, hence the actual integer is nonpalindromic.

The [exact JS certificate](orientation-amplitude-ggf.js), blob `6bfcbe3ef89921cd16edc521fefdfe3102e85dbc`, verifies actual literal reverse-add on base u=v=w4 and on each of the three independent one-period insertions. It checks original paired carry formulas, exact actual numeric successor, and all true centers. The independent repeat cuts are the same in all three clocks, indices4,19,31 (base row), with exact loop ports (l,h,previous high digit on G):

    t0: (0,1,0), (1,0,9), (0,1,0)
    t1: (1,0,4), (0,1,7), (1,0,4)
    t2: (0,1,-), (1,0,-), (0,1,-).

Equal cut ports preserve both carry recurrences, and on G the equal delayed high digit gives the same three emitted columns at the same cut. Thus insertion of any number of extra periods preserves the same whole outputs, actual clocks, and centers; the three cuts are disjoint and ordered and may be pumped independently. This proves the exact all-parameter finite statement, not a finite sample extrapolation.

## Scoped reciprocal phase attempt

The actual next head after T3 forces F,F,G (q0=2→5→10→1). The two far bodies then are exactly [12,6,9] and [0,18,9] in fixed phase coordinates. Starting from this pair the complete finite periodic-body pair graph under F/G has 240 reachable pair vertices and 480 arcs. A shortest exact return word to the two ORIGINAL orientation bodies [14,4,9] and [2,16,9] is `00001011`, FFFFGFGG. Combined with the given prefix the candidate actual whole calendar would be `11000100001011`.

One actual separated representative u=v=w12 was replayed only along this candidate, stopping at the first disagreement. The first nine clocks agree and all ten inspected rows are nonpalindromic. At source age9 true folded head [10,13,2,2,2] forces G, while this shortest candidate wants F. The candidate thus fails before any reciprocal endpoint. No other body path, cap choice or later event was scanned; there is no exclusion of all variable calendars. Actual renewable reserve accounting remains open.
