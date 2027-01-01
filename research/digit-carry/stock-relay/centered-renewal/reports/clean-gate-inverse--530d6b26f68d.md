# Clean dual-birth gate: complete short inverse language and pumped four-clock prehistory

**Status: PAPER PROOF and reproducible exact finite carry-graph computation; not Lean-verified; no decimal Lychrel existence theorem.** This concerns the clean two-gate family of [dual-birth-gates.md](dual-birth-gates.md), not the separate P53 inverse-strip or free-exterior SCC searches. The original folded transducer is `lean/P196/FoldedCarryTransducer/Definitions.lean`. Reproduce with `python3 research/checkpoints/centered-stock-relay/clean_gate_inverse.py`; exact source blob c4db26ac9f248560cc87e705cdedfe1d6f14719d, SHA-256 fc77c5d244f901c7fb90ae64b0b540a27cfcc6f49ff8a048f495262cf52741e7, published 5887b3c721d0b47061da9790500f9eadfa4bc1be. The local execution passed and the fetched publication blob equals the executed blob. Lean 4.19 and official kernel replay were unavailable.

Write Q(a,b,c) = 9^a [4] 9^b [14] 9^c, a,b,c >= 1, a true even folded word. F and G denote actual flat and growing reverse-and-add clocks. All indices are zero-based. The previous clean-birth result supplies Q --F--> 18^a 9^(b+2) 0^c, not a renewal.

## 1. Exact growing-clock phase charge and centered-nine inverse

Use cut state (l,h,d), low incoming carry, high outgoing carry, and the actual delayed high digit for G. At a column q, let next state be (l',b,d'), with l'=floor((q+l)/10), h=floor((q+b)/10), d'=(q+b) mod 10. Output y=(q+l) mod 10+d. Define the signed charge A=d+l-h. Then substitution gives

    A' = y-A+11(l'-h).

In particular A' = y-A modulo 11, for every physical column, including the leading column whose initial state is (0,1,1) and A=0. If y=9, the exceptional residue 10 modulo 11 is fixed by this reflection. Actual A is between -1 and 10.

For G from an odd source to an even target, the real source center digit z is 0..9, its terminal high carry h=floor((2z+l)/10), and the extra output pair is y_end=d+(2z+l) mod 10. Consequently

    A_end = y_end - 2z + 9h.

If y_end=9, this lies in 0..9: h=0 for z<=4, h=1 for z>=5. On every earlier common column emitting the same terminal nine suffix, the charge remains outside the exceptional residue; hence it is represented by 0..9 on both cuts. The equality for y=9 now forces l'=h, A'=9-A, and

    q = 9-A+9h.

Thus a complete G predecessor of an even centered nine suffix has alternating charge A,9-A; all its interior common-column inputs have this explicit alternating low part and a binary high decoration. It cannot use the opposite-carry q=9 self-loop (which has charge -1 or 10). Matched nine is allowed at charge endpoints 0 and 9. This is an exact terminal restriction on the local decorated-strip freedom, not an assumed center port.

More generally, for the entire even target of m pairs, let S=sum_i (-1)^i y_i. Summing the alternating charge equation and using the real extra pair gives

    (-1)^(m-1) S = 2z-9h (mod 11).

The right side is one of 0,1,...,9, never 10. For Q with a,b even, S=-10 when c is even and S=-1 when c is odd; the normalized charge is always 10. **No such Q can be the immediate output of G**, at any positive stock lengths. A return to this subfamily must end with F (unless it is the original root).

## 2. Complete two-clock classification, including actual head and center

There is a physical odd source with an FG or GF prehistory of Q exactly under the following conditions. The same table remains exact when every one of the three rows is required to have at least one odd folded coefficient (a sufficient literal nonpalindrome witness).

- FG: a even, b odd; all c.
- GF, a odd, b odd: c != 2.
- GF, a odd, b=2: c=3 or c>=5.
- GF, a odd, b even >=4: c>=2.
- GF, a even, b even: all c.
- GF, a even, b=1 or (b=3 and a<6): c=2 or c>=4.
- GF, all remaining a even, b odd: c>=2.

In particular GF is possible for every a,b and c>=5. This is not a sampling assertion. The exact product uses the 4 possible F states (l,h,-1) and 40 possible G states (l,h,d), all binary carries, d in 0..9. A common column enumerates q in 0..18, all valid outgoing high-side choices in both rows, the actual intermediate coefficient x and final y. The first column starts both original initial states and requires q,x>0. Since the target is even and exactly one G occurs, the source is odd and the last target pair is the actual extra pair. For FG, F passes its real odd center to the G terminal, which emits the last pair; for GF, G emits its real extra pair, F processes that column and then meets its true even terminal. All center digits 0..9 are enumerated. No arbitrary terminal carry is accepted. The optional two-bit mask marks an odd coefficient in each earlier row, including the extra intermediate pair in GF.

Soundness follows by concatenating the original column transitions and terminal in both rows: the low carry starts at zero, the high carry ends at the real center, and backwards recursion uniquely determines the high stream. Both clocks are genuine; every admissible source pair word with positive head is realized by high digits min(9,q) and reflected low digits max(0,q-9). Completeness follows by recording the actual ports of any physical two-step path.

To check all lengths, after the first nine form the exact reachable subset of product states. Repeated target 9 acts by one fixed subset map. The script iterates each subset until exact equality (not a hash-only test or a length cap), then inserts 4, repeats the procedure for the middle nine block, inserts 14, and repeats for the remaining c-1 nines. The final acceptance tests the last 9 through the terminal gate. For each block, representatives cover the transient plus a common period of the subset orbit and the displayed parity/finite-exception formula. This decides every positive triple. Executed outputs:

    all-length subset classification 0 1 odd witnesses False representatives 576
    all-length subset classification 0 1 odd witnesses True representatives 576
    all-length subset classification 1 0 odd witnesses False representatives 512
    all-length subset classification 1 0 odd witnesses True representatives 512

## 3. Explicit all-parameter GF precursor, and why it cannot be iterated naively

For A>=1, B>=2, c>=1, define an odd source, actual center digit 7,

    P = [13,5] (4,5)^(A-1) [7,2,2] (2,7)^(B-1) 9^c.

Its true G output is the even word

    M = [4] 9^(2A-1) [12,9,4,4] 9^(2B-3) [17] 9^(c-1) [4].

Its true F output is Q(2A,2B,c). Proof: in P the initial 13 makes low carry 1, the next 5 resets it, and all subsequent low carries are 0. The odd center 7 gives high carry 1; the trailing nines retain it, the preceding 7 resets it, and the head 13 gives actual overflow. Hence the high residue of the last 7 is 8, of the following nines 0, and the real center residue is 4. Substitution into the G emitted-column formula gives M including the actual final extra 4. In M the first long nine block is opposite-carry 01; the first 12 has both incoming carries zero; the subsequent 9 and first 4 receive low carry 1 and high 0, the second 4 receives low 0 and high 1, and the second long nine block is 01. The 17 has both incoming carries zero and gives 14; the trailing nines are 10, the terminal 4 has low 1, high 0. The actual leading 4 has high incoming 1, so there is no growth. This gives Q exactly. All three rows have an odd coefficient. Direct integer reverse-and-add controls passed for 294 parameter triples.

However **no member of P has an FG or GF physical predecessor**. Here the target would be odd, so its final center is 7; the contradiction already occurs before the terminal. FG has empty first-column support because a G output leading pair cannot be 13. For GF, after [13,5] the subset has four states; after one copy of (4,5) it again has four; after two copies it is empty and fixed. The first set is killed by prefix [7,2] and the second by [7]. Thus no A>=1 can pass [7,2,2], irrespective of B,c or the actual terminal. This is an all-width exclusion of the particular explicit source formula, not of other inverse witnesses or other calendars.

    P prefix obstruction 0 1 [0] 0 1
    P prefix obstruction 1 0 [4, 4, 0] 2 1

## 4. Alternative complete four-clock prehistory with three independently pumpable stocks

The exact ROOT literal in the companion script is an even source of 97 pairs. Its actual G,F,G,F clocks give Q(48,24,24). The four input rows have true centers respectively none, 3, 7, none; their pair counts are 97,97,97,98. Final row is even with 98 pairs. All five rows have an odd coefficient before cut 14.

The product port tuples (l,h,d) at both ends of each half-open cut interval below agree exactly in each of the four input rows. Here -1 is the original F delay sentinel, and the overflow bit and started flag are fixed by the phase/cut.

| row | [14,44) | [60,66) | [74,76) |
| --- | --- | --- | --- |
| G input | (0,1,3) | (0,0,5) | (0,0,7) |
| F input | (0,1,-1) | (0,1,-1) | (0,1,-1) |
| G input | (0,0,5) | (1,0,1) | (0,1,0) |
| F input | (1,0,-1) | (0,1,-1) | (1,0,-1) |

All three corresponding final output intervals are entirely nine. For arbitrary i,j,k>=0, repeat the three ROOT slices i+1,j+1,k+1 times, respectively, keeping all other cells unchanged. Concatenating the same verified walks proves, at every phase, the corresponding simultaneous insertion of the output slices; the exterior initial state, true terminal state, parity and actual center remain unchanged. The final target is therefore

    Q(48+30i,24+6j,24+2k).

The odd witnesses before cut 14 persist in each of the five rows. This is an arbitrary-width, independent-three-parameter physical four-clock prehistory, with a proof by exact port equality and concatenation; it is not inferred from the 64 additional direct decimal controls.

## 5. Remaining all-time obligation

The new four-clock family avoids the obstruction to the simple P formula, but its source is not Q, the slices have different motifs from the terminal stocks, and no inductive return or recursive inverse covering from bounded-width roots has been proved. The two-clock classification supplies exact gates for arbitrary target widths, not indefinite predecessor existence. A valid offline inverse approach must cover an unbounded family by safe predecessors in a recursively stable language, with strict size/value descent to finitely many possible roots (or prove another complete recurrence). A finite fixed-depth predecessor family, even with arbitrary stock widths, cannot replace that condition. No accepted decimal certificate or original-196 conclusion follows.


## 6. Exact arbitrary-time composition obstruction for the pumped source

Companion `clean_gate_prefix.py` exact executed blob baff547dc327ad59b601f5520e65c5a067c93d4a, SHA-256 c32e11eb3adbb4293d591ccdc1188c2c8289f4ef0e8689e1086f3cc9d89b8694, published 711baa3c4ceffa4f75daa5827c4f134a52b03d34. Not kernel-verified.

For a prefix p of k folded pairs, choose either possible actual high carry b at its right cut. Compute h backward through p, then the actual growth bit h[0], low carry from zero and emitted prefix with the genuine delay. Every actual successor of a complete word with prefix p has one of these two prefixes, regardless of what its suffix or true center is. The folded width never decreases. Thus the finite reachable closure of (9)^k under these two operations contains every future k-prefix of every complete word starting with that prefix. This is a sound overapproximation; accepting a prefix in the closure does not establish a physical trajectory.

For k=3 the complete closure has exactly 4194 distinct prefixes and excludes (15,6,5), the fixed leading prefix of every pumped ROOT of section 4. Therefore **no clean Q with a>=3 can ever reach any member of that entire pumped four-clock source family**, at any future time. This decisively blocks the straightforward Q-to-ROOT-to-Q renewal composition, not other GFGF inverse witnesses. The computation iterates the queue to exhaustion, and is not a finite time simulation.

For k=5 the complete closure has 497471 states. The exact product of the two initial F and G transducers, restricted to five output nines but permitting all right-cut states, allows precisely five input prefixes:

    (9,0,4,10,4), (9,0,4,10,8), (9,0,4,10,9),
    (9,0,9,0,4), (9,0,9,0,9).

All five are outside that complete reachable closure. Thus after any time t>=2 on any orbit starting with five leading nine pairs, it is impossible to have five leading nine pairs with the immediately preceding two clocks FG. This excludes that terminal calendar for a same-family return even when its target parameters pass the separate full inverse classification. It does not exclude GF, GFGF or other calendars. In particular, a constructive next target is an alternative inverse family with a physically reachable exterior prefix and a nondepleting parameter map; neither has been supplied here.
