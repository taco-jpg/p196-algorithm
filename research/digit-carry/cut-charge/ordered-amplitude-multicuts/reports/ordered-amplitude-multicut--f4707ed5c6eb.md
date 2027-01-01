# Ordered amplitude-contact network: exact multi-cut law and ten-clock conversion

2027-01-01 UTC. Status: **no decimal Lychrel witness, no closed regenerative cycle**. Exact Python local arithmetic and paper gluing proof; accompanying original Lean 4.19 source is uncompiled, not an accepted kernel result. The supplied #967 hash 587569e21e014b0324f59ebea34a0cb9785d8c79 could not be fetched as a repository commit (422); the seven-clock contact was reconstructed directly without depending on that source.

## 1. All-width, arbitrary-cardinality physical law

Let a binary string a[0..N-1] have N>=8 and the first and last four bits zero. Put B=(10,8,9), A=(12,6,9), T(a)=(10+2a,8-2a,9).
The original raw folded word is [15,11] ++ T(a[0]) ++ ... ++ T(a[N-1]), with true doubled center 10.
Every pair coefficient lies in 0..18, the outer pair is positive, and the center is even. Realize a literal decimal input by taking low digit min(q,9) and high digit q-min(q,9) at each pair, and middle digit 5. Its leading digit is 6. This is a finite positive input, not an arbitrarily large-width limit.

The exact physical clocks 1..10 are G,F,G,F,F,G,F,G,F,F. Write the phase-t pair list as H_t ++ concat_{i=2}^{N-2} U_t(a[i-2],a[i-1],a[i],a[i+1]) ++ S_t, with actual center c_t. H_t and S_t and all sixteen local table entries for each t=0..10 appear in MulticutCertificate.lean.txt. H_t always has eight entries. Phase 0 agrees identically with the given source because its initial and final padding is B. The actual center sequence (doubled middle coefficient, none for even) is 10, none, none, 2, 4, 10, none, none, 4, 8, 16. Four overflows produce exactly four additional decimal digits by clock 10.

Proof of arbitrary-width gluing, not a finite-size empirical extrapolation:
For q in 0..18 and incoming carry k in {0,1}, normalize by d=(q+k)%10 and k'=(q+k)/10. Any q!=9 determines k' independently of k. Each local tile in rows t=0..9 contains a non-nine and has independent exit carry in either direction. Thus the ascending carry into an interior tile Q is the ascending exit of its preceding tile P, computed with arbitrary incoming 0; descending carry is the descending exit of its following tile R. In growth, the previous high digit is (P.last + reverseExit(Q))%10. These are the unique actual carries, not freely selected ports. Flat emits lo_j+hi_j; growth emits lo_j+hi_{j-1}, with previous high digit supplied by P. This is the original Agent107.FoldedTransducer.emit rule (including the actual initial delay 1 in growth). The 64 overlapping six-bit windows at each clock cover every interior triple of tiles. The explicit local checker validates equality with the next phase table for all 640 such updates. It also verifies all 160 tile anchor pairs and ranges. No cap width is searched.

For the two endpoint tiles, the first/last four zeros make the adjacent body tiles fixed background in all source phases t=0..9 (windows 0000, 0001, 1000 agree). They are anchored, so neither cap can acquire any carry dependence on remote body content. The reference word of eight zero source tiles has five body tiles; it supplies exact independent left and right cap/endpoint checks. The symmetric coefficient row H++body++S++center++reverse(H++body++S), with initial carry zero, is normalized with the actual final carry appended iff nonzero. The checked reference transition therefore proves both true cap emissions and true terminal width/center for arbitrary N, including both actual F and G cases. Induction on t proves every displayed global row for every finite permitted binary string. Each row has an odd coefficient in its fixed head, so any realization is nonpalindromic (a palindrome has only even reflected pair sums). This includes the initial chosen literal input and all ten outputs.

## 2. Ordered collision reactions, exact at clock seven

Set D=(16,2,9), C=(11,7,9), E=(11,8,3), J=(10,8,15), K=(10,7,9). A maximal run A^r occupying source tile indices l..rEnd affects exactly output indices l..rEnd+1. For r=1 the output is C C. For r>=2 the output is E B^(r-2) J K. All untouched tiles become D. Consecutive runs separated by at least one B have disjoint affected output index intervals, even for one intervening B. This follows by grouping the exact 16-entry phase-7 table; no independent contact or commutation hypothesis is required.

If M is the total number of A tiles, R is the number of maximal A runs, R1 counts singleton runs and R2=R-R1, the exact global output population is
  #D = N-3-M-R,
  #C = 2 R1,
  #E = #J = #K = R2,
  #B = sum_{runs r>=2}(r-2).
These are actual ordered products. The collision charge relative to mass 27 is -5,+6,-1 for E,J,K, so each complete collision has zero aggregate coefficient-mass debt. It recharges B locally for r>=3 while retaining nontrivial collision defects. A singleton creates two C but does not supply a net new body position: it uses an adjacent B location. In total, the body always decreases from N source tiles to N-3 output tiles. The head/terminal changes absorb the difference despite genuine width growth. In particular a stoichiometric solution using just this birth/collision reaction and count-preserving body recodings cannot replenish its body stock indefinitely. The return must release at least three body tiles per such lap, or change the very stock representation with an exact physical gain.

## 3. The next three clocks: global conversion and gap interference

The full phase-8,9,10 tables keep all collision products, rather than discarding them as bad local states. At t10 the background D has converted to (8,9,10), a rotation of B. For singleton A runs, the alternating contact pattern creates reversed-amplitude (10,9,8) tiles: windows 0101 and 1010 yield that profile. The intervening pattern 1001 (two zero bits between A contacts) gives a genuine all-nine tile. A close adjacent collision at 0110 yields (0,9,18). These are simultaneous ordered outcomes at any number of sites under the same autonomous head and actual center. They are not independent selectable reactions or an all-time closure. At t10 an all-nine tile is no longer an anchor, so the next local analysis must carry its entering ports from the actual neighbors. The original t0..9 anchor argument cannot be blindly repeated.

This extends the single isolated-contact birth to a general variable-cardinality collision and recharge network with nontrivial interactions. It does not establish a physical contact-to-contact regenerative cycle: the head [5,15,4,10,0,7,15,13], tail [7,15,9,1,18], center 16 are not a return to the source. The strongest next obligation is to find exact multi-zone cap release/renewal with a gain >=3 body tiles per birth macro; otherwise a balanced abstract stock reaction is insufficient.

## 4. Reproduction and verification scope

Independent local Python run: PASS 640 exact local updates, 160 anchor pairs, 30 boundary-port checks, 10 actual cap+terminal transitions, 11 odd-head witnesses. Additional 511 complete-word controls for all binary interiors of lengths 0..8 with four-zero padding: all ten transitions equal the local formula and all outputs nonpalindromic. Those controls are not the universal proof; the anchor/locality argument is.

Lean/lake were not installed in the agent runtime. MulticutCertificate.lean.txt is source-only; its five closed Bool certificates use ordinary kernel decide, but no compilation, kernel replay, axiom audit, or original global gluing formalization is claimed. The original source and definitions are unchanged. No existence theorem is asserted. The #967 immediate single-contact continuation remains separately owned.
