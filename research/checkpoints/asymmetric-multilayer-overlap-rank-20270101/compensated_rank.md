# Compensated unequal-width signed-loop rank retention (2027-01-02)

**Universal paper construction, exact physical Python replay, local Lean draft not compiled. Not all-time renewal.** This breaks the preceding nonuniform C/A/B six-clock rank-collapse obstruction by introducing a new signed loop and a compensating zero-charge loop, rather than rearranging C/A/B.

## Two new signed loops

Use the inward signed state notation from cross_width_rank.md, S=(1,0,-1), J=(2,-1,-1), K=(1,-1,0).
In addition to C, A=(S,K), B=(S,J,K), use
D=(S,J,J,K) and H=(S,J,J,J,J,K).
Their long coefficient words are 1221 and 122221, and their short edge words are (11,11,11,0) and (11,11,11,11,11,0). Each edge satisfies q+a-10u=p+v-10b and all coefficients lie in 0..18; the last short coefficient and the short center are zero. Hence arbitrary concatenation with C/A/B gives exact unequal-width same-next realization by the old signed telescoping argument. The physical outer source digits are positive and the exterior folded sums 1,11 are odd.

For either orientation the local integer values at t=0,1,2,3 and the t=4 all-incoming-one palindrome X are:
D: 1221,2442,4884,9768,8448.
H: 122221,244442,488884,977768,845548.
AA:1111,2222,4444,8888,7777.
BB:121121,242242,484484,968968,838838.
All first three sums have zero terminal carry; at t=3 all reflected sums >=9, with exterior >9. All X endpoints are 5..8, the second digit plus first >=10, and the forced first-out-one multiplication carry tape ends in one. Thus the physical proof of nonuniform_rank_barrier.md applies unchanged, including actual initial and final carry corrections M4=X+E-1, M5=11X, M6=22X-99(D_total-E/10), E=10^W. Here D_total is the reflected multiplication carry tape, not tile D.

The old local charge residual, i.e. 990000*d -28746149*u0 +17758239*u1 -1109890*x +989*(10^l-1), is -9900000 for D (d=1101) and zero for H (d=110011). For AA, BB, C and their orientations it is zero by telescoping the original tiles. Summing at actual positional weights, let Z be the sum of 10^p over every oriented D occurrence across both halves. Then
    10000*M6 = -28746149*M0 +17758239*M1 -889890*M4
               +989879*E -890879 +9900000*Z.
The sign is positive: the local residual is subtracted when substituting -99*D_total into the M6 equation.

## Arbitrary retained rank, not merely a finite grid

For any m>=3 put Q=10^m-1, g=gcd(99,Q) (9 if m odd, 99 if even), Qp=Q/g and k=(Qp-1)/2, a nonnegative integer <Q. Set L=6m. Make length-L superblocks with A/B padding: every required padding length is >=2 or zero, so express it as 2a+3b. In each pair of variants padding is identical.
- C block: C at offset 0, padding to L.
- D block: D at offset p=2m-2, padding before and after; base variant AA instead.
- H block: H at offset s=2m-3, padding before and after; variant BB instead.

Take Q copies of each of the three base superblocks (C, AA, H) in the low folded half. Replace k AA variants with D, and k H variants with BB. The precise order is immaterial for the residue argument because every block has length L divisible by m. All boundaries are signed-loop joins. The high half traverses the reversed blocks and reversed tile orientations. Total W=6QL, so E=1 modulo Q. Initially each of M0,M1,M2,M3 and X has residue zero because each complete base block occurs Q times at the same exponent residue in each half.

At t=0 the D-minus-AA change is 110, and H-minus-BB is 1100; at t=1,2,3 these changes are multiplied by 2,4,8. At X the changes are 671 and 6710. Since p=s+1, the opposite substitutions cancel exactly on the low side modulo Q. On the high side the positions are W-(blockStart+p)-4 and W-(blockStart+s)-6, congruent to p and s respectively because 2p+4=2s+6=4m. Thus the changes also cancel on the reflected side, preserving all five zero residues. M4=X+E-1 and M5=11X preserve rank.

Z=2*k*10^(m-2) modulo Q, since every D begins at exponent congruent to -2 on both sides. Reducing the new charge identity gives
    10*M6 = 99*(1+100*Z) mod Q
            = 99*(1+2*k) mod Q = 99*Qp mod Q = 0.
Since 10 is invertible modulo Q, M6 is divisible by Q. Every one of the seven actual states retains the prescribed arbitrary rank m. This is a universal finite-parameter construction; no extrapolation from diagnostics.

## Exact safety and physical width

At least one C occurs (indeed the first block begins with C). The original C mismatch witnesses at t=0,1,2,3 survive each join because the t=0..3 local block terminal carries are zero. For t=4 the outer digits are 1 and 7 (X endpoint 8 reduced at units), for t=5 they are 9 and 8, and t=6 they are 1 and 7. The first carry at actual units in multiplication by 11 is zero, rejoins the prescribed tape at the next digit and the true top terminates without extra overflow. The ordinary widths W,W,W,W,W+1,W+1,W+2 and calendar FFFGFG follow. Both original sources have width W and W-1 respectively, and their first common target has width W. Both predecessor paths and all prefixes of the six-clock calendar satisfy 2G-T<=3. No palindrome is skipped.

Executed exact digit-array replay including signed edges, literal reversal, both sources, all seven residues, widths, and nonpalindromicity: m=3, W=107892, k=55; m=4, W=1439856, k=50. This does not demonstrate a return or a finite Lychrel seed. In particular M6 ends in 7 rather than 1, so it cannot be an immediate mixed-width coalescence target. The construction enlarges initial finite stock as m grows; it provides no autonomous physical replenishment. Next analytical target is an actual return to the signed coalescence boundary, with the compensated loop species maintained or regenerated, rather than more rank-only finite constructions. Local Lean 4.19 runtime unavailable; the draft checks only the numerical and algebraic identities when compiled. Serotine registration rejected AGENT_LIMIT. Root README still reports no accepted existence proof.
