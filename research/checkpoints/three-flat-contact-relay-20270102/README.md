# Three-flat contact relay, new 58-pair loop (2027-01-02 UTC)

Status: unrestricted spatial construction, not temporal renewal. Original reverse10, step, orbit, IsLychrel, DecimalLychrelExistence unchanged. No new Lean theorem or kernel verification.

## Sources and choice of direction

Read current main affine-run-existence-20261231/README.md (blob 66ad84aefb47ecf4e51fba825def85b58aa57e96), two-flat-consecutive-growth-relay-20270102/README.md (blob 51c51704e2506d1645ab867b42a7f658c62e1a04) and its audit.js, centered-nine-master-debt-contact-20270102/README.md (blob 19a0802d3939cc01fe3033342fd18502a76b8cef), lean/P196/Foundations/LychrelDigitSums.lean and lean/lean-toolchain (v4.19.0). Recent commit messages checked through 6e8505aa13e561f552530c9b948af0ca0dfd85a9 (mixed-calendar central stock renewal criterion), 960b055eaecd6210560f1855d83d1bea97022a4a (postcontact outcomes), 45dee346ab1f2d44aa2f80c1925cd53b03461a67 (stock-supported safety). Public web search did not surface the private repository; authenticated reads succeeded.

The previous 42-pair loop cannot be lifted directly by one extra physical predecessor. Rather than repeat it, search a different exact product-state cycle with an additional leading flat stage. This produced an explicit 58-pair cycle with a physical true-center closing suffix. Search was heuristic; the resulting certificate is unrestricted in rank.

## Exact construction

Let P,C,T be the explicit integer arrays in audit.py, lengths 49,58,19. For j>=0 take folded raw-pair word P C^j T, true center 5. Realize a raw pair x by left digit min(9,x) and right digit max(0,x-9). This defines a positive odd-width integer Y_j of width 137+116j with unequal first and last digits.

Use the ten-stage calendar FFFGGFFFFG, then one final F. In each stage encode carry state s=20*l+10*h+z, low incoming carry l, high outgoing carry h, pending high digit z (zero in F). For input raw pair x, choose H in {0,1} with floor((x+H)/10)=h. Set d=(x+l) mod 10, e=(x+H) mod 10. Next state is 20*floor((x+l)/10)+10*H+(e if G else 0); emitted pair is (e,d) for F and (z,d) for G. Start F at 0 and G at 11. This is physical column addition; in G the pending high digit accounts for the leading extra column. Feed each emitted pair sum into the next stage.

The audit finds a path on P from the prescribed initial states to R=(10,30,0,0,6,20,10,0,10,32), emitting [8,10,4] and then 46 nines. On C it emits 58 nines and returns exactly to R. On T it emits 19 nines and arrives at V=(10,20,20,24,35,0,30,30,20,26). These three exact finite path checks establish the streamed recurrence for every j, not only tested j. The mismatch indices for the ten outputs are [1,1,0,0,0,2,1,1,0,0], all within the shared prefix.

True-center flush: the first three F stages transform 5 -> 0 -> 1 -> 3, with matching outgoing carries. The first G emits an extra pair with sum 11. Feeding that into the remaining stages yields a nine and reaches (32,0,20,30,10,13). The second G on an even input closes with true center 2; the four F stages transform 2 -> 4 -> 9 -> 9 -> 8. The final G closes with extra pair sum 9. Thus no fake center or unaccounted width remains. The ten-clock output has even folded row [8,10,4,9^r], r=67+58j. The final F gives exactly X_r=904 9^(2r) 508 by adding symmetric raw columns, with no overflow. This is nonpalindromic by its end digits. All twelve states are nonpalindromic. Physical calendar FFFGGFFFFGF.

Alternating digit sum of Y_j is -75-31j, since the pair count is even and the loop length is even. It is divisible by 11 precisely for j=10 mod 11, giving r=647+638k. This is only a necessary late-orbit residue condition, not proof of ancestry.

## Unrestricted dead-prefix obstruction

The particular new selected source begins [1,3,15]. It has no positive physical predecessor at ANY rank. Exhaust all preceding raw pairs and physical carry edges by the same rule, filtering output sums. For F, start at 0; the first required sum 1 is impossible (positive input pair has minimum flat output sum 2). For G, start at 11. After the first required sum the reachable state set is {20,31}; after sum 3 it is {2,13,21,32}; sum 15 kills all states. Because the target is odd-width, both potential preceding widths have the same folded pair count, and the three-pair prefix cannot cross the true center. The impossibility is independent of the remaining word and j. This eliminates this source, not the entire eleven-clock calendar. In particular, even its divisible-by-11 members cannot be used in a late orbit.

## Verification and next obligation

audit.py committed at 4249b0f009590f488618be3b9207f5479f602bce. Executed equivalent local Python certificate: three exact paths, true-center flush, all ten mismatch positions, residue formula, 31 independent original-integer controls (341 literal transitions), exact empty inverse prefix sets. All-rank proof is path concatenation and the finite carry rule, not the integer controls. No Lean/lake executable available locally; no kernel claim. Serotine not used to avoid displacing agents. Repository-wide novelty unconfirmed.

The 42-pair loop obstruction is bypassed by a genuinely new 58-pair cycle, but the new first three raw pairs are dead. Do not simply extend this fixed prefix: require an admissible physical inverse of the full initial prefix while constructing the next loop, or pivot to a forward contact map. The decisive obligation remains a forward, rank-increasing return from reachable X_r to an admissible birth chamber, with all-time safety. DecimalLychrelExistence remains open.