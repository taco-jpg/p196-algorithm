# Exact ancestry calendar for odd-rank contact renewal (2027-01-02 UTC)

Status: unrestricted prefix exclusions and explicit spatially pumped ten-clock physical relay; no all-time recurrence, no Lean kernel verification. Original reverse10, step, orbit, IsLychrel, DecimalLychrelExistence unchanged. Read main affine-run-existence-20261231/README.md blob 66ad84aefb47ecf4e51fba825def85b58aa57e96; odd-rank-contact-four-flat-relay-20270102/README.md blob a9d0cddb9b67f49f105d5ae176dc446f3dfd826d; centered-nine-master-debt-contact-20270102/README.md and lean/P196/Foundations/LychrelDigitSums.lean, lean/lean-toolchain (v4.19.0). Latest sampled commit 69547bcba1e85a0faa374746841d23ea5e642068 concerned ordinary single-stock boundary drafts, not an existence witness. No repository-wide novelty claim.

## Ancestry theorem: a later renewal requires consecutive growth

Consider the previous seven-clock relay GFFFFGF from even width, stock two, to X_r = 904 9^(2r) 508, r odd >= 25. The last F starts at folded raw [8,10,4,9^r; even], as established in the prior contact checkpoint. The source's outer raw sum is necessarily 10: the first G produces outer sum 1+(q mod 10), and four consecutive F clocks must follow. Each flat maps positive outer sum a to 2a+h, h in {0,1}; thus the first G must produce outer sum 1, and its input must have q=10 (q=0 would violate positive leading digit, and cannot grow anyway).

If the relay source occurs at time t>=4, there must have been an earlier growth (four flats starting with positive outer sum would give q>=16, impossible at source q=10). Since the source is even-width, that last growth was odd->even. Suppose it was followed by k flats before the relay, where k<=3 by the same doubling bound. The complete ancestry calendar is G F^k GFFFFGF. We now exclude k=1,2,3 for all ranks in question.

Use the exact outside-to-inside state encoding 20*l+10*h+z, where l is low incoming carry, h is high outgoing carry, and z is pending previous high digit in a G clock (zero for F). Initial states 0 (F) and 11 (G). For raw q in 0..18 choose H in {0,1} with floor((q+H)/10)=h; emit d+e for F or z+d for G, with d=(q+l) mod10 and e=(q+H) mod10. New state is 20*floor((q+l)/10)+10*H+(e if G else 0). Compose for each calendar except final F. Consume the fixed prefix [8,10,4,9] of its target, restricting first q positive. The exact reachable carry-vector set sizes (projecting away a nonessential flag) are:

| k | composed calendar | successive cardinalities |
|---|---|---|
| 1 | GFGFFFFG | 8,4,16,0 |
| 2 | GFFGFFFFG | 8,32,0 |
| 3 | GFFFGFFFFG | 8,48,8,0 |

Empty prefix state set excludes every possible interior and center. Because the initial odd width has r+1 folded pairs, the first four columns are genuinely present for r>=25; no center or fictitious padding enters the calculation. These are exact unrestricted exclusions, not sampled ranks. Hence every late relay of this architecture must be preceded immediately by a G, so the decisive surviving calendar is GGFFFFGF. This also applies to every return from X_r, which starts with outer raw 17 and therefore grows on its first clock. A return must use the consecutive-growth branch, regardless of the intervening contact path.

## Constructive sharp early ancestry

There is nevertheless a genuine ten-clock safe family FFFGFFFFGF for every j>=0, r=39+28j. This lies inside the previous odd rank residue class. Use an even folded raw source P C^j T:

P = [1,5,0,13,0,16,15,2,17,14,12,1,14,15,8,3,2,9,8,12,4,18,4,14,16,2,9,14,12,16,5,9,1,18,12]
C = [16,12,4,9,5,9,9,11,16,7,18,18,17,15,6,11,9,10,5,8,8,5,11,13,3,9,13,11]
T = [16,12,9,8,15,11].

The composed calendar without final F is FFFGFFFFG. Prefix P emits the first 35 target pairs, ending at carry vector (30,10,20,30,10,0,10,30,13), with third-flat-output-18 flag false. C emits 28 target nines, returning to precisely this vector and flag. T emits six more nines ending at (30,0,0,39,30,30,30,10,13), flag true. Thus the third-flat final raw pair is 18. The first three clocks are flat even->even and satisfy l=h at their midpoint. The first growth joins l=h=1 with z=9, giving true odd center 9; the next three flats have l=h=1, preserving center 9; the last flat has l=0,h=1, mapping center 9 to 8; the last G has h=1 and z+6+l=9, giving the extra true central folded pair 9. Consequently the output before final F is exactly [8,10,4,9^r;even] and the final integer is X_r.

Choose the most-significant half digits min(9,q) and the opposite digits q-min(9,q). This supplies an actual positive finite seed, first pair 1 and 0. All j have a common prefix carry path P. The first mismatch indices for the eleven actual states, obtained from the common initial columns of that path, are [0,2,0,2,0,2,1,1,0,0,0]; they depend only on the prefix and hence certify safety for every pumped rank. Initial width 2(r+2), final width 2r+6; exact centered stocks [0,0,0,2,1,1,1,1,0,0,2r]. The packet is an exact spatially pumped relay, not a recurrent orbit.

Importantly this particular ten-clock source cannot have ANY positive predecessor. A preceding flat would create four consecutive flats before the relay source of outer sum 10, impossible by doubling. A preceding growth would be the excluded k=3 case. This proves that extending this particular early flat ancestry is not a viable temporal renewal route. It is not an exclusion of GGFFFFGF.

## Verification and missing obligation

audit.js (commit 5ffc82fb415ebf5df6cc95c2d89621c569b9e1d7) executed successfully: exact prefix/loop/suffix and all true center tests, three finite prefix exclusions, 81 original-integer controls j=0..80, 810 physical transitions with all stock, width, palindrome and final-integer assertions passed. A local exploratory C++ predecessor composition for GGFFFFG found no accepting center up through 100 processed columns, but this is only a bounded diagnostic and is NOT an exclusion or an all-rank result. The next decisive obligation is an unrestricted analysis of GGFFFFGF (initial odd center must physically flush one extra pair), followed by a forward bridge from X_r into its antecedents if any exist. The two growths at the start of that surviving calendar must be truly consecutive.

Local lean/lake executables absent. No kernel proof, no custom axiom, sorry, admit, native_decide or definition changes. Serotine not used to avoid displacing agents. DecimalLychrelExistence remains unproved.
