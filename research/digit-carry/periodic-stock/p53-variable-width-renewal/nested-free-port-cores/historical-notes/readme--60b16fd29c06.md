# P53 free-port true-center cycles and two-stock bridge (2027-01-01)

OPEN. Paper construction and finite computation, NOT Lean verified. Main README blob 883cd9f73b9cb847899faca442af6a76dc0c1275 and recent commit 0e5602113456118c0759478192cd26ccf066f29b checked first; required free-calendar-periodic-quotient README blob 6a3479530600c012fd178632b52cd794058515f7 read, plus padded SMT and autonomous center checkpoints.

Reverse the synthesis direction: fix P53 growth calendar g=(0,0,1,0,0,0,1,0,0,0,1,0), but permit a free inner port b. A nonempty symmetric canonical cap C whose first coefficient differs from 9 and whose odd center is even determines b=1 iff its first coefficient is below 9. Normalize from b to opposite carry 1-b, append digit 9b on growth, form mirrored digit sums, strip r_C outer nine pairs. This is a true-center map, not ordinary decimal dynamics in isolation.

Three exact free-port cycles found, periods 48,24,24, with phase-zero roots [17,12,14,14,12,17], [0,3,15,9,14,9,15,3,0], [12,9,1,10,14,14,10,1,9,12]. Growth totals 12,6,6; stripped-pair totals 6,3,3. The first is genuinely mixed temporal blocks. Port schedules and roots in run.json. Compatibility with the exterior remains missing.

## Exact nested physical construction

Write coefficient row H 9^k A 9^j C 9^j rev(A) 9^k rev(H). H is the P53 exterior, with low outgoing p. Require norm(A,p)=(D,b), norm(rev(A),1-b)=(E,1-p). On flat Z=D+rev(E), pointwise. On growth Z=(D followed by 9(1-b))+(9p followed by rev(E)). Strip l leading and r_A trailing nines to produce nonempty A'. Exact next reserves are

    k'=k+|H|-|H'|+l
    j'=j-g+r_A+r_C.

The high reflected digit contribution shifts one column on growth, using the outer stock at the left and the inner stock at the right. The inner stock consumes one pair on growth because both A and C grow by one before trimming. At every cut the nine columns preserve the actual opposing carries. The outer stock gives a mirrored digit mismatch (second digit on growth, first on flat). The complete expanded-row and exact integer arithmetic checks in search.js test this identity independently. It holds for all reserves sufficiently large to keep both stocks at least two throughout.

For a closed T-clock phase+A cycle with closed H,C, width accounting gives sum(l+r_A)=sum(g) and 2sum(r_C)=sum(g). Therefore lap stock gains are sum(l) and sum(g)/2-sum(l). If sum(l)<=sum(g)/2 both are nonnegative with positive total. Choosing finite initial reserves at least two plus the largest prefix deficits gives all-time ordinary nonpalindromicity by induction. No compatible A found.

Alternatively synthesize a new ordinary exterior directly matching the core's b and g. A returning head yields k'=k+|H|-|H'|+r_C and positive gain sum(g)/2. No compatible exterior found.

## Execution and limits

Run node search.js and node direct-outer.js. 75,448 cap roots, 15,044,136 cap transitions, 75,180 horizon cutoffs, 134 empty outcomes, three distinct exact free-port cycles. Nested connector: 326,924 roots, 461,602 admitted clocks, 326,884 guard failures, 40 empty connectors, no cycles, max survival 16. Direct exterior: 1,046,920 roots, 1,341,126 admitted clocks, all failed, max survival 15. Each search passed 12,000 expanded physical controls. Canonical endpoint filters and finite/sampled root domains restrict the results; cap horizon cutoffs prevent a complete cycle catalogue. Next constructive objective: temporal-column synthesis of a variable-cut connector with fixed genuine center ports, or find compatible exterior from a larger free-port center family.

No Lean executable locally, no new kernel proof. Serotine authenticated status did not disclose a free slot; no registration or intervention. No unconditional existence or impossibility claim.
