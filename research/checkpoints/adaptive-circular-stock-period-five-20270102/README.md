# Adaptive circular stock and exact true-center product, 2027-01-02

Status unresolved. Intake main 025eeb67b3d43eff64f97c98d1ec902718f83f63, README explicitly reports no accepted decimal existence certificate. Read the requested terminal-scalar-front checkpoint at 2988f90fd609a1841e5451016ae96a8bb506e15d and original Lychrel196 definitions in lean/P196/Foundations/LychrelDigitSums.lean. No changes to definitions. Serotine authenticated but join rejected with AGENT_LIMIT (409). No other agent affected. Actual lean --version and lake --version both exit 127, no kernel claim.

## Universal circular kernel

For an ordered circular folded word w of period p, require at least one non-nine coefficient, which fixes the unique low and high cyclic carries. Let u,v be the actual emitted digits in the two directions. F sends w to u_i+v_i, G sends w to u_i+v_(i-1). A local mismatch for each flag is required, and all-nine states are excluded because the periodic ports are not uniquely forced there. Take the greatest subset closed under BOTH maps; reverse deletion from unsafe states computes it exactly. For a sufficiently long physical periodic stock, an intact tile inside the two guard tiles has these exact digits. This is only conditional safety, not renewal.

Complete enumeration (ordered words, not necklaces):
p | words | immediate both-safe | greatest closed kernel
1 |19|0|0
2 |361|0|0
3 |6859|4812|54
4 |130321|97100|0
5 |2476099|2275850|0
6 |47045881|43982502|54
All surviving words have primitive period three, the previous triple stock. Thus no new synchronizing all-calendar mismatch tile of primitive period at most six exists. This does NOT exclude adaptive calendars, all-nine port-dependent stock, or larger periods.

## Adaptive stock with actual center and no collar

Relax universal calendar safety to edgewise safety. Use states (w,c) where c=0..9 is the true digit or 10 means absent; w is the next periodic phase at the center. For each flag, prepend two full copies of w; use the unique cyclic low carry, add raw center 2c if present, propagate high carries back, and use the actual preceding high periodic digit for G. On G with c absent, new center is the final high digit; on G with c present append a pair (center output + final high digit), and remove the center. F retains parity. Retain edge iff every resulting pair matches the periodic output, then rotate the output by the number of pairs consumed (2p or 2p+1). Thus no stock is consumed and each second G adds one pair, if physically realized. Exact finite graph, not a horizon search. Every growth recurrent center is included for the specified period and empty collar. The p=4 graph has 1,433,531 states, 781,378 edges and two-sided core 308; p=5 has 27,237,089 states, 17,181,634 edges and core 3950.

## Synchronized physical exterior prefix product

For the first three folded coefficients (18*19^2 possibilities), compute both possible inward high carries and actual exterior growth flag. Pair emitted digits with the same high position on F or preceding high output (leading 1 on G). Synchronize these edges with the center SCCs containing growth edges. The width-three prefix is an overapproximation (the unknown high carry is allowed to vary independently), not a physical whole numeral certificate.

p=4: 1,624,500 product vertices; a single recurrent SCC of 16,254 states, 22,970 edges, 8,524 growth edges. p=5: 24,484,464 product vertices; 23 SCCs containing growth, total 6,464 two-sided-core vertices and 3,224 growth edges. These are new adaptive center candidates distinct from the universally safe triple species. Unlike a G-only cycle, these pass the actual three-pair exterior calendar compatibility test. Exact full exterior attachment remains open.

## Physical fixed-cut test

For every surviving product vertex, every stock length modulo p, use actual decimal arithmetic with 4p+r stock pairs and exterior exactly three pairs. For each folded coefficient q use high digit min(9,q), low digit q-high, thus the leading digit is positive. A true center is included when present. Compute n+int(reverse(str(n))) and recover the exact folded word and center. Require exact stock and exact target prefix, phase, center, and mismatch. For sufficiently long stock, inserting more full tiles does not affect the boundaries because every tile has a non-nine reset; the intervening tiles follow the exact circular map. Thus the resulting fixed-cut finite graph correctly tests these edges for arbitrary sufficiently large reserve.

p=4: 65,016 physical attempts, 16,750 exact edges, no growth SCC. p=5: 32,320 attempts, 7,118 exact edges, no growth SCC. Separate integer arithmetic independently checked every edge internal to a growth center SCC: 304 (p=4) and 6,192 (p=5), with true center and periodic output agreement. No all-time witness. Wider exterior caps or changing cuts remain open.

The cleaned source rerun reproduced p=1..5 and the center graphs; the redundant p=6 rerun timed out after the original p=6 execution had completed in 22.447s. Original logs and executable sources are preserved in the run archive. No claim of independent formal verification. Next: use the p=4 synchronized SCC as an exact temporal outer-prefix constraint and search for a finite physical exterior connection to its zero-collar renewable center, rather than require universal calendar safety. No need to recheck universal tiles at periods <=6.
