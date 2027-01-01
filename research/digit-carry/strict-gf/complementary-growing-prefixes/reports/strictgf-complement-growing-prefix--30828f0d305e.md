# Exact full-port complement obstruction and alternating-cap pivot

Status: **No existence proof.** Exact integer finite-graph computation of an all-width necessary condition, plus an analytic conjugacy. This is not an observed-support search, finite orbit simulation, SAT lower bound, or Lean kernel check. Local Lean draft is explicitly uncompiled.

## Original physical transitions

For a raw mirrored digit sum q in [0,18], low incoming carry l, high outgoing carry h, choose high incoming carry b in {0,1} with floor((q+b)/10)=h. Write u=(q+l) mod 10 and v=(q+b) mod 10. The low outgoing carry is floor((q+l)/10). For F the new raw pair is u+v; for G it is u+d and the new delayed digit is v. The incoming G delay d is a decimal digit. The head is (l,h,d)=(0,1,1) for G and (0,0,0) for F. F states have d=0. This matches the original strictGF formulas visible in source ccdb055df1a342f24085ed0ea308298c5ca2c1bc, research/checkpoints/strictgf-cofinal-reverse-cover-20261231/witness_families.js.

The GF GF macro has 40*4*40*4 = 25,600 possible full port states (including unreachable ones), not the trimmed 18,316-state graph. The exact one-clock center rules are: even F iff l=h, even G iff l=h with new center d; odd F iff floor((2c+l)/10)=h with new center (2c+l) mod 10; odd G uses that same test, emits the extra pair d+(2c+l) mod 10 and removes the center. Hence the four-clock terminal emits exactly one additional pair at an even-to-even macro, retaining the actual center on intermediate clocks. The checker includes this terminal, not an arbitrary cap.

## Analytic symmetry and all-width obstruction

Complement q by 18-q; complement each bit carry by 1-bit and each digit by 9-digit (including the G delay). Keep the F delay zero. The two decimal column equations q+l=10L+u and q+b=10h+v are transformed into (18-q)+(1-l)=10(1-L)+(9-u) and (18-q)+(1-b)=10(1-h)+(9-v). Thus both F and G outputs are complemented. The even-center equality is invariant, and the odd-center equation 2c+l=10h+w becomes 2(9-c)+(1-l)=10(1-h)+(9-w). This proves the complete local carry and true-center conjugacy. It does not preserve the physical head itself.

Call the componentwise four-clock complement C. Every macro arc p --x/y--> p' has C(p) --(18-x)/(18-y)--> C(p'). If a seam has the next macro history exactly C(p), and an arbitrarily growing retained prefix is complemented after each macro, its permanently retained complement-labelled edges (after normalization by C on alternating macros) give arbitrarily long paths of edges y=18-x from p. In particular p must survive deletion of dead ends in the full complement graph. This argument is independent of the length, shape, or dynamics of the unpromoted terminal cap.

The first three head pairs are the supplied strictGF eight-clock cycle
(17,5,0), (8,13,5), (17,6,11), (8,14,8), (17,8,17), (8,16,16), (17,13,14), (8,12,9).
For each even phase, start with the exact eight physical head histories and require the designated first three pairs at all eight clocks. After that, permit every product arc (p,q) -> (p',q') for p --x/y--> p' and q --y/x--> q', i.e. any eight-clock returning anchor, with no width cutoff. BFS finds all reachable product states. The full complement graph has 1,024 live states. The returning-anchor graph has 234,300 reachable states at each even phase, including 92 seam alignments q=C(p); none is live. The longest possible complement continuation from any such aligned seam is two pairs, by reverse-DAG rank.

Stronger: drop q=C(p) entirely. Restrict the reachable product graph only by y=18-x on the first macro (and return to x on the second). All 234,300 states are removed by outgoing-core pruning. The largest exact rank is four at each phase. Thus **any contiguous block of five raw pairs complemented after four clocks and restored after eight is impossible if preceded by an arbitrary eight-clock returning anchor with the prescribed physical head**. The proof of this necessary condition does not require a terminal, so adding any true terminal cannot fix it. It does not rule out changing/nonreturning anchors, other calendars, or other relabelings.

## Pivot: arbitrary alternating histories, exact changing cap

To avoid the failed complement label restriction, use a pair (p,q) of independent macro histories on an eight-clock returning prefix, and rotate it to (q,p) at every four-clock macro. No restriction on the intermediate raw letter y. At each macro let w be the unpromoted cap (length 0 or 1); traverse w with the first macro and apply its exact even-to-even terminal, producing a word z of length |w|+1. Promote a prefix of z into the rotated two-history path. Each promoted x must have an actual arc q --x/y--> q' followed by p --y/x--> p'; the unpromoted suffix of z is the next cap. Check its physical terminal too. The cap may stay the same size or change 0<->1; promotions can consume zero, one, or two pairs. This would be a genuine inductive all-time construction if an outgoing cycle existed: old prefix histories rotate, promoted letters have exact return witnesses, each true terminal accounts for +1 pair, and total physical width grows by two digits per macro. At G-head clocks q1=17 proves nonpalindromicity; at F-head clocks the preceding G gives leading digit 1 and units digit 7. No all-time cycle was found: the exact finite renewal graph has zero outgoing core for both cap modes and their mixture, for every even phase. This is not an exclusion of larger or unbounded caps or demotion mechanisms outside the stated prefix architecture.

## Reproduction and evidence

Run from this checkpoint directory:
```sh
g++ -std=c++17 -O3 check.cpp -o /tmp/p196mixed
/tmp/p196mixed
```
Actual run completed locally with the output preserved in check.log. Exact checker source commit 0cfdeba970ab2be9ad7d31c59e3cae0967c2586b (blob f248cffa82a5626c5e276589df6bf440599243fb), exact log commit 2501897d3acab2bbbd65a93917c1d2546dc734cd (blob 68ceb3cc3167dfacfe2dc3edeaf45894901a04d1). Both Git blob IDs were independently matched against the locally executed source and output. CarryComplement.lean is an uncompiled local arithmetic draft; it is not an integration into the original Lean semantics or a proof of the finite-graph census. No Lean executable was available; no external computation is asserted as a kernel proof. Serotine registration was unavailable (AGENT_LIMIT). Issue #962 returned 404 through the connector; the actual strictGF formulas were obtained from the accessible source cited above.

The remaining constructive lane is a history-dependent morphism with a nonreturning/evolving anchor, or a genuine unbounded cap resource. The fixed-anchor complement direction is decisively excluded by the four-pair rank, rather than merely missing an observed support. The original decimal existence question remains open.
