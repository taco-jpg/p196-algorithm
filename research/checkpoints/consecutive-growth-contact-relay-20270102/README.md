# Consecutive-growth contact relay (2027-01-02 UTC)

Status: exact all-rank spatial construction and eight-clock nonpalindromic relay, not a temporal invariant or an existence proof. Original reverse10, step, orbit, IsLychrel, DecimalLychrelExistence unchanged. Read main affine-run-existence-20261231/README.md (blob 66ad84aefb47ecf4e51fba825def85b58aa57e96), odd-contact-ancestry-calendar-20270102/README.md (blob f48028558f68745fe73ca63d505872834ec8f2a3), original lean/P196/Foundations/LychrelDigitSums.lean definitions and lean/lean-toolchain (v4.19.0). Recent commits sampled through 6c26425ed4d015fbd311b0fa85885e43427ae96c (unequal-age A/B repeated-tile component edge); no repository-wide novelty claim.

## Result

For every j>=0 there is an actual positive odd-width integer N_j of width 81+84j with eight successive physical clocks GGFFFFGF, all nine states nonpalindromic, terminating at X_r = 904 9^(2r) 508, r=39+42j. Furthermore N_j is divisible by 11 exactly when j=6 mod 11, giving the late-compatible subfamily r=291+462k. This resolves the surviving consecutive-growth calendar for a broadened relay architecture: it does NOT give the previous exact centered-stock-two source after the initial G, nor prove that N_j occurs in any orbit after a positive time. In this certificate the extra center pair after the first G is (8,8), not (9,9).

## Explicit physical construction

Let P, C, T be the arrays in audit.js; their lengths are 28,42,12 respectively. The folded input word is P C^j T with true center digit 4. Realize each raw pair q by left min(9,q) and right max(0,q-9), in reflected order. The first pair is 9,0, so the seed has its claimed canonical width and is nonpalindromic.

The first seven clocks are GGFFFFG. For each stage encode a carry state as 20*l+10*h+z, with low incoming l, high outgoing h and pending high digit z (zero for F). Start with 11 for G, 0 for F. At a raw pair q select H in {0,1} with floor((q+H)/10)=h. The physical low digit is d=(q+l) mod 10 and high digit e=(q+H) mod 10. The new state is 20*floor((q+l)/10)+10*H+(e if G else 0). The emitted pair is (e,d) for F and (z,d) for G. Feeding the emitted sum to the next stage is exact for corresponding outside-in pair positions until the first center.

The audit constructs a path with initial vector (11,11,0,0,0,0,11), after P vector U=(4,22,20,10,10,10,26), after C again U, and after T vector V=(8,32,10,20,30,20,7). P emits the initial [8,10,4] followed by 25 nines; C and T each emit only nines. Since the exact entire carry vector returns to U, the path concatenates for every natural j, including j=0. No width sampling is needed for this implication.

Center flush: starting odd, the first G at V has l=h=0 and z=8. True input center 4 produces digit 8, so its extra pair is 16. Feed that 16 through stages 1..6; this emits a nine and reaches (8,37,10,20,30,10,13). The second G is even->odd, with equal meeting carries and pending true center 7. The four F clocks transform the true centers 7->4->9->9->8, with actual carry equality across each center digit. The last G sees center 8, l=0,h=1,z=3, emits extra pair 3+6=9. Thus the final folded output of the seven-clock prefix is exactly [8,10,4,9^r; even] where r=39+42j. In the final F, the symmetric column sequence from low to high is 8,10,4,9^(2r),4,10,8. It emits 8,0,5,9^(2r),4,0,9 and no overflow; the actual integer is X_r.

Safety: the common prefix path P gives first unequal digit-pair indices 0,0,2,1,1,0,0 on the seven successive outputs; these indices are strictly within P and so unchanged by loop count. The chosen input has first pair unequal; X_r has leading 9 and trailing 8. All nine states are therefore nonpalindromic for all j. The width calendar has exactly three growth clocks; final width is 84+84j.

Divisibility: since the input width is odd and P,C,T all have even length, its residue modulo 11 is alt(P)+j*alt(C)+alt(T)+4, where alt denotes alternating raw pair sum starting with plus. These constants are 19 and 17 respectively after including the center. Hence residue is 19+17j mod 11, zero iff j=6 mod 11. This is only a necessary late-orbit compatibility check, not a proof of actual late ancestry.

## Verification

audit.js (commit 8c20fbb4640d53b39bca32546504b8eea4cb5b7b) executed with Node 22.16.0. Exact prefix/loop/suffix and all physical center checks passed, plus 81 independent original integer controls j=0..80, 648 integer transitions checking literal width calendar, all first mismatch indices, exact prefinal folded word, modulo 11 and final X_r. The run returned U, V, the join vector above, center sequence [7,4,9,9,8], rank 39+42j, late-compatible rank 291+462k. The unrestricted part is the carry path concatenation argument, not the finite integer controls.

The broader inverse calendar had a successful center at 37 streamed nines; the prior bounded negative diagnostic missed the staggered extra pair from the first odd-to-even G. Here the flush is explicit. The narrower previous stock-two condition remains unresolved; no claim that its surviving calendar is admitted or excluded.

## Decisive remaining obligation

Find a forward bridge from a family X_r to an N_{j'} (or to a compatible physical folded coalescent representative), with total affine rank gain and safety on every reachable contact regime. For the divisible-11 sector use j'=6 mod 11. The new construction is a spatial loop, not a temporal return. The broad inverse calendar no longer obstructs this approach by itself, but exact packet matching and true-center contact renewal remain necessary.

No local lean/lake executable was available. No Lean kernel proof is claimed, no sorry/admit/native_decide or definition changes. Serotine was not used to avoid displacing agents. DecimalLychrelExistence remains unproved.
