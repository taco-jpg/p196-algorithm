# Period-three body / fixed-clock exterior search (2026-12-31)

**Status: computational research checkpoint, no decimal Lychrel proof, no new Lean acceptance.**

The original task was to construct any finite positive ordinary decimal Lychrel seed. This search uses the original folded physical transducer, not an alternative reverse-add operation. Source: [Definitions.lean](../../../lean/P196/FoldedCarryTransducer/Definitions.lean), namespace Agent107.FoldedTransducer. The existing verified body/center construction Recovery962P53Chiral3Center (Git blob 4072b899501e5cc247eeab5e4ad8f4da42806a40; [constructive interface](../constructive-interface/README.md)) motivated a direct exterior search. The body catalogue below additionally explores distinct pure period-three bodies.

## Exact construction target and enumeration argument

At a spatial cut fix a clock bit g and write the port as (l,h,z), where l is the low incoming carry, h the high outgoing carry and z the previous high digit on growth (otherwise -1). For the right port (u,v,w) and coefficient q in 0..18, the literal original transition is equivalent to

- u = floor((q+l)/10), A = (q+l) mod 10;
- h = floor((q+v)/10), B = (q+v) mod 10;
- on a flat clock, the next-row coefficient is A+B and w=-1;
- on a growth clock, it is A+z and w=B.

The forward enumerator loops over q and v; the inverse enumerator loops over q and l and, on growth, z in 0..9. These lists are exact by direct substitution. The initial port is (0,g,1 if g=1 else -1). At the first spatial column the coefficient must be positive at every time phase. The started=false root is distinguished from an ordinary later port with the same fields.

A T-periodic fixed-width exterior is precisely a spatial path from the true initial port vector to the specified body port vector. At each edge the emitted coefficient at phase t must equal the input coefficient at phase t+1, including phase T-1 -> 0. The temporal DP enumerates every such cycle: fix the root coefficient, compute possible suffix starts backwards from the required closing coefficient, and recursively follow all feasible local transitions. Rotating the temporal enumeration only changes the root index, not the set of cyclic paths. Thus a complete empty forward or backward frontier excludes every finite exterior width in this particular domain. A capped or interrupted frontier is UNKNOWN.

For a pure spatial body, the circular low and high carries are uniquely determined when some symbol differs from 9 (that symbol resets the corresponding carry). The catalogue examines all 19^3 initial triples; at each phase it keeps only bodies containing a coefficient above 9 and one outside {0,11}, a sufficient ordinary next-palindrome exclusion. The real center is either absent (low=high) or an even coefficient c in 0..18 with floor((c+l)/10)=h. On growth from an absent center the next center is 2z; on growth from an odd-width word its extra folded pair is (c+l) mod 10 + z and the next center is absent. This extra pair must match the next periodic body symbol at the actual cut, then the cut advances one spatial position. On a flat step the present center becomes 2*((c+l) mod 10). The catalogue checks exact return of the center and cut after the full time period; no independently guessed center is admitted.

A compatible exterior would allow a genuine growing repeated body with all-time safety, but no such matching exterior was found.

## Completed calculations

| Clock | Full body/center period | Exterior period | Result |
| --- | ---: | ---: | --- |
| GFFF | 24 | 12 | Both chiral classes: backward closure 438 each; head absent. Uniform18 closure 1. |
| GFFF | 24 | 24 | Both chiral classes: backward closure 63,948 each; head absent. Uniform18 closure 1. |
| GFF | 18 | 18 | Forward closure 129, all seven candidate body ports absent. |
| GF | 24 | 24 | Four pure-body candidates. Forward search interrupted after layer 2 (204,800 visited); UNKNOWN. |

GFFF: 43 safe temporally returning triples, seven true-center bodies: (3,3,18), (0,15,15), their spatial rotations, and (18,18,18). Rotations of either chiral body port are exact temporal rotations by four clocks, preserving the head vector and clock. The backwards layer counts are [8,48,143,138,98,2,0] at T=12 and [64,2304,20735,21252,19012,580,0] at T=24. These counts include new vertices only; add the root for total size. T12 chiral closure SHA256 6cbef1d0b30cf63028b5c581815d8825a178451f81c4d40abd95c0fa03e84835; complementary ee41e60621578b437e04e32d8fdf4f94f19dba7b77428ffcfeca943686a930de. T24 chiral e2a58e8ba6bb094c228981ee899d20362214e58b23e996f19908915ba1fe303e; complementary 74929a8e69b1f4ddce8c47ba26d6131a026542af9be600f62669592c5dfe432a.

GFF: seven safe returning triples, all seven admit true-center cycles: rotations of (0,17,17), (6,16,16), and uniform18. Forward layer counts [128,1,0], total 129 ordinary port vectors (root excluded). The exact positive head does not recur in the closure. SHA256 8ac51ead1223fb27d5de4524ac1519f089a92a2b87ca5c1995eed91c5db8a351. Independent preliminary backward search for (0,17,17) exceeded a 500,000-state budget; the completed forward graph supersedes that unknown, not the other way around.

GF: 52 safe returning triples, four pure-center bodies: rotations of (8,8,14) and uniform18. The T6 backward closure for the nonuniform body has 915 vectors, head absent, but this does not exclude T24. The open temporal block rank lift fails: its union relation has a nontrivial SCC. The analogous T12-to-multiples rank lift for the GFFF chiral body also fails. Do not extrapolate either finite-period exclusion to arbitrary multiples.

## Replay

Run the exact Python source in this folder:

```sh
python3 p196_periodic_body_search.py 1000 12
python3 p196_periodic_body_search.py 1000 24
python3 p196_periodic_body_search.py 100 18
```

All three commands completed locally; source blob 01c4263f0e79c7a1f391b62e812bb39aa055bc14 was read back from commit 5a1c2b1ab6f87cf9be67815dc8e624907dda265d and matches the local replay source. Digests above encode each sorted port vector as bytes (l,h,z+1) in temporal order and concatenate. The GF command is a resource-limited exploratory search, not an accepted all-width exclusion. Preliminary RLE scout over 10,000 randomized structured coefficient words found no monotone run-length signature return; this is merely a finite exploratory negative and provides no general obstruction.

## Qualifications and next target

Fixed periodic exterior cuts, pure three-column bodies, self-protection at every phase, and specified temporal clocks are deliberate search restrictions. Moving interfaces, other spatial periods, extra nonperiodic central collars, arbitrary temporal multiples, and general safe reverse covers are not excluded. No proof of existence, nonexistence, or the 196 orbit is asserted. The new calculations are not Lean-kernel checked; local Lean 4.19.0 was unavailable. No source file is added to the active Lean tree.

A direct positive next target is the GF T24 matching problem, with exact compact bidirectional port search, or a genuinely growing nonperiodic exterior-to-body interface if fixed-width cuts fail. On any hit retain every temporal coefficient, actual first-column positivity, exact center and last-to-first closure; assemble it through the original Walk/Terminal bridge and check the all-time endpoint in Lean 4.19.0 with only standard axioms. No bounded simulation constitutes an existence witness.
