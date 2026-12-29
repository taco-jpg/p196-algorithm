# A fourth-column test for stationary returns

**Source checkpoint. All three modules are pending verification. No theorem is claimed here.** This packet is outside the main build and registry. The decimal 196 question remains unresolved.

The target uses the actual first-228 predicate and the same original Fields at every time. Fix s,n,K, require K+4 < length(Q 0), origin(s+j)+2 ≤ K and column K+3 at its absolute uniform value for all 0 ≤ j ≤ n+1. At phase (s+t) mod 6 = 1 let z be column K+1 and v be column K−1. The proposed test excludes z = 12 for 5 ≤ t and t+14 ≤ n, and constrains z to 4, 8 or 14 if it repeats six times later for 5 ≤ t and t+16 ≤ n.

The proposed proof uses the actual fourth update as well as the quotient in the projection. The first edge into z = 12 is expected to constrain v to 9 or 10. The next odd edge should leave v in {0,1,9}. Passing the even emitted digit then leaves ID 44409, whose odd successor 62445 would need v ≥ 18 for the next edge. The proposed port bound at 62445 is 17. A separate series of six implications propagates z ∈ {2,6,12} to {4,12,14}.

## Cross-phase test

The [symbolic construction](https://github.com/taco-jpg/p196-algorithm/issues/505#issuecomment-8172488519) realizes every string of four letters in the free-boundary relation. The [pending combined source](pending/StationaryNoTwelveWithSignal.lean.txt) tests whether actual fourth-column evolution blocks letter (8,17,12,5,15,11) even without a return. Specifically, it targets an implication from column K+2 = 8 at phase one to column K+2 = 16 two rows later, with the same 5/14 margins as the proposed z = 12 obstruction. The combined source is a replacement for the draft StationaryNoTwelve module in a prospective run. It is not an independent import.

## Dependencies and verification plan

The 137-state restriction and the accepted one-column improvement are [0d3d072e](https://github.com/taco-jpg/p196-algorithm/tree/0d3d072e2517c7107a83c89361edece43b12dba7/research/checkpoints/stationary-physical-refinement) and [f8c82167](https://github.com/taco-jpg/p196-algorithm/tree/f8c821672a1a445ba70f47a3d68ac027fb89e3a9/research/checkpoints/stationary-physical-refinement). Reuse their accepted imports, including StationaryFourthFinite.mem_ports, without rebuilding them. All code under evidence has a terminal .txt for inactive storage. Copy each selected body to src/<module>.lean and run python3 gate.py <module> <attempt> in a fresh workspace with lib and evidence directories and the shared toolchain and provider layout in gate.py. Module order is StationaryPort, StationaryNoTwelve, StationarySixReturn. No verification outcome follows merely from the presence of source bytes.
