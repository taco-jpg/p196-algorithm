# Composed exact strip search — continuation checkpoint

Status: **conditional all-time construction, no positive witness found.** No Lean kernel check was available in this session. The original decimal reverse-and-add operation and repository Lean definitions are unchanged.

## New constructive method

The exterior is a path in the full reachable period-eight carry graph with GFGFGFGF clock and head folded coefficient 17,8,17,8,17,8,17,8. It is not required to be a fixed spatial ring. At phase zero a cap state comprises a reachable recurrent exterior port, K actual mirrored-digit sums in 0..18, and the actual center (absent or digit 0..9). An exact eight-clock edge advances the exterior cut by two pairs, according to physical length growth. It preserves K and the parity, and must satisfy all terminal equations at every time.

Any directed cycle in this macro graph is sufficient to construct a finite positive decimal seed: choose a finite root path to the starting exterior port, append the cap, realize each pair sum q by high digit min(9,q) and low digit q-min(9,q), and insert the actual center if present. Concatenation of physical transitions ensures the ordinary reverse-and-add result at each clock. Every lap appends the same verified spatial path to the exterior, returning the cap and phase. Induction applies for arbitrarily many laps. The phase-zero head sum is odd (17); each growth step has leading 1 and units 7, and each flat step returns the odd outer sum. Thus all times, including zero, are nonpalindromic. This is an ordinary mathematical sufficiency argument, not a Lean theorem or evidence that a cycle exists.

## Faster enumeration

long_strip.cpp enumerates entire T-clock physical strips, for T in {8,16,24,32}, D=T/4 and K>=D. Instead of enumerating all 19^K caps, it generates local columns constrained by both carries and the lag on growth clocks. Enumerate all D-edge spatial continuations within the recurrent SCC. Once a column is exposed, its phase coefficients and port bits must exactly match that exterior. At the original inner boundary, enumerate actual parity/center choices and propagate the newly born true-center tail through all T clocks. Backward feasibility caching prunes impossible suffixes. Extract macro source and destination IDs as ((v*11+c+1)*19^K + q), c=-1 for absent center, q the base-19 cap code, outermost coefficient least significant.

An original eight-clock cycle is also a cycle in the T=16 relation (take two laps if necessary). Direct long strips therefore remain a positive certificate search, rather than a DFA state lower bound.

## Exact observed computations

All three reachable cyclic exterior components: 1,104, 20, 20 vertices, total 1,144. Rooted graph: 244,769 vertices, 263,568 labeled edges.

| T | K | SCC coverage | distinct complete macro edges | edges with target also a source | states surviving sink elimination |
|---:|---:|---|---:|---:|---:|
| 8 | 0 | all | 12 | not measured | 0 |
| 8 | 1 | all | 218 | not measured | 0 |
| 8 | 2 | all | 3,652 | 16 | 0 |
| 8 | 3 | all | 68,134 | 734 | 0 |
| 8 | 4 | all | 1,295,916 | 11,916 | 0 |
| 16 | 4 | all | 12,358 | 0 | 0 |
| 8 | 5 | both 20-vertex SCCs | 933,962 | 10,278 | 0 |

The 8-clock edge counts at K=2,3 agree with a separate exhaustive forward macro enumeration. At K=4 the entire 16-clock edge set is identical to the exact relational square of the independently generated 8-clock edge set, not just the same count. At K=5 for both small SCCs the two independent strip implementations produce byte-identical edge files. Width five for the large SCC is incomplete: the T=16 test over initial vertices 0..24 found 9,582 edges, not a complete result or an exclusion for that SCC. A separate fixed-ring symbolic QF_BV trial produced some UNSAT results without proof objects and several timeouts; no SAT witness. Timeout is not UNSAT.

## Reproduce

Compile on a little-endian x86-64 machine with g++:

```sh
g++ -std=c++17 -O3 free_exterior_center.cpp -o forward
g++ -std=c++17 -O3 long_strip.cpp -o strip
g++ -std=c++17 -O3 sparse_cycle.cpp -o prune
./forward 3
for i in 0 1 2 3; do
  ./strip 8 4 $((286*i)) $((286*(i+1))) edges8-4-$i.bin
  ./strip 16 4 $((286*i)) $((286*(i+1))) edges16-4-$i.bin
done
./prune edges8-4-*.bin
./prune edges16-4-*.bin
./strip 8 5 1104 1144 edges8-5-small.bin
./prune edges8-5-small.bin
```

Each edge file is a sequence of pairs of uint64 IDs. The sparse checker uses uint32 indices, so do not use it on inputs of 2^32 or more edges without widening its indices. Enumeration can require substantial memory. A positive cycle would still require trace extraction, independent literal decimal replay, and an original-checker Lean 4.19 proof with the existing physical bridge. Do not treat the negative computations as a general impossibility theorem.

## Next unresolved constructive target

The sharp limitation is finite-cap renewal, not exterior existence. For the large SCC, generate a macro relation with multiple clocks in one strip and avoid retaining terminal-cache entries for impossible final ports. A broader approach is an exact adaptive center-cut return with varying collar width but a conserved finite set of physical port states. A positive, repeatable return remains the objective.

Serotine registration was blocked by AGENT_LIMIT. Local Lean/lake were unavailable. No new kernel-verified result, no decimal Lychrel witness and no branch creation.
