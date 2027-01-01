# T72/J24 physically coupled inverse-strip synthesis

**Status: computational checkpoint only; no witness, no 72-step return, no new Lean proof, no nonexistence result.** 2026-12-31 Pacific.

Recovered both authorized Library archives, rather than inferring their contents from conversation summaries. SHA256 of carry-only source: `574009c5d2a7d565d8835eee8fc492fb594be9537e417c2e1eede4930b69181f`; original SMT: `0c0f3b38dd4a53a484f141413ed563f46f79b2bb4f9b61733f8c1f6f095b5eb2`. Source audit at main `06836bf6b95490f4a3c055195b0b93f998dd1693` and inverse checkpoint `43d1a6a624755a487907ae55534b1386d95746fd` found identical Definitions, ProtectedFrames and Bridge blob identities. Historical endpoint verification is documented at `9d74a17303f094e88d4192e3f1a50b989facff65`; the current renamed paths could not be resolved directly at that historical commit.

## Actual synthesis

Frozen source and target: B + U^8 + J + V^k + [10,10] + reverse(V)^k + reverse(B + U^8 + J), k=32 and 38 respectively. Shared J has 24 coefficients at folded indices 199..222. Raw lengths 640 to 676; physical growth g(t)=1-t%2. All 72 transitions, carries and true centers remain in the original CSP.

Two-step inverse filter: 160 states, 3,040 edges, 4 initial and 18 accepting states after scanning the protected target prefix and suffix. Exact count 6375108189490457390504885 J words. At most 236 nonempty subsets per layer; trimmed/minimized layered DFA has at most 162 viable classes and 3,282 states in total including terminal. Two different SMT encodings on the shared v0..v23 variables were tested, then a physical carry-linked encoding on all 25 actual cuts was tested. No SAT result.

The stronger three-stage filter is FGF at phases 69,70,71. Each state is (2*a69+b69,10*(2*a70+b70)+h70,2*a71+b71). There are 640 states and 12,160 edges. Protected frames are enforced on all three predecessors outside J; the final-column predicate enforces both odd centers and the final equal carry. Initial and accepting sets are the same 16 states. Count independently reproduced: 1449111835848906178285917 / 19^24 = approximately 2.9581179090956265e-7. 32 full physical trajectory controls passed, including true center. Original integer/carry/center validation also passed 250 random checks and 864 full-trajectory checks. No trajectory was a return.

For each of the 25 cuts, intersect the NFA state set with the domains of its seven actual carry/digit variables in the full CSP. Scan forward through allowed J letters, then backward from suffix acceptance. A J value or carry component is retained only if it occurs on a complete supported path. Any actual full return induces such a path, so this cannot discard a return. Alternate regular-language support propagation and original local GAC. Junction-only branching is complete if exhausted; any assigned junction is replayed by exact raw normalization/pairing before being reported. The three-stage root excludes zero from J[0] and J[23] (all other root junction domains 0..18). These are necessary restrictions, not a sufficient condition.

## Results

| Complete shared-J search | Observed outcome |
|---|---|
| DFA bitvector, 90s | UNKNOWN (92.14s wall) |
| DFA Boolean, 90s | UNKNOWN (92.74s wall) |
| Actual carry-linked DFA Boolean, 75s | UNKNOWN (76.78s wall) |
| DFA + GAC DFS, 60s | TIMEOUT, 5022 nodes, 47966 conflicts, 0 leaves |
| Actual two-stage NFA + GAC DFS, 60s | TIMEOUT, 5683 nodes, 54281 conflicts, 0 leaves |
| Actual three-stage NFA + GAC DFS, 45s | TIMEOUT, 4223 nodes, 31205 conflicts, 0 leaves |

Z3 4.13.3.0. Recovered base model: 12,035 unresolved variables and 12,320 active constraints. The strongest coupled solver source and three-stage generator are included here; the full 47-file reproduction bundle supplied separately contains both original models, all generated SMT files, other solver variants, exact logs, manifests and independent replay/Lean-candidate generator. Bundle SHA256: `39d09a8a35fac782cdb0e6ab3b9903a8ee3cc9945e76485f5fe7c66fdc5532a5`.

## Reproduce strongest search

From this directory:

```sh
cp nfa3_probe.cpp original.cpp  # generator reads only the identical B/U/V arrays
python3 three_stage.py
g++ -std=c++17 -O3 nfa3_probe.cpp -o /tmp/t72nfa3
/tmp/t72nfa3 nfa3.txt 45
```

Do not compile with NDEBUG: the exploratory source uses assertions. For a candidate, independently verify original integer reverse-add, exact target, canonical lengths and palindrome safety. Then invoke the existing conditional `V3FiniteReturnBridge.finite_return_lychrel` or `V3NumericalReturn.numeric_return_lychrel` using a kernel-checked return; neither theorem supplies the missing witness itself. Lean 4.19 executable was unavailable in the local run. Serotine registration was blocked by AGENT_LIMIT. No new Lean verification or workspace post was made.

Next viable improvement: couple four or more actual predecessor stages without determinizing their potentially huge subset graphs, or learn conflicts from incompatible actual cut assignments. Preserve the full shared endpoint; no conclusion follows from any recorded timeout.
