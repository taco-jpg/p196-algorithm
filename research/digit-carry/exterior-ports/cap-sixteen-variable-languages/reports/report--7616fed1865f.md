# Variable-width exterior language for the exact alternate cap16

2026-12-31 Pacific / 2027-01-01 UTC. Status: conditional constructive criterion, independent computational checks; not a decimal Lychrel existence proof, not Lean-checked.

## Exact physical model

Use the unchanged original decimal reverse-and-add. The alternate cap from checkpoint 556df1cc7aa68b76a16454e128c57c2f3fbf4d06 has 16 phases, low port 0111100010000111, opposite high port, GFFF repeated four times, initial folded cap (10,11), raw center 0. Its sixteen literal transitions were independently checked. The cap lacks a coefficient >9 at phases 1,2,13, so the head must supply one then. A nonempty nine connector supplies the second original bad-pattern exclusion at every phase.

Let w be the finite exterior head normalized by deleting trailing nines. For one phase, propagate low carries from 0 to L, high carries from 1-L to the genuine overflow g. On F pair the two emitted digit lists at matching positions. On G pair each low digit with the previous high digit, starting with the true leading carry 1, and append the seam coefficient (9+L)%10 + last high digit. With sufficient connector reserve the remaining stock is homogeneous nine followed by the independent exact cap successor. Normalize by deleting r trailing nines. Head-width drift is exactly g-r. Empty head with G becomes (10). The real center is the cap's actual center; no independent center convention is imposed.

## Conditional all-time criterion without periodic exterior

Let F be the exact partial 16-clock head map, defined when every port, overflow, canonicality and safety guard passes. It need not return to the same word or length. Suppose H is a nonempty language of finite normalized heads, closed under F, and p:H->R is bounded below with

    |F(w)| - |w| <= 2 + p(w) - p(F(w))

for every w in H. Then decimal Lychrel existence follows. Four genuine overflows add exactly two folded pairs over a macro, and the cap returns unchanged. Connector gain is exactly 2+|w|-|F(w)|. Telescoping gives the lower bound k_j >= k_0-p(w_0)+inf p on connector length at macro boundaries. Within a macro the head can advance by at most four positions, and the cap has at most three pairs (initially two), so an additional reserve of six nines leaves a nonempty connector throughout. Choose a sufficiently large finite starting reserve. The same argument covers any finite outer-prefix guard by increasing the reserve. Induction establishes actual original-clock safety and the true center, with no periodic exterior or width bound. Every folded row used has positive leading coefficient and can be realized by splitting pair sums into two digits 0..9; take the first successor if needed to ensure time-zero nonpalindromicity. In particular p=0 suffices if each macro trims at least two nines overall (head gain = 4-total trims).

A nonempty closed H meeting these hypotheses is still missing.

## Exact regular-language preimages

Read normalized head words stock-outward. The NFA fixes high input 1-L and low outgoing L at the stock cut. For each pair coefficient q, guess incoming low carry x and require floor((q+x)/10) equals the previous outward low bit; propagate high carry deterministically. F emits low+high digit. G emits the seam coefficient, then previous low digit plus current high digit, and at acceptance emits final low digit+1. Suppress leading nines in output, optionally count removed symbols capped at a specified trim threshold, and run an arbitrary target DFA on the normalized output. Accept only if exterior low input is 0, high output is g, source is normalized and canonical, and the phase high-coefficient guard holds. Empty source is tested separately. Determinization and minimization compute the exact preimage, with no width bound. This permits iterative greatest-fixed-point search and a macro trim-budget constraint, not just fixed-period exterior synthesis.

Executed 72,000 random target-DFA comparisons of this preimage against direct finite-head arithmetic. An independent outside-in implementation tracks the DFA state before and after the trailing nine run and enforces an outer prefix guard; 28,800 random comparisons passed. Explicit computational state caps were hit before a complete lap: unguarded preimage at phase 8 (30,000 raw states, prior phase 12,641 minimized), guarded depth-five preimage at phase 9 (50,000 raw states, prior phase 4,828 minimized). Neither emptiness nor closure follows.

## All-time outer prefix restriction

At depth k, construct the finite directed graph of (phase mod 4, exterior prefix of k folded sums), including both possible actual high carry bits entering at the cut. Low carries start at zero, high carries are computed from the chosen cut bit; only transitions with the genuine prescribed overflow and exact output prefix are included. Every infinite GFFF trajectory eventually remains in a cyclic SCC at each fixed depth, because width grows unboundedly. To refine to depth k+1, extend only the cyclic depth-k prefixes; the restriction is eventual, not a claim about all initial clocks.

Executed cyclic state counts at depths 1..8: 4,11,62,161,332,795,2011,7879. The first coefficient is forced to 10,1,2,5 in phases 0..3. The second coefficient domains are [4,5,13,14], [5,6], [11,13], [2,6,7], respectively. Thus any eventual GFFF head with a surviving nine connector has normalized width at least two. A finite head shorter than the chosen guard depth is tested by padding its outer prefix with stock nines.

Reproduction of the exact outer recurrence (Python 3 + networkx):

```python
import networkx as nx
S={(t,(x,)) for t in range(4) for x in range(1,19)}
def nxt(t,q,b):
    g=int(t==0);lo=[];l=0
    for x in q:
        l,d=divmod(x+l,10);lo.append(d)
    hi=[];h=b
    for x in q[::-1]:
        h,d=divmod(x+h,10);hi.append(d)
    if h!=g:return None
    hi=hi[::-1]
    return tuple(u+v for u,v in zip(lo,[1]+hi if g else hi))
for k in range(1,9):
    if k>1:S={(t,q+(x,)) for t,q in S for x in range(19)}
    D=nx.DiGraph();D.add_nodes_from(S)
    for t,q in S:
        for b in (0,1):
            z=nxt(t,q,b);w=((t+1)%4,z)
            if z is not None and w in S:D.add_edge((t,q),w)
    C=[c for c in nx.strongly_connected_components(D)
       if len(c)>1 or any(D.has_edge(a,a) for a in c)]
    S=set().union(*C)
    print(k,len(S))
```

## Independent reverse-column test

For T=16*m fixed, start at the physical neutral stock cut (L,1-L,(9+1-L)%10 on G, zero shifted digit on F). Enumerate all predecessor spatial columns by the exact temporally cyclic coefficient and carry equations. A valid outer boundary has low input zero, genuine high overflow, shifted leading digit g and positive first coefficients at all phases. Any finite T-periodic normalized head can be padded with stock nines to its maximum width across the period. Therefore exhausting this backward graph rules out all widths at that T.

At T=16, backward BFS exhausted 244,877 cut states and 244,877 emitted edges, with no valid exterior boundary. This independently confirms the earlier forward all-width same-period exclusion; safety flags were not imposed. T=32 and T=48 reached a 400,000-state cap, after 15,374 and 1 expanded states respectively, not exclusions. A block-endpoint relation experiment found all 19x19 ordered endpoint pairs across the T=16 reverse basin, so naive monotone endpoint factorization does not establish a longer-period exclusion.

## Physical verification and next target

Executed direct canonical integer reverse-add checks: 26,180 head/cap decompositions and next-palindrome exclusions, 157,218 exterior-prefix equations, sixteen literal cap transitions and sixteen true-center parity toggles. The normalized head scout (128,462 input trials; 5,657,871 traversed steps) found no cycle; resource-limited paths are unknown. A seam-side suffix graph still had 81,876 recurrent abstract states at depth six; it includes positive abstract drift cycles, not a passing language or drift certificate.

The complete local reproduction bundle contains both exact DFA preimage implementations, prefix and suffix refinements, backward C++ column enumerator, direct integer checks, literal prefix sets and execution logs. Bundle SHA256: 31a0e65734435df42f3d20df52be5f33a554671717704433751718333e623a98 (p196_variable_head_language_20261231.zip, delivered with this checkpoint's report). Serotine registration returned AGENT_LIMIT; no Lean executable was available. No existence claim, no all-period exterior exclusion, no kernel verification. Next target: compressed simultaneous carry-product preimage with the actual two-removal stock budget, or another exact cap/calendar under this variable-width closure criterion.
