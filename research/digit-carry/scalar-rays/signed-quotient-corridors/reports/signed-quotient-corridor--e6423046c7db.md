# All-width four-run exclusion by SCC-local refinement

2027-01-01 UTC. No decimal Lychrel witness or Lean kernel acceptance. Independent continuation of the previous whole-word run abstraction (commit 27f4757262f316ac00acbf2e474396422db1856b), after reading original signed-quotient checkpoint d0c384a524a19522b45249c5908c39fd1d463bca, scalar carry and variable-cap results, and current native research. Public literature still regards decimal existence as open. This result covers all positive seeds, not merely divisible-by-11 seeds, and imposes no prescribed clock calendar or center.

## Exact all-width result

For a true positive decimal integer N, let W be its outer-to-inner list of mirrored digit sums, excluding its actual center if odd. A run means a maximal contiguous constant block of W. **No 74 consecutive original reverse-add transitions can all have nonpalindromic outputs and have at most four runs at all 75 boundaries.** Thus any all-time palindrome-free orbit visits a folded word of at least five runs in every 75-state interval. This excludes the entire four-constant-stock recurrence class, including independent unbounded stock lengths, arbitrary changes of center and actual growth calendar. The bound 73 is a proved upper bound via a finite calculation, not asserted sharp.

## All-width arithmetic adapter and refinement proof

A_h(W,c) retains the ordered maximal run labels and lengths truncated at h, and the exact center choice (even width or odd digit 0..9). Every abstract word with a positive outer sum is realizable by a positive integer: split each sum into min(9,x) on the high side and x-min(9,x) on the low side. A one-digit word with no pairs must have positive center. For actual arithmetic expand the symmetric raw coefficient word W, doubled center if present, reverse(W); normalize from units carry zero; append actual overflow; refold the resulting digits. This is exactly original reverse-add. The code tests palindrome by comparing all normalized digits, and independently asserts the known classification (flat iff all q<=9; growth iff all q in {0,11}) on every enumerated representative.

For fixed q, the map e -> floor((q+e)/10) on binary carries is constant or identity. A constant run of length >=3 has stable outgoing carries and boundary digits. On a flat clock its folded output segment consists of a first symbol, r-2 equal interior symbols, and a last symbol. On growth the high output is displaced by one place, so its first symbol uses the preceding high output or actual leading overflow; its remaining r-1 symbols are constant. The true terminal is computed using unchanged exterior carry and last high digit. Thus replacing a run length r by min(r,h+2) preserves A_h of both input and output, including the center and the palindrome flag. Extending each saturated run changes only a constant output multiplicity already >=h; truncation commutes with merging adjacent equal segments. Palindrome classification depends on raw labels, including the true center, and actual growth, not multiplicity. This is an all-width proof of completeness of the representative enumeration, not a width bound.

Let G1 be the finite graph of all safe transitions with at most four runs at each boundary after A_1. Every original safe in-bound path projects to a path in G1. Any directed path crosses strongly connected components along the condensation DAG and never returns to a departed component. A singleton without a self-loop admits zero internal edges. For every cyclic SCC C, enumerate all A_2 arcs whose coarse endpoints are both in C. To enumerate these arcs it is enough to try lengths 1..4 at each source run of every vertex in C, by the representative theorem. This is a complete restriction: no actual internal step can be removed, and the A_1 of a representative equals the original coarse source/target. Let G2 be the disjoint union of those refined internal graphs. If G2 is acyclic, a path within C has at most w(C), the longest path length in its refined component. No cross-SCC transition is needed in G2 because it is separately counted in the condensation graph.

With w(C)=0 for acyclic singletons, define D(C)=w(C) at sinks, otherwise max(w(C), max_{C->D}(w(C)+1+D(D))). Reverse topological induction bounds every genuine in-bound path starting in C, even though the abstract calculation may overapproximate consecutive edge compatibility. Every intercomponent edge costs one and all internal edges are bounded by the refined graph. The executed condensation rank maximum is 73. Hence 74 consecutive safe in-bound edges are impossible.

## Executed finite computation

    h=1 reps=95298399 vertices=1078586 edges=1870194 cyclic_vertices=24296 cyclic_sccs=2 cyclic_edges=35044 largest_scc=24289 sizes=7:1,24289:1,
    h=2 reps=5039828 vertices=104006 edges=76132 cyclic_vertices=0 cyclic_sccs=0 cyclic_edges=0 largest_scc=0 sizes=
    fine_kahn_removed=104006 fine_vertices=104006
    coarse_scc_size=7 fine_max_internal_edges=2
    coarse_scc_size=24289 fine_max_internal_edges=19
    condensation_vertices=1054292 condensation_edges=1805638 global_max_safe_inbound_edges_upper_bound=73

Total 100,338,227 representative transitions, exact equality on keys (not probabilistic hash equality), completed without resource cap. The coarse counts agree exactly with the previous separately executed graph. The fine graph acyclicity was checked by two algorithms: SCC decomposition and independent Kahn sink-deletion; all 104,006 vertices deleted. No skipped cyclic coarse components. An independent Python audit constructed and reversed actual integers for 20,000 random four-or-fewer-run words with lengths through 80 and arbitrary centers, compared folded output and palindrome flag, and checked 40,000 representative truncations. All passed. Finite audits support the arithmetic implementation; the representative lemma is the unbounded argument.

## Constructive follow-up attempt (heuristic only)

For any concrete macro with matching capped-3 run skeleton, attach an independent nonnegative extra length to each source run of length >=3. As long as each tagged run remains at least length 3 at every phase, the carry-stability argument transports its extra length intact into one target run; multiple tags may merge but cannot split. The macro is then affine in those extra lengths, with exactly one unit coefficient per transported column, including true centers and intermediate palindrome tests. A useful sufficient certificate is a base macro return whose extra-length vector has componentwise nonnegative output increment, positive total increment, and whose varying slots and all downstream destinations remain pumpable. This would define an actual forward-invariant family with a finite base root, by repeating the same carry path. It permits length transport and changing stock order rather than requiring the observed base run lengths already nondecreasing. An exploratory implementation tracks the candidate transport map by unit perturbations and solves the componentwise inequalities on its functional graph. Any candidate would require separate full symbolic carry replay before being regarded as a proof.

The executed heuristic search from 300,000 deterministic random structured seeds (5..14 runs, mixed short and long stock lengths, all actual centers, autonomous calendar) stopped at 160 clocks, first palindrome, or >24 runs. It completed:
    seeds=300000 nonpal_clocks=5411948 palindrome_stops=5760 run_bound_escapes=294240 cap3_returns=0 max_return_period=0 candidates=0
No repeated capped-3 skeleton occurred at all, so the affine lifting solver was not exercised on a return; no claim of completeness, solver correctness, or impossibility for five or more runs. The exact four-run result is independent of this heuristic.

## Reproduce and source integrity

    g++ -O3 -std=c++17 refine.cpp -o refine
    ./refine
    python3 audit.py
    g++ -O3 -std=c++17 affine.cpp -o affine
    ./affine 300000

All three exact executed source blobs were compared with local git hash-object:
- refine.cpp: 8cd7f81062d8bf7775cbeae0761c79c52a783e32 (commit 3e5a51de6009fdbc5d449a716b9ba2aee09c902b)
- audit.py: 2db7989ff49a3bc623e057ff173cf0eb8c83e26d (commit c66faab81ed196deb73bd763b0397eb4ac2e89f8)
- affine.cpp: a63ce3706f493bf4643b4f6719fa5e96a23add7d (commit bc98b3df1268c40e8b8c524e7435f46ae2f0147f)
- refine.log SHA256 479dab1720c97e1af21a4d169ab7770294134bb69c669e9c08f8f6efceaef721, exact output above.
- affine.log SHA256 6721440357b5ddc9419aa39ecd238b2fd0efbb3002788e6f5fc79d6ba35247fe, exact output above.

The refinement completed in 18.22 seconds, max RSS 234936 KiB; the heuristic in 8.21 seconds. Lean/elan/lake unavailable; no formal replay, no accepted new theorem, no prohibited axioms or tools used. Neither this negative result nor the prior work establishes a finite Lychrel seed. Next target: genuine five-or-more-run periodic transport, preferably generated from exact recurrent whole-word languages rather than more random seeds; or a richer variable-length tile family. Avoid redoing the now-complete four-run exclusion.
