# Affine stock transport and self-cover renewal (2027-01-01)

**OPEN. No decimal Lychrel seed. Paper argument and executed controls, not Lean verified.** Current main README blob 883cd9f73b9cb847899faca442af6a76dc0c1275, recent commits through 1fd6d468f4c10ce20fea4d19309a7c284d215a76, required free-calendar-periodic-quotient-20261231 README blob 6a3479530600c012fd178632b52cd794058515f7 and variable-cut predecessor reviewed. No accepted existence proof reported. Serotine authenticated but exposed no vacant slot; no registration attempted.

## Exact physical transport

A shape retains the folded half-word run symbols, fixed short-run lengths, variable elastic run lengths and the genuine optional even center. Unlike fixed-stock translation, independent length coordinates can merge, migrate or be born. Exact family edges from different physical trajectories can compose at shared shapes with unequal baseline lengths.

Use full symmetric coefficient row Q, units first, length n, actual carries c[0]=0,...,c[n], growth g=c[n]. At interior cut k of an elastic run a in the folded half, insert x copies of a at k and n-k. On growth commute the high insertion across Q[n-k]=a to cut n+g-k. Require a to loop the incoming carry at both cuts: floor((a+c[k])/10)=c[k], floor((a+c[n+g-k])/10)=c[n+g-k]. Both inserted digit strings then normalize with unchanged outgoing carry. The cuts are mirror aligned in the actual normalized word of length n+g, so folding inserts x copies of y=2a-9(c[k]+c[n+g-k]) at output cut k. Require that cut to be in an elastic run of y. Simultaneous source cuts are interior and in distinct runs, so moving each high cut one position does not cross another marker. Carry loops preserve all later baseline carries. The true center remains the actual baseline center; multiple insertions into one target run add their lengths.

Thus each family edge, with baseline vectors A,B and target coordinate f(i) of source i, is exact on v>=A:
    w_j = B_j + sum_{i:f(i)=j}(v_i-A_i).
An empty preimage permits resource birth. The baseline must retain a high coefficient and a coefficient outside {0,11}; insertion preserves both, so the original no-overflow/overflow palindrome criteria (lean/P196/Foundations/LychrelDigitSums.lean) give uniform safety. Nonzero end, actual overflow digit and optional even center retain decimal realization; take the first ordinary image as positive seed.

## Exact self-cover feasibility

Compose a closed shape walk with all intermediate lower guards. Its map is T(v)=Mv+b with one 1 per column of M, all other entries zero. Every guard is sum_{i in S} v_i >= d, possibly S empty. A finite integer v>=0 satisfying all guards and T(v)>=v with strict gain gives an actual all-time orbit: edges are monotone, guards upward closed, so induction gives every subsequent lap and uniform safety. Strict gain is equivalent to sum(b)>0, half the physical growth count because the initial and final shape agree.

Interpret M as a functional directed graph i->f(i). In leaf order, the maximal possible noncycle value is U_j=b_j+sum U_i over immediate predecessors. Negative U_j means infeasible. Simultaneously maximizing these values helps every lower guard and increases credit at cycle nodes. For each remaining directed cycle set w_j=b_j+sum U_i over incoming tree nodes. The constraints are v_j<=v_prev+w_j, hence require sum_cycle(w_j)>=0. Sufficiency: choose a root K and propagate equalities around the remaining nodes; the closing inequality follows from the sum. A common sufficiently large integer K meets nonnegativity and every guard involving a cyclic coordinate. Guards involving none are checked at the maximal U assignment. This is exact integer feasibility, not floating-point relaxation. The proof does not supply a physical closed walk.

## Executed evidence

Python 3: python transport.py 400 160 4

61,205 physical clocks; 57,960 admitted elastic edges (including empty-coordinate cases); 18,625 unique nonempty-coordinate edges; 14,573 source shapes; 4,052 reused source-shape occurrences; 1,902 birth edges (including empty source); 9 merger edges. All 5,809 independent decimal-integer controls passed. The sampled graph DFS found no backedge, hence no directed cycle in this sampled graph. No witness. Threshold-three run interrupted before summary; threshold two not reached. The deterministic 2,000-instance abstract affine solver control returned 359 feasible, 1,641 infeasible; all witnesses checked and infeasible outputs compared with vectors in {0,...,9}^n for n<=4, no contradiction. Finite software controls, not Lean proofs.

Exact executed and published transport.py blob d3919b89ad641b6395f8fa11de419520bb98d82f. P53 data from centered-stock-relay/P53NeutralSplitRelay.lean shape0. Current marker generator retains all runs above threshold and only the first valid destination; it does not allow virtual stocks or periodic tiles. DFS backedge basis is not exhaustive over all mixed walks if cycles exist; none in completed sampled graph. Next constructive target: choose elastic subsets and independently synthesize contact/merger edges across baseline widths, then search mixed SCC walks with exact feasibility solver. Lean/Lake unavailable locally. No unconditional existence or global exclusion.
