# Nonconstant anti-reflected internal-stock walls: exact lattice gluing

2027-01-01 UTC. PAPER PROOF and executed Python arithmetic, not Lean-verified or a decimal existence witness. Intake main 9f5687186da9b37d432df60bd1abf0070e5e8a5c; reviewed the README, original LychrelDigitSums definitions and terminal-scalar-front-20261231.md at 2988f90fd609a1841e5451016ae96a8bb506e15d. Prior scalar-wall and period-five checkpoints are dependencies. No accepted existence certificate. This pivots from already-existing affine polynomial closure to arbitrary nonconstant anti-reflection walls.

## Exact construction

Use folded pair coefficients q_i, actual directional incoming bits l_i and h_(i+1), and emitted digits u_i=(q_i+l_i) mod 10, v_i=(q_i+h_(i+1)) mod 10. Away from the exterior the original update is q'_i=u_i+v_(i-g), where g is actual overflow. A p-periodic ring A not identically nine has unique cyclic carries in both directions because any non-nine coefficient resets the bit.

Take a two-sided folded configuration q satisfying q_i+q_(K-i)=18, equal to A far left and to B_i=18-A_(K-i) far right, with a finite symmetric defect collar. Complementing coefficients and carry bits complements emitted digits, and reflection interchanges directions. Actual two-sided carry uniqueness gives u_i+v_(K-i)=9 and v_i+u_(K-i)=9. Thus q'_i+q'_(K+g-i)=18. The output backgrounds are A' and 18-A'_(K+g-i), for arbitrary nonconstant periodic rings and either clock. Restrict to rings that remain nonall-nine; otherwise explicit ports are needed.

Retain the last L left-half symbols after trimming matching periodic entries. In coordinates with K=k in {0,1}, the left defect starts at k-L and ends at k-1; total symmetric width is w=2L+1-k (zero allowed). The evaluator pads 2p+3 cells at each end, computes both ordinary carry sweeps, discards the initial p+1 outputs, and trims. One period resets the artificial starting bit; the second covers genuine defect propagation up to one period; extra cells cover G delay. A first draft with only p+3 padding failed a literal integer comparison on ring (8,14,9,9,14), F, even axis; mismatches occurred three cells beyond a six-cell defect. The corrected source below was used to rerun every reported test and search.

## Nondepleting internal stocks and actual center

Choose an even number of alternating walls A->B->A, with axes K_j congruent modulo 2p. Adjacent backgrounds match because two anti-reflections compose to a translation by a multiple of p. All axes advance by g, so alignment persists. If every collar remains bounded, choose finite initial gaps sufficient for several untouched periods forever. For each intervening stock s, exact geometry gives

    2s+w+w' = K_next-K.

For terminal stock j and physical decimal width N=2m+e,

    2j+w+e = N-1-K_last.

These are invariant. With finite exterior length H and first stock s0,

    2s0+w = K_first+1-2H.

The remaining outer reserve condition is bounded sup_t(2(H_t-H_0)-G(t)), where G(t) counts actual overflows. Neither internal nor terminal nonconstant stocks need replenish if their wall widths stay bounded. No contact is asserted outside the separated regime.

Choose actual N-1 congruent modulo 2p to a reflection axis R of the final ring A, with even central coefficient at odd width. The raw reflected periodic center gives the actual digit and carry; symmetry advances R by g, and the next central coefficient, when present, is twice the actual emitted center digit. If some u_i differs from v_(i-g) in an untouched body period each clock, the actual output is not a palindrome. A coherent physical exterior, common calendar, bounded collars and outer debt, and intrinsic safety therefore imply existence of a finite positive Lychrel seed (take the first ordinary successor). A full normalized return would discharge the infinite premises by induction. No such return or exterior was found.

## Additional exact filter

For even period p let Aalt=sum (-1)^i q_i. Summing each cyclic carry equation with alternating signs gives sum (-1)^i u_i = Aalt mod 11, and similarly for v, since the carry terms have factor 11. Therefore Aalt'=(1+(-1)^g)Aalt mod 11. One genuine overflow kills this alternating charge for every even periodic stock; it remains zero while separated. For p=2, reflection leaves the ring unchanged, so u_i=v_i and G makes both output coefficients equal. A primitive period-two internal stock collapses at the first G irrespective of the actual exterior and center. All-nine constant rings also yield constant outputs. This is not a general period-halving claim for larger p.

## Executed checks

- antiwall.py: all half-collars of widths 0,1,2 (3810 starts) for five rotations and two axis parities of the previously identified (7,10,10,7,2) body, its 20-clock FG cycle, memoized continuation with 160-clock/70-half-width guards. 411101 memo states summed across ten runs; no recurrent wall found.
- variable.py: simultaneously varies body, axis, half-collar, actual first head coefficient and unknown high cut bit. Intrinsic-safe edges only. 80000 vertices, 101536 arcs, 30320 omitted edges due to caps (width 10, state cap 80000); zero recurrent vertices in saved subgraph. This is truncated, not an all-calendar or all-width exclusion.
- verify.py: 1200 literal ordinary integer additions with 2/4/6 independently varied walls, 4834 wall updates, 550 genuine growths, 584 odd source widths. Folded suffix, actual center, gap invariants and intrinsic safety all match. Guards selected independently per test, not a coherent exterior. 49958 even-period alternating-charge checks and 4979 period-two growth collapse checks passed.

Reproduce: python verify.py; python antiwall.py; python variable.py. Local executed SHA256: antiwall.py c734b3649eb051fefdf71f51720a8d5920e3081411e4965db7aa0d18f68dacd5; variable.py 8157b2c84866e08c89c8a36f3ee44bd371d00301fc21c07dd713077ce7a14833; verify.py 808c7abeb7cf252d671643dee8b33765e17a17f2643b145edc256c6c3b62ea45. Lean/lake absent; no kernel verification or changes to original definitions.

Next target: derive a phase-coupled symbolic carry relation for bounded nonconstant anti-walls under the same actual exterior, or an analytic drift obstruction, rather than raise search caps. Decimal existence remains unresolved.
