# Exact GF-pair cyclic separator obstruction (2027-01-02)

Status: paper proof with executed exact integer certificate, not Lean-checked, not an existence certificate. Continues bridge_support.md and moving_center.md.

**Result.** Every fixed-coordinate period-40 strict-GF exterior that joins the mandatory three-column prefix to the specified length-ten moving-center tile needs at least TEN free bridge columns. This holds for all initial stock lengths of the stated family. The earlier lower bound was seven. All 120 new offset cases at depths 7,8,9 are refuted, not just selected numerical trajectories.

## GF-pair compression

For each spatial column and macro phase k mod 20, keep a single paired record X=(e,o), where e=(q,a,b,u,v) is the complete record at the even G phase, and o=(p,c,d,w,x) at the following odd F phase. Each component record is from the 76 valid records of bridge_support.md. Define
    L(X)=(a,v,c,x,p-q+10u-v),
    R(X)=(u,b,w,d,q-10v+u),
    U(X)=q,
    D(X)=2p+c+d-10(w+x).
The equality R(X_outer)=L(X_inner) is EXACTLY equivalent to both adjacent carry matches in each phase and the original G update on the inner column. The first four coordinates give u_outer=a_inner and b_outer=v_inner at both phases; the fifth rearranges the exact G identity q_inner,next=q_inner-10u_inner+v_inner+q_outer-10v_outer+u_outer. The next macro in the same spatial column must satisfy D(X)=U(X_next), exactly the F update. Thus the combined local equations are a finite rectangular cyclic constraint system of paired records, not independent per-phase approximations. There are 5776 paired records, and 160 common horizontal signatures. Head constraints fix q=17,p=8 and the true outer carries at each phase; known prefix and tile ports are imposed exactly, with all ten spatial tile offsets and four exterior phase offsets.

## Exact full-cycle support

For every column, each currently allowed paired record at phase k labels a directed edge from U to D, on 19 coefficient states. A valid temporal column is a 20-edge closed path, with phase 19 returning to phase 0. For every start q0, propagate the forward reachable sets through the 20 edge layers. If q0 is in the final set, propagate backwards from {q0}, retaining all edge labels whose source is forward reachable and whose target is backward reachable. The union across all q0 contains precisely the paired records participating in some full allowed closed temporal path. This follows by concatenating the witnessing forward prefix, selected edge, and backward suffix; the converse is immediate. Each horizontal projection is exact too: intersect paired domains with matching L/R signature classes. Iterating these projections is sound because every global assignment supplies a witness for each individual projection, and consequently survives every deletion. An empty domain refutes any global assignment. The whole-column projection retains the cyclic phase correlation, unlike the preceding single-clock support procedure.

The physical center is still deliberately relaxed beyond the tile interface: any actual completed renewal in this specified family satisfies the projected constraints. Thus the refutations imply the stated all-stock lower bound. The relaxation surviving is NOT a global satisfying assignment. Calendar: T=40, G=20, 2G-T=0. If a genuine physical realization exists, the fixed head already implies safety at these phases: the even raw exterior sum 17 is odd, excluding a palindrome; the next numeral has outer digits 1 and 7 because the G phase has carry 1 and units input 0. The original even/odd carries are retained, but no actual full seed or center-to-exterior renewal is claimed here.

## Executed certificate

python gf_pair_cycle.py 7 10

    paired records 5776; horizontal signature groups 160
    depth 7:  0/40 survive; maximum processed constraints 574
    depth 8:  0/40 survive; maximum processed constraints 677
    depth 9:  0/40 survive; maximum processed constraints 808
    depth 10: 40/40 survive; maximum remaining total domain cardinality 82633

Depth 6 was also rerun: 0/40 survive, maximum 389 processed constraints. Depths 0..6 were already excluded by bridge_support.py. Together the certificates exclude all 400 combinations of depth 0..9, ten tile offsets, and four exterior phases. The new projection is not a finite orbit bound. It neither excludes all bridge depths nor proves existence at depth 10. The next useful refinement is joint two-column cyclic separators retaining horizontal coupling throughout a closed path, rather than simply increasing the depth of the original uncorrelated procedure.

Lean 4.19.0 executable unavailable in this run; no kernel receipt. GFPairCycle.lean.txt is only a generic algebraic source draft, not a proof of the enumeration. The root README on main explicitly still reports no accepted decimal existence certificate. Serotine registration rejected with AGENT_LIMIT.
