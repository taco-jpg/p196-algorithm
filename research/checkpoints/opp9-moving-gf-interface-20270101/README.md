# Moving GF period-three interface: exact drift budget and two physical returns

2027-01-01 Pacific. Original decimal reverse-and-add. Paper argument plus executed Python finite arithmetic certificate; no Lean kernel verification and no existence proof. Read the original stack-head-budget README and recovery.py, nonneutral GF2 recharge checkpoint, neutral GF tile renewal and current main status. Recent CP151 and protected zero-doubleton commits do not establish existence. This is a moving binary-stock interface, not further local Opp9 stack learning or generic cap enumeration.

## 1. Exact relaxed front graph

At a GF-source boundary let x be the last discrepancy from a prescribed binary period-three background p, relative phase at x, one of the six rotations of (0,18,18) and (18,0,0). Write q for the actual coefficient at x, q != p[0]. All ordinary cells to its right follow the background. Restrict attention to a separated interval of at least nine cells, with its far terminal matched to the cyclic carry phases (or an unaffected guard beyond the local calculation). At a macro boundary the true physical background is updated by cyclic G followed by cyclic F, not held fixed. The clock must be genuinely GF. A relaxed local state is (p,q). The incoming ascending bit l at G, preceding high digit d at G, and incoming ascending bit L at F range over 2*10*2 possibilities independently. This relaxation includes every physical realization but does not assert that every choice can be realized by the head.

For q_i with low inlet l_i and high inlet H_i from its right,
    q_i+l_i=10*l_(i+1)+a_i
    q_i+H_i=10*h_i+b_i.
G emits a_i+b_(i-1); F emits a_i+b_i. At index x the preceding high digit is d. Since all cells strictly to the right of x are binary 0/18, both carries reset at each such cell. The G output at x+2 onward is therefore exactly cyclic. The cyclic G row has one nonnine followed by two nines, repeated; the F high carries beyond x+2 agree with the cyclic ones, while the F ascending bit must agree after passing its next nonnine. Hence no discrepancy can propagate beyond x+4 during GF. These reset arguments justify the complete finite calculation for an unbounded right stock; the 18-column periodic window in certificate.py is more than sufficient and is not a bound on possible exterior length. If the discrepancy disappears from x onward, record a retreat case rather than assign a fictitious retreat distance.

The exact finite graph has 108 states (six phases, 18 discrepant coefficients), 218 distinct nonretreat edges (s,t,k), k=x'-x >=0, and four input-port cases in which the discrepancy disappears from x onward. Define potential D(s)=-1 when p=(0,18,18) or (18,0,0), and 0 otherwise. For every nonretreat edge the arithmetic gives
    2*k-1 + D(s)-D(t) >= 0.
This is verified by the complete 4320 elementary local choices. Its zero-reduced-cost subgraph has exactly two cyclic strongly connected components, with the following directed cycles and arbitrary choices of the two nonneutral tips on each revisit:
    ((0,18,18),5 or14) -- +1 --> ((0,18,0),9)
         -- 0 --> ((0,18,18),5 or14);
    ((18,0,0),4 or13) -- +1 --> ((18,0,18),9)
         -- 0 --> ((18,0,0),4 or13).
All edges inside each component are precisely these two-direction star edges.

**All-time necessary condition (conditional on persistent separated GF body and eventually no retreats):** after n macros the actual pair count increases by at most ceil(n/2). The left-front position cannot exceed that pair count. Summing the nonnegative integer reduced costs gives
    sum R_i = 2*(x_n-x_0)-n + D(s_0)-D(s_n).
The right-hand side is bounded above by a constant depending on the initial finite width. Hence only finitely many positive reduced-cost edges occur. A path in a finite directed graph eventually stays in one recurrent SCC if all subsequent edges have zero reduced cost (the SCC condensation is acyclic). Thus every infinite nonretreat realization must ultimately follow one of the two balanced components. In particular the moving exterior absorbs exactly one cell per two GFs, equal to physical pair growth, and the final neutral stock length is constant at two-macro boundaries. There is no surplus for further losses. This conclusion is stronger than an obstruction for stationary caps alone; it allows variable and growing exterior material. It does not cover infinitely many retreats, finite contact changing the tracked stock, or non-GF clocks.

## 2. Complete stationary prefix restriction for GFGF

A second independent exact graph composes four temporal port triples (l,h,d), with d=0 for F. At a spatial column the source coefficient q runs through 0..18 (1..18 at the genuine exterior). For each clock choose H in {0,1}, require floor((q+H)/10)=h, compute the output a+d for G or a+b for F, and pass port (floor((q+l)/10), H, b on G or 0 on F). Retain only columns with final coefficient equal to initial coefficient. Start at the genuine root (0,g,g) for all four clocks. The complete reachable graph has 17 states including the root, is acyclic and has maximum path length TWO. Thus no genuine four-clock GFGF macro can have even its first three retained ordinary coefficients all unchanged. This excludes the proposed growing return P V^k tip body -> P V^(k+1) tip body at the fundamental four-clock period for any fixed nonempty inserted tile V and unbounded k. It does not exclude longer periods or nonlinear changing exterior prefixes.

## 3. Exact physical double balanced return

A targeted four-clock temporal-port reachability search enforcing q0 trajectory 17,8,17,8,17 found actual balanced-front paths. In particular the even seed family, k>=4, is
    (17,3,2,8,0,5) ++ (18,18,0)^k ++ (18).
The true decimal realization splits each q into high max(0,q-9) and low q-high; read high digits then reversed low digits. Leading digit8 and trailing9 make this a concrete positive seed. Initial stock to the right of the discrepant 5 has length 3k+1.

The actual physical clocks are GFGFGFGF. At the macro boundaries the whole exterior through the last discrepancy is:
    t0 (17,3,2,8,0,5)
    t2 (17,2,12,0,17,11,9)
    t4 (17,0,11,6,17,0,5)
    t6 (16,16,4,17,8,17,11,9)
    t8 (15,9,4,6,14,14,1,5).
The first two macros in each four-clock return follow the same balanced phase component of section 1, with tip5 -> 9 -> 5, displacements +1 then 0. The complete original stock (18,18,0)^k ++ (18) returns exactly after t4 and t8. The exterior has grown by one cell each time, so the stock is genuinely nondepleting. Center raw values at all clocks are -,18,18,-,-,18,18,-,- (dash even). The second cycle has changing head17->16->15, but all four G and four F are genuine.

For arbitrary k, the eleven-column CAP table and periodic tail in certificate.py give each entire folded row. The period at t0 is (0,18,18) at cut after 11 columns, and evolves cyclically under each clock. In the base k=4 trace the actual complete port at this cut matches the periodic port at every clock. Inserting a complete three-column period at this cut preserves the ascending and descending carry bits and the preceding high digit under G; the same three-column period of the next row is inserted, with all original other coefficients unaffected. The terminal receives identical carries because the inserted period closes its ports, and the original center update (including new ordinary pair on odd G) is unchanged. Induction in k proves the full eight-clock family identity, independent of finite testing. Each of the nine rows has an odd pair coefficient (see CAP), which is impossible in a decimal palindrome. This is finite-time safety uniformly in k, not all-time safety.

## 4. Reproduction and remaining gate

Executed python certificate.py:
    LOCAL 108 218 4 two balanced components
    STATIONARY 17 max prefix 2
    PHYSICAL 61 488 549

61 concrete decimal seeds, 488 direct original integer transitions, 549 nonpalindromic rows. Exact finite arithmetic verifies the graph and the physical port table, and the paper reset/induction arguments extend their scope as stated. Lean executable unavailable; no changed definitions, sorry/admit/native_decide, Work or Codex. Current main and public references report no accepted all-time decimal existence proof.

The double balanced return fails to provide an invariant exterior: the head15 is not an indefinitely constant GF head and the stationary four-clock prefix obstruction precludes a simple growing stationary tile. The next useful gate is actual recurrent moving-prefix renewal within the two balanced SCCs, or infinitely many genuine retreats/contact regenerations outside this theorem. No finite-only inference.
