# Asymmetric multilayer overlap: exact debt and actual arbitrary-rank doubling (2027-01-01)

**Status: paper derivation and exact integer replays; latest nonuniform rank-barrier algebra independently Lean/kernel checked. Physical/rank proofs remain paper-only; not an all-time renewal, not Lychrel existence.** Independent agent #1122. Original operation is Lychrel196.step in lean/P196/Foundations/LychrelDigitSums.lean; all decimal reversals use the actual leading width, dropping leading zeros. No modified dynamics.

## General signed-packet transfer

Let N=sum a_i 10^p_i, with strictly increasing nonnegative positions, signed nonzero integer a_i, positive top coefficient. Start borrow b_0=0. For each nonterminal packet write v_i=a_i-b_i and choose an integer r_i>=1 with -10^r_i <= v_i < 10^r_i, strictly smaller than gap g_i=p_(i+1)-p_i. Then b_(i+1)=[v_i<0] is its exact outgoing borrow; the normalized g_i-digit block is v_i+b_(i+1)10^g_i. The top adjusted v=a_last-b_last is nonnegative. Set r_last=digits(v) for v>0, or 0 if v=0. The actual width W=p_last+r_last follows from the top adjusted value; if v=0, the previous negative block has a nonempty high-nine guard by the strict gap assumption. With rev_r padded digit reversal (rev_0(0)=0), the signed reflected coefficient is
    C_i=rev_(r_i)(v_i mod 10^r_i)+b_(i+1)-b_i*10^r_i,
where the terminal outgoing borrow is zero. Then
    rev(N)=sum C_i*10^(W-p_i-r_i).
Proof: reverse the r_i low digits of each normalized block. The g_i-r_i high digits are all 0 or all 9 according to the outgoing borrow, contributing b_(i+1)*(10^(W-p_i-r_i)-10^(W-p_(i+1))). Collect the latter negative endpoint with the next reflected packet. Initial low zeros contribute zero; the top zero-width convention cancels the endpoint correctly. This identity handles arbitrary independent amplitudes and exact terminal collapse. Coincident reflected/source lanes may be summed as signed integers before reblocking; no approximation of carry.

## Global multi-contact interval law

Let N=sum_j B_j*(10^ell_j-1)*10^p_j with k>=1, p_1>=0, ell_j>r>=1, 1<=B_j<=10^r, g_j=p_(j+1)-p_j-ell_j>=0. Assume B_k-1>=10^(r-1) and B_j<=B_(j+1)*10^g_j. Put H=p_k+ell_k, C=10^r and B_j*=C-rev_r(B_j-1). For j<k define
    u_j=floor((B_j-1)/10^g_j),
    K_j=sum_(i=1)^(r-1) c_(j,i)*10^(r-1-i),
where c_(j,i) is the carry into digit i (units index 0) when adding u_j and B_(j+1)-1-u_j. The latter is nonnegative by the amplitude condition; c_0=c_r=0.
Then the true width is H+r and
    rev(N)=sum_j B_j* (10^ell_j-1)*10^(H-p_j-ell_j)
            -99 sum_(j<k) K_j*10^(H-p_(j+1)).
In particular g_j>=r gives K_j=0; multiple genuine overlaps have independent structured debts, not a shared scalar correction.

Proof: merge the internal endpoint pair at p_j+ell_j into a_j=B_j-B_(j+1)*10^g_j<=0. Start with -B_1, end with +B_k. All internal incoming/outgoing borrows are 1, including a_j=0 because its adjusted value is -1. Each middle block uses guard r+g_j, strictly smaller than its following gap g_j+ell_(j+1). The first guard is r and the last adjusted amplitude B_k-1 gives exact width H+r. The first reflected coefficient is B_1*, last is -B_k*. The middle reflected coefficient at exponent H-p_(j+1) is -rev_(r+g_j)(B_(j+1)*10^g_j-B_j), by the all-negative borrow formula. Write B_j-1=u_j*10^g_j+w, 0<=w<10^g_j. Then
    B_(j+1)*10^g_j-B_j
       =(B_(j+1)-1-u_j)*10^g_j+(10^g_j-1-w).
Padded reflection gives the difference from the naive middle coefficient B_(j+1)* - B_j* 10^g_j as
    E=rev_r(B_(j+1)-1)-rev_r(B_(j+1)-1-u_j)-rev_r(u_j).
For an r-digit addition x+y=z with no final overflow, z_i=x_i+y_i+c_i-10c_(i+1), so reversing the positional sum gives E=-99 sum_(i=1)^(r-1)c_i 10^(r-1-i). Summing the exact middle differences proves the stated identity. No disjoint-digit assumption at the gap is used.

## Actual arbitrary-rank doubling with nonzero contact debts

For EVERY integer m>=3 let Q=10^m, r=m+1, d=10^(m-1)+10, A=Q+2, B=A+d. Use six intervals, length 3m each:
    (p_j/m,B_j) = (0,Q), (3,Q+1), (9,Q), (12,Q+1), (17,A), (22,B).
Define N_m by the interval sum. This is a positive finite actual numeral of width 26m+1. Gaps are 0,3m,0,2m,2m. The two zero-gap contacts are genuine: their carry tapes are K=(Q-1)/9, all m carry bits equal to one (adding Q-1 and 1 in r=m+1 digits). All other debts vanish. Thus the exact debt is
    D=11(Q-1)*(Q^22+Q^13).
Here Q+1 divides Q^22+Q^13, so Q^2-1 divides D.

N_m is divisible by Q-1 but not by Q^2-1. Indeed, modulo Q+1, (Q^3-1)/(Q-1)=Q^2+Q+1=1 and Q=-1. The two copied contact groups cancel in N_m/(Q-1) as their positions differ by 9m, leaving B-A=d, with 0<d<Q+1.

The naive reflected sum has the same sign per interval modulo Q+1, because H/m-ell_j/m=25-3=22 is even. Again the two copied contact groups cancel. Both A-1=Q+1 and B-1=Q+1+d are padded palindromes of width r, so A+A*=B+B*=10Q+1. Therefore (N_m+naive_reverse)/(Q-1)=0 modulo Q+1. Subtract D:
    (Q^2-1) | Lychrel196.step(N_m).
This is rank doubling through actual contact, NOT a retained modulus initially or an approximation. The construction also allows increasing each interval length by an even multiple of m and each reset gap by an even multiple of m, preserving the residue proof and the debts.

Safety: N_m cannot be palindromic because otherwise step(N_m)=2N_m, whose quotient by Q-1 is nonzero modulo the odd Q+1 (since 0<d<Q+1). The first negative block is -Q and its nine plateau includes position m+1. The last merged negative block has width guard r+2m=3m+1 and begins at 20m; its nine plateau includes position 25m-1. These positions reflect exactly under true W-1=26m. Their sum is 18. The original carry characterization (DecimalCarry.no_overflow_palindrome_has_no_carries and DecimalCarry.overflow_palindrome_digit_sums in the foundational file) excludes a palindromic next state in both possible growth branches. Thus both source and actual target are nonpalindromic for every m>=3.

## Exact obstruction and next research target

The above is a single parameterized rank-gain map, not a return. N_(2m) has width 52m+1; step(N_m) has width at most 26m+2. Direct doubling into this same family is impossible. A genuine renewal must recover the high-rank factor in a different geometry, and subsequently replenish stock with sufficient actual width growth. No fixed-depth coefficient grid is proposed.

In the separated negative-contact branch, the debt cannot in general be absorbed into changes of amplitudes on the same mirrored interval geometry. Under strict guard-band uniqueness of the difference packet representation, changes delta_j would satisfy delta_1=delta_k=0 and delta_j-10^g_j delta_(j+1)=-99K_(mirror gap), with K>=0. From delta_1=0 this forces every successive delta>=0 and any nonzero debt makes delta_k>0. Thus a nonzero debt requires a real reblocking, sign/borrow role switch, or alias with different geometry. This is a scoped obstruction only, not an exclusion of all reembeddings.

A symbolic lane engine was also run from this explicit family, grouping all monomials by exponent i*m+offset and combining actual signed reflection coefficients per lane. For each time it calculates a sufficient strict guard threshold on m, with actual top width and exact reflection. No positive affine m-shift repeat was found through time 999; the guard reached 611 and width 26m+415. This is not an all-time negative result and does not establish an orbit for any single fixed m beyond its own guard. It specifically rules out the hoped-for observed immediate affine self-return, not variable-rank role-switches.

Next exact obligation: construct a renewal across differing signed geometries by coordinating debt tapes modulo a larger repunit and showing actual same-next digit sums equal, then recover enough physical width for the next rank increase. Must include true terminal and no palindrome at every intervening clock; no density argument.

## Verification and limitations

Standalone verify.py tests 20,000 arbitrary signed-packet exact reversals including 1,309 collapsed top packets, 2,000 independent separated interval reversals, 15,000 nonuniform overlap reversals, and original rank doubling for m=3..100 (98 cases), all with exact Python integers and literal decimal reversal. All passed. The universal claims above follow from the algebra, not from these replays. Lean 4.19.0 is specified by the repository; no Lean binary or network is available in the current execution container, so no new Lean-checked theorem or axiom receipt is claimed. Nothing is added to the accepted Lean graph.

P196 remains open.

## Latest owned checkpoint: temporal cap saturation (2027-01-01)

[temporal_cap_certificate.md](temporal_cap_certificate.md), [executable certificate](temporal_cap_certificate.py), [uncompiled Lean finite core](TemporalCap.lean.txt). Follows [calendar_renewal.md](calendar_renewal.md). Exact saturated period-eight temporal profile graph has 22,699 vertices and 24,142 edges, no closed four-edge walk. This excludes fixed-coordinate eight-clock cap renewal into the prior spatial-four tile at arbitrary cap length. Two reachable asymmetric period-20 cycles with 38-column caps give a distinct constructive seam direction. A literal 80-clock physical macro with exact insertion guards excludes all bare reflected joins of either tile at any phase, even center or absent center, for every k>=12 periods. No all-time physical renewal, no Lean kernel receipt. Next: a nontrivial moving central seam or different-width coalescence/variable-calendar switch; do not repeat the bare join.


## Latest owned checkpoint: coprime branching packets (2027-01-01)

[rank_neutral_loops.md](rank_neutral_loops.md), [executed certificate](rank_neutral_loops.py), [source-only Lean draft](RankNeutralLoops.lean.txt). The reachable temporal-eight profile 935 supports coprime 48- and 61-column closed walks at a common complete carry port. All eight phase charges are multiples of nine; concatenations repeated r times after choosing total length 1 mod r are exactly rank-neutral modulo 10^r-1 in both directions, at every phase, with actual rank-neutral digit splits and distinct same-next representatives. The physical guarded insertion theorem works for arbitrary finite stock and rank, with a concrete eight-clock reference, all retained and inserted carries and real terminal verified in 198 actual states. It preserves rank, not gains it. General seam-free obstruction: both true reflection axes at t=0,8 force a spatial four-periodic row and profiles, excluded by the completed graph. Head 17/8 also precludes unequal-width same-next escape; different folded orderings do not coalesce. No actual renewal of a finite seam or all-time certificate. The next owned direction is a nonstationary moving central interface, not more stationary cycles or rank-neutral stock alone. Lean 4.19 unavailable; Serotine AGENT_LIMIT.


## Latest owned checkpoint: traveling true-center tile (2027-01-01)

[moving_center.md](moving_center.md), [executable exact certificate](moving_center.py). The three-column strict-GF prefix automaton has 6498 initial states, 61 live states, 81 live edges and a unique forced 4-macro cycle (17,5,0)->(17,6,11)->(17,8,17)->(17,13,14). Every infinite actual strict-GF path enters it within eight macros once width>=6. Any fixed-coordinate temporal return must therefore have period a multiple of eight; strict GF is automatically safe by the true outer digit pairs 1/7 and 9/8. A separate exact center-outward graph (308 roots, 1954 profiles, 2470 edges) gives a literal one-column true-center cap and a length-10 moving-coordinate closed tile, with center coefficients 10,2 at the odd phases. Its fixed-coordinate period is 40 and its genuine physical gain is 20 digits. All phase charges and two distinct same-next digit splits are divisible by lcm(99,99999); explicit repetition makes arbitrary-rank-neutral stock. 123 actual diagnostic states verify the center projection and true carries. **Missing:** a 40-phase finite fixed-coordinate exterior with the exact traveling-tile edge and outer terminal. Such a cap would give an inductive all-time original-decimal construction; none found yet. Lean unavailable; Serotine AGENT_LIMIT. Do not substitute a fixed-eight-clock cap or the excluded period20 cap, or assert existence from the center alone.


## Latest owned checkpoint: inverse phase factorization and long-period bridge (2027-01-01)

[inverse_period_bridge.md](inverse_period_bridge.md), [executed standalone certificate](inverse_period_bridge.js). Exact open-port outward extension under any even temporal GF period factors into independent odd/even pairs, each with at most four choices; each even coefficient is forced and each odd input bit is fixed by parity. For the length-10 moving-center tile, all ten shifts have exactly 2^18 possible first outward profiles (open boundary only). Both first and second outward G-phase coefficient domains exclude every proper divisor of 40 clocks, with all four residue-class intersections empty for period eight. Thus neither a direct period-eight cap nor one separated by a single intermediate column can match this traveling tile. The forced three-column period-eight exterior requires at least two genuinely long-period intervening columns. This is a structural local obstruction, not an all-depth impossibility or existence theorem. Next pursue symbolic outward constraint propagation for long-period bridges, not repeated stock or short-cap adjustment. JS and Python exact checks passed; no Lean receipt; Serotine AGENT_LIMIT.


## Latest owned checkpoint: cyclic bridge support exclusion (2027-01-01)

[Proof and scope](bridge_support.md), [executed exact certificate](bridge_support.py), [uncompiled generic Lean support lemma](BridgeSupport.lean.txt). The exact 40-clock cyclic finite-domain system excludes all 280 combinations of 0..6 free bridge columns, 10 tile offsets, and 4 mandatory prefix offsets. Any fixed-coordinate period-40 exterior matching the moving-center tile requires at least seven additional columns beyond the forced three-column prefix. All 40 cases at depth seven survive local support propagation only, NOT a satisfying assignment. The time wraparound and reflected carry constraints are enforced; the true inward center is relaxed beyond the known tile, so exclusions transfer to every actual completion in this family at all stock sizes. No full physical return, no existence proof, no Lean kernel receipt. Next target: retain cyclic phase correlations in separators instead of deeper uncorrelated support propagation.


## Latest owned checkpoint: GF-pair cyclic separators (2027-01-02)

[Paper proof](gf_pair_cycle.md), [executed exact certificate](gf_pair_cycle.py), [uncompiled local algebra lemma](GFPairCycle.lean.txt). Two consecutive phases form a paired record with exact five-coordinate horizontal signatures and vertical coefficient endpoints; equality of signatures enforces both reflected carry directions and the full G identity. Full cyclic temporal path support on 19 coefficient states preserves all 20 GF macro correlations inside each column. The new exact projection refutes all 120 depth-7..9 offset cases, giving a minimum of TEN free bridge columns beyond the mandatory prefix for this specific 40-clock moving-center renewal, at arbitrary stock. All 40 depth-ten cases survive the projection only; no satisfying assignment or physical return is established. Next: joint two-column cyclic separator propagation rather than repeating uncorrelated local support. No Lean kernel receipt; Serotine AGENT_LIMIT; P196 open.


## Latest owned checkpoint: short-stock classification and arbitrary-depth rigidity (2027-01-02)

[Paper proof](short_stock_catalog.md), [exact catalogue checker](short_stock_catalog.py), [uncompiled local arithmetic draft](ShortStockCatalog.lean.txt). Pivot after [joint two-column cyclic bridge obstruction](joint_gf_cycle.md), which excludes the specified period-40 tile at depths 0..12. All center-reachable closed walks of lengths 2,4,6 (including repeated vertices) were classified modulo cyclic rotation: 4,4,18; the length-six inventory contains 4 constants, 10 primitive length-three and 4 primitive length-six classes. Nonconstant four-clock moving-center stock cannot use an 8- or 16-clock fixed-coordinate macro, and the complete 24-clock inventory supplies fourteen alternative stocks, including a length-three walk beginning at an actual center root, with 12-digit genuine conditional width replenishment. Two constant stocks (all 0 and all 18) are excluded at every exterior depth by a two-layer port rigidity induction, even without a temporal return of the exterior under strict GF. The alternating 6/12 constant profiles are not excluded. A matching finite exterior remains missing; no all-time existence certificate, no Lean kernel receipt, Serotine AGENT_LIMIT. Next: prioritize root-on-cycle 24-clock candidates or the two remaining constant stocks rather than merely incrementing the period-40 depth bound.


## Latest owned checkpoint: all four constant stocks excluded (2027-01-02)

[Paper proof](constant_stock_barrier.md), [executed local checker](constant_stock_barrier.py), [uncompiled Lean draft](ConstantStockBarrier.lean.txt). The remaining alternating 6/12 and 12/6 constant moving stocks (IDs 100,207) induce exact 16-pair spatial invariants with G coefficient sets {6,15} and {3,12}. Every outward G extension preserves the coefficient set; the actual next G coefficient filters the F record back into the invariant. This propagates across arbitrary finite exterior depth without requiring temporal periodicity, and contradicts mandatory head 17. Together with the previous 0/18 result, all four constant stocks are excluded. Scope: strict GF with a permanently constant fixed paired column, not a moving interface with no such column. The fourteen nonconstant period-24 candidates remain undecided. No accepted renewal or existence certificate; no Lean receipt; Serotine AGENT_LIMIT. Next: preserve nonconstant joint phase correlations or investigate variable-calendar traveling profiles, not constant stock.


## Latest owned checkpoint: exact inverse-width separation at the rank multiplication edge (2027-01-02)

[Paper proof](inverse_width.md), [executed exact decoder](inverse_width.py), [uncompiled local arithmetic draft](InverseWidth.lean.txt). Pivot from the constant-stock barrier to signed-contact coalescence. For either possible predecessor width L=W or W-1 of an actual target, inward carries are uniquely decoded by 10u+v=d_j-d_i+10b+a, with binary u,v; the center/terminal tests give exact sufficiency. All same-width coalescence is identical folded word with alternate digit splits. For the arbitrary-rank multiplication family, even with arbitrary permissible stock/gap increases, the actual rank-gain edge is F and the smaller-width inverse fails at exterior pair m-2 (RHS=2). Thus every actual predecessor of this target has the original width and folded word; no different-width same-next reset can bypass physical width at this edge. Exact complete predecessor spectra compared through target 19999 and 234 rank-gain/stock cases replayed. This does not exclude later aliases or altered endpoint guards, nor the fourteen nonconstant period-24 stocks. No all-time renewal or Lean kernel receipt; Serotine AGENT_LIMIT. P196 remains open. Next distinct route: change both endpoint guards while retaining rank/debt identity, or use a later actual state for coalescence rather than re-splitting this edge.


## Latest owned checkpoint: constructive cross-width arbitrary rank gain (2027-01-02)

[All-parameter paper proof](cross_width_rank.md), [executed exact Python checker](cross_width_rank.py), [uncompiled local Lean draft](CrossWidthRank.lean.txt). The prior inverse-width separation was specific to the old signed-contact exterior. A signed carry coalescence cycle of length seven, with exact two- and three-column padding loops, now yields genuine finite **unequal-width** sources for every m>=3 and proper divisor d of m, both divisible by 10^d-1 but not 10^m-1, with identical actual next target divisible by 10^m-1. The width difference is exactly one; the signed center/terminal is exact. Both sources, the target and its next actual state are nonpalindromic (ordinary exterior sums 1/11, target leading/low patterns 12208/12198 outside-in, and a reflected sum 16 in the target). All 60 rank pairs through m=24 replayed; m=2 gives gain only on the long side. True two-clock calendars FF and GF satisfy 2G-T=-2 and 0 respectively. This is an actual new coalescent rank edge with changed endpoint guards, not temporal closure: target units 1 is necessary for mixed-width coalescence, and its next units 2 precludes immediate repetition. Next investigate the actual multi-clock return of the new periodic-block geometry rather than re-splitting its sources or counting spatial repeats as time. No all-time certificate, Lean kernel receipt, or private workspace seat (AGENT_LIMIT); P196 open.


## Latest owned checkpoint: exact six-clock rank collapse (2027-01-02)

[All-parameter block proof](cross_width_rank_collapse.md), [executed checker](cross_width_rank_collapse.py), [uncompiled local Lean draft](CrossWidthRankCollapse.lean.txt). For the previous cross-width coalescence family P=C B^b A^a, every m>=3 coprime to block length l>=9 and every repeat count divisible by 9m has exact physical widths W,W,W,W,W+1,W+1,W+2 and original calendar FFFGFG. All seven states are nonpalindromic. The first six targets retain rank m; at the sixth transition the exact moving-boundary correction gives 10*M6=99 mod (10^m-1), hence gcd(M6,10^m-1)=9 for odd m and 99 for even m. This destroys every inherited divisor rank >=3 regardless of stock enlargement or choice of same-next predecessor. The algebra is universal; 53 coprime rank/block pairs independently replayed. No monotone retained-rank renewal of this family through these clocks; not an all-time exclusion, and later rank regain remains possible. Next distinct target: design signed coalescence loops with compensating reflected boundary correction, or explicitly regenerate rank after loss, not merely lengthening repeated stock. No Lean kernel receipt (Lean unavailable), Serotine AGENT_LIMIT, P196 OPEN.


## Latest owned checkpoint: arbitrary nonuniform signed-loop rank barrier (2027-01-02)

[Universal paper identity](nonuniform_rank_barrier.md), [executed exact checker](nonuniform_rank_barrier.py), [independently checked Lean algebra](NonuniformRankBarrier.lean.txt). Allow ANY finite concatenation P of C,A,B signed loops, no periodicity or uniform placement, with at least one C for all seven actual states safe. Exact block-local multiplication carry tapes give M4=X+E-1, M5=11X, M6=22X-99(D-E/10) with E=10^W and pal X. A new local charge identity telescopes to 10000 M6=-28746149 M0+17758239 M1-889890 M4+989879 E-890879. If rank m>=3 divides M0,M1,M4,M5, then m divides W and 10 M6=99 modulo 10^m-1. This excludes compensating the six-clock rank defect by ANY nonuniform rearrangement of these three signed loop species, not only repeated stocks. Actual FFFGFG, both unequal-width source paths safe, exact center and terminal. 1202 exact replay cases passed. Pivot to new signed-loop species violating the local charge relation or actual rank loss/regain, not more C/A/B placement balancing. Original local Lean runtime unavailable; Serotine AGENT_LIMIT. Independent arithmetic verification now passes strict Lean 4.19.0 and official `lean4checker` on exact blob `f932b9d31d33625601b248ed552d3105d9424321`. Its three endpoints prove oriented numeric charges, algebraic concatenation, and the six-clock identity conditional on the physical equations. Decimal realization and rank implication remain paper proofs; no existence certificate.
