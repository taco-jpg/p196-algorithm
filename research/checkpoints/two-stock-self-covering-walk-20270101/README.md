# Independent two-stock self-covering resource walks

2027-01-01. Conditional paper argument and executed arithmetic checks, **not a decimal existence proof or a Lean-checked result**. Intake main 0d237a9eba7e0b8f5964f753d7000260e340a21a, README, original lean/P196/Foundations/LychrelDigitSums.lean, and requested terminal-scalar-front checkpoint at 2988f90fd609a1841e5451016ae96a8bb506e15d were read. No accepted witness registered. No definitions changed.

## Physical parameter-uniform edges

Take P W^k C V^l S with independent exponents k,l>=3, nonempty exterior P, separator C and tiles W,V, optional actual middle digit d. Folded coefficients are mirrored digit sums, in 0..18, first positive. Canonical digits split each q into min(9,q) and q-min(9,q); reverse-and-add is determined by the symmetric raw LSD-first coefficients q, optionally 2d, reverse(q). Carry from zero using divmod by 10 and append final carry iff one. This is genuine ordinary integer reverse-add.

At folded cut i record low incoming carry x_i, high outgoing carry z_i and, on overflow, previously emitted high digit p_i. For input q_i, require z_i=floor((q_i+y)/10); emit low digit (q_i+x_i)%10 and high digit (q_i+y)%10, update x to floor((q_i+x_i)/10), z to y, and on growth use previous high digit p_i in the folded output and update it to the current high digit. Start with low carry 0 and actual high overflow bit g; previous high digit is 1 on growth. Preserve the physical center and terminal rule: an odd source center on growth forms the last pair with the remembered high digit; an even source on growth produces the actual middle p_i. No fictitious center or carry.

Compute baseline k=l=3. If each stock's middle copy returns to the same complete carry state, inserting extra copies of either loop independently preserves the entire physical carry trace, g, fixed collar outputs, and true terminal rule. A literal unequal output pair of the baseline persists under insertion. Thus one accepted edge is parameter-uniform over the whole quadrant, not a finite sample extrapolation. Normalize by absorbing full matching periods from collars and use U W^k=(U W_without_suffix_U)^k U for partial matching suffix U. Keep exterior and separator nonempty. Each edge is exactly N(k+a,l+b) for integer offsets a,b. This works for any finite number of disjoint carry loops. The two-stock implementation checks each loop at the actual baseline, retains all baseline emissions and normalizes exactly.

Write h(T)=2*(total fixed collar length)+true parity, p=|W|, r=|V|. Every edge satisfies

    h(N)-h(T)+2(p*a+r*b)=g.

A closed walk telescopes to 2(p*A+r*B)=G. Weighted positive gain is insufficient: each individual stock must avoid depletion.

## Self-covering walk equivalence and connected flow criterion

For any finite graph of these physically certified templates and translation edges with per-coordinate finite thresholds, an infinite safe path with nonnegative reserves exists iff there is a closed walk with componentwise nonnegative total drift and positive growth. Sufficiency: choose initial reserve in each coordinate as the maximum of zero and threshold minus cumulative prior drift over the walk. Repeat; componentwise nonnegative return preserves every threshold. The first ordinary successor of a canonical realization is a finite positive seed, safe at time zero and at every later step by induction. Necessity: actual positive integers strictly increase, so digit width grows unboundedly. Take configurations just after successive growth clocks. Infinitely many use the same template. Dickson's lemma on the finite-dimensional nonnegative exponent vectors supplies two chronological visits with nondecreasing reserves; the intervening walk is self-covering and contains growth. This is exact for the given finite template system, not a claim that every Lychrel orbit admits such a description.

An exact finite-graph criterion uses nonnegative rational multiplicities f_e, balanced flow at each vertex and componentwise nonnegative sum f_e*d_e. Require positive total growth and strongly connected positive support. Any closed walk supplies its multiplicities. Conversely clear denominators, take the Euler tour of the balanced strongly connected directed multigraph, and compute the exact finite initial reserves. Several cycles with individually negative coordinates can repair each other's debt.

To decide support connectivity: within each SCC, consider the compact rational polytope of feasible flows normalized by sum f_e=1. Form the union U of edges with positive flow in any feasible point, summing witnesses to obtain simultaneous positive support (rational LP or exact vertex enumeration). If U has no growth edge, reject. If U is strongly connected, the summed flow gives the desired Euler walk. Otherwise recurse separately on the SCCs of U; every actual closed walk must lie wholly in one, and recursion strictly decreases the edge set. A feasible aggregate across disconnected support is not a closed walk. No mere positive weighted scalar resource or unconstrained LP aggregate suffices.

## Executed results

- python multistock.py test: 60,000 direct ordinary decimal integer comparisons, 59,996 accepted pumped comparisons, 54,796 odd inputs, 31,320 actual growths. Four comparisons from one unaccepted baseline. All accepted physical equalities and safety assertions passed.
- python multistock.py scout: fair breadth-first consideration of 11,446 starts, two independent stocks (including nonconstant tiles and genuine centers), 130,000 distinct vertices, 129,970 independently cross-checked accepted parameter-uniform edges, 118,554 retained edges, 30 unaccepted nodes, 11,416 omitted targets at node cap, max discovery depth 11. Exact traversal of the retained functional graph finds no cycles. No general exclusion or witness. Initial depth-first attempt was biased by its cap and is not counted as a complete search.
- python circulation.py: five exact rational vertex-enumeration controls passed (mixed debt repair; reject disconnected aggregate; connected bridges; acyclic; zero growth). Every positive example independently replayed with exact integer drift/thresholds. These are synthetic controls, NOT physical cycles. A first simplex attempt produced a candidate failing rational replay; discarded and replaced with exact vertex enumeration. The final solver is a small-graph reference implementation, not a scalable dense-SCC solver. No large physical SCC was discovered to exercise it on.

## Reproduction

Decode sources.tar.gz.b64 using base64 -d, then tar -xzf. Run the three commands above; circulation.py requires SymPy and NetworkX. The archive includes final executed sources, SHA256SUMS and logs. The SHA256SUMS file also records the separate initial-depth-first source (not included in this compact repository archive; full local package retains it). Final executed source SHA256:
- multistock.py: 5e41f98ccd4e0673abde997a49dde90614cfa72cb46ed88f32be94ab568ba74c
- circulation.py: a90fbbb910e5a9479dbcadd831365606532c1fb075cbe03c32ae63414315cc7a

Next: synthesize a branching family of compatible physical switching interfaces where distinct local cycles can repair opposite stock debts, and use support-connected circulation constraints in the synthesis rather than simply raise width/depth caps. Moving or born stocks need explicit parameter maps beyond translations. No Lean or Lake executable available. No actual Lean 4.19 command succeeded; no kernel verification, admitted theorem, custom axiom, or changed definition. All-time safety is conditional, and existence remains unresolved.
