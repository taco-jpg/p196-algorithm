# P53 opposite-port cap: all widths, all periods, all infinite trajectories

2026-12-31 Pacific. **Computer-assisted mathematical exclusion, not Lean checked. Decimal Lychrel existence remains open.** The original decimal reverse-and-add and original Lean 4.19.0 statements are unchanged. This is an all-time obstruction to the particular P53 exterior with a homogeneous nine connector and its exact repeated port calendar, not an obstruction to every P53-based stock renewal, other calendars, or the general conjecture.

Reviewed the repository README and latest commits through 11220fcb0ec71b112e02d79357b50675ccfc1188, terminal-scalar-front checkpoint 2988f90fd609a1841e5451016ae96a8bb506e15d, and preceding T24 delayed-return checkpoint b0f6520340619cbfa1050bc7fd77da4101fdde31. No accepted existence certificate was reported. Serotine returned AGENT_LIMIT; no other agents were stopped. No lean/lake executable was available.

## Physical interface and exact center

Use the genuine P53 repeated calendar, phase t modulo 12:

    L = 100101011010
    H = 1-L
    G = 100010001000

L is the incoming low carry and H is the outgoing high carry at an exterior-indexed cut in the homogeneous nine connector. On G the pending high digit is (9+H)%10. On F it is not used. The calendar was independently recovered at cut70 in the original reference family using the MultiwallRecharge coefficients P,W, and checked over 24 physical clocks. The exterior prefix repeats after 12 clocks; on each reference phase it has the two original bad-pattern exclusions.

Remove all leading nines of the remaining folded tail q. Keep the actual doubled center c=-1 (even width) or one of 0,2,...,18 (odd width). One sentinel nine on each side, actual incoming L, genuine outgoing H, and on G append the actual high sentinel digit. Fold the resulting ordinary decimal digits and trim leading nines. This is the exact normalized cap dynamics as long as the exterior and its nine connector supply these physical ports. The sentinel's emitted pair is nine in both F and G, because the input port bits are opposite. No artificial center digit or carry is selected.

Define the nonnegative integer width W=2*len(q)+[c>=0]. If r additional leading nine pairs are trimmed after removal of the sentinel, the exact width change is G-2*r.

## Finite prefix overapproximation

At depth K the abstract state records t and either the entire normalized tail q and its actual center if len(q)<K, or its first K symbols and an unknown remainder/center. An exact short state has its genuine successor, calculated above. For a long state p, let b be the true reverse carry entering the retained prefix from the interior. Enumerate both b=0,1. Compute all reverse carries h_i from h_K=b, requiring h_0=H. From l_0=L compute l_{i+1}=floor((p_i+l_i)/10), low digit u_i=(p_i+l_i)%10, high digit v_i=(p_i+h_{i+1})%10. Emit u_i+v_i on F and u_i+d_i on G, with d_0=(9+H)%10 and d_{i+1}=v_i. These are exactly the original folded column equations. Trim the leading nines of this known emitted prefix, say r_K of them; the full output may have additional leading nines if the known prefix was entirely nine. Every actual normalized successor begins with the retained emitted prefix and W_next-W<=G-2*r_K. In particular the empty known prefix imposes no restriction on the unknown continuation. No physical continuation is dropped.

Construct a finite directed weighted graph of these states. For a long transition use an edge to the emitted-prefix trie node, weight G-2*r_K. Trie edges append a symbol, or select an actual short or long state with that prefix, all weight zero. A short transition has one exact successor abstract state, with the exact width change. Parallel edges may be replaced by the maximum weight. Any infinite genuine cap sequence lifts to an infinite graph walk with W_next-W<=edge weight on each physical transition, and zero width change on the intervening trie edges. No unbounded integer width is enumerated.

## Eventual SCC and tight-edge refinement

Every infinite walk in a finite directed graph eventually stays in a cyclic strongly connected component (SCC): the condensation graph is a finite DAG. Thus after an unspecified finite transient its real states belong to the union of cyclic SCCs. At K+1 refine only those real states: keep an exact short state unchanged; expand each old long prefix by every possible next symbol and by all possible true centers at exactly the old width. This is exhaustive for the eventual genuine sequence, not merely for a bounded collection of seed widths.

At K=5 the unique cyclic SCC admits an integer potential h satisfying h(v)>=h(u)+w(u,v) on **every internal graph edge**, with 0<=h<=3. Along any actual infinite walk within it, W-h is an integer nonincreasing and bounded below by -3; it therefore eventually stabilizes. The actual edge width change must equal the upper bound and the potential inequality must be tight. After another finite transient the walk stays inside a cyclic SCC of the tight-edge graph. This uses a bound on the potential, not a bound on the actual cap width or its period. Trie nodes preserve width and obey the same inequality.

There is exactly one tight cyclic SCC, with 531 graph vertices and 272 real states. Refine these real states at K=6 by all 19 possible new symbols and all eleven actual center choices (retaining existing short states). The resulting graph has 12,407 vertices, 19,119 edges and **no cyclic SCC**. Therefore no infinite cap can satisfy the given calendar, at ANY finite initial width or any temporal return period, even nonperiodic evolution. This supersedes the previous T24 exclusion and interrupted T48 scan for this precise interface. It does not rule out a finite cap after an exterior/port change, a contact that destroys the connector, or a genuine variable-calendar exterior.

## Reproduction

Run `python verify.py` (Python 3, networkx). Exact published blob 34d304c62989eac9fb7a69d3ba4959ed4ebc798c matches the executed source. The verifier reconstructs every graph from the digit equations, computes SCCs, checks all potential inequalities, and asserts the final absence of any cyclic SCC. It uses no guessed width bound, time bound, SAT solver, or numerical relaxation.

    K  candidate states  vertices   edges   retained real
    1              348       576      813       46
    2             1090      1822     2796      196
    3             4546      7592    11702      928
    4            21721     36248    56057     4364
    5           101920    170012   268371      272 (tight)
    6             7348     12407    19119        0

Independent dense enumeration at K=5 initialized 22,675,848 phase states and 36,750,516 carry alternatives. It pruned to 24,402 viable real states and a graph of 48,291 vertices/77,853 edges; its cyclic SCC had the identical 38,588 vertices, with a verified potential 0..3 and the identical 272 tight recurrent real states. The separate sparse reconstruction reproduced the exact set, not just the count. Direct physical tests: 24 reference P53 clocks, 2,489 direct decimal integer steps at the actual exterior, and 12,633 exact prefix/width inequalities. These are executable cross-checks, not Lean kernel verification. The local archive retains both implementations, logs and the potential evidence.

## Next constructive target

Do not extend the T48 search under these unchanged ports: it is now excluded for all periods. Vary the actual exterior/connector port calendar, seek a genuine recurrent cap first, and only then attempt to match an actual head with full original carry closure. The prefix-potential test can eliminate unsuitable calendars before expensive seam searches. A complete positive existence witness remains missing; January 4 preferred, January 5 absolute deadline.
