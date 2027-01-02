# Last-consumption calendar restriction for large immediate centered-nine renewal (2027-01-02)

Status: unrestricted paper reduction with finite exact local carry-graph certificate and independently executed literal integer controls; no all-time Lychrel seed, no new Lean kernel run. Read current main affine-run-existence-20261231/README.md (blob 66ad84aefb47ecf4e51fba825def85b58aa57e96), centered-nine-master-debt-contact-20270102/README.md (19a0802d3939cc01fe3033342fd18502a76b8cef), centered-nine-contact-safety-20270102/README.md, contact-immediate-rebirth-20270102/README.md, centered-nine-immediate-return-obstruction-20270102/README.md, mixed-contact-two-growth-relay-20270102/README.md (f5ca4b1747f901c5274a7a53e882730c88b3705e), and original lean/P196/Foundations/LychrelDigitSums.lean (8a865176625283648a8a20dd2411ed77670eb0a2). Reviewed current commit messages through cf0c9968a1440031963736d5630442ea3ab04c3a, including phase splice/persistent-core and true-center short-stock work. Public web search did not locate the repository; connector read succeeded. Repository-wide novelty is not claimed.

## Theorem 1: restrict the actual terminal calendar of an epoch

Start from any physical positive decimal numeral with a nonempty maximal centered-nine stock of length at least two and nonempty equal-width exterior caps. Follow its exact master cap orbit until first stock exhaustion W. Suppose step(W) has a centered-nine stock of length at least 28. Then the tail of the SAME old epoch, including the immediately reborn output, must have one of two genuine calendars:

    G F G [F or G]
    B F F F G [F or G]

Here G is an actual width growth; B is a flat borrowing clock consuming two old nines; every intermediate F is a flat nonborrowing clock consuming zero old nines. The final clock in brackets is outside the old epoch and produces the new stock. In the first case the residual stock at the beginning of this tail is two, and in the second case it is three. No earlier all-time behavior is assumed.

Proof: by the exact immediate-rebirth theorem only growing exact exhaustion can have an immediate new stock; the precontact numeral N therefore has true center 9 and residual stock exactly one. Write r for the maximal trailing raw-nine run in the true even folded row of W. The new stock is 2r or 2r-1, requiring r>=14. Since the original stock was at least two, there was a final strictly positive consumption before reaching stock one. By the master table it was either a G from stock two, or a B from stock three. After this final consumption there are j flat nonborrow clocks, then the final contact G. Five consecutive flat clocks are impossible (positive exterior raw q grows to at least 2q on every flat). Thus j<=4 for first mode G and j<=3 for first mode B.

We now give exact center-out local equations for the whole terminal calendar, without bounding rank. At a growth cut s=(l,h,z), l is the required outgoing low carry from the next outward column, h is the incoming high carry, z the pending low digit. For raw q in 0..18 and chosen next outward low carry a in {0,1}, require floor((q+a)/10)=l. The next output folded label and cut are

    w=z+(q+h) mod 10
    s'=(a,floor((q+h)/10),(q+a) mod 10).

At a flat cut (l,h) the corresponding output and cut are

    w=(q+a) mod 10 + (q+h) mod 10
    s'=(a,floor((q+h)/10))

with the same requirement. These are literal mirrored decimal column carries. A growth from two centered nines to one has two center columns 18, emitting low 8+a and high 9, so its initial cut is (a,1,8+a). Growth from one centered nine to stock-free contact has exactly the same initial cut, since the single column18 emits 8+a with high outgoing carry1. In the B mode the three old nine columns emit 8,9,9, with the actual center9 and added innermost folded label17. After this added label the first flat cut is (0,1). Every nonborrow flat preserving residual stock one starts at (1,1), because its central 18 must emit9 with carry1 in and out. Thus these are the actual centers, not fictitious padded centers.

Compose the first cut (growth or B), j flat cuts, and last growth cut into a product state. Each edge chooses a raw q in 0..18, propagates it through all cuts and retains the edge iff the final emitted folded label is 9. For B, first propagate the forced label17 through the j flats and last growth, requiring a 9; then start the product state with first cut (0,1). Every genuine consecutive central 9 run yields a path in this graph, with the following small boundary correction: in G mode at most two final labels are extra outer pairs created by the two growths; in B mode the first label is the forced added inner pair and at most one outer label is extra. Omitting exterior boundary constraints at this stage only enlarges the path set.

Exact finite enumeration, audit.py at commit 237d8f73c345f6a51d792ef56afe1d556f11c6a8:

    first mode  j    reachable states    longest ordinary path
    G           0          7                 1
    G           1        314                 cycle
    G           2        141                11
    G           3         50                 4
    G           4         35                 4
    B           0          0                 no initial 9
    B           1          0                 no initial 9
    B           2          0                 no initial 9
    B           3        832                 cycle
    B           4       3036                 cycle (calendar impossible)

Each finite longest path is computed by exact acyclic graph recursion over every reachable cut; no rank limit is used. For the acyclic G cases r is at most the displayed depth plus two, hence at most 13. In the B cases j<=2 a central raw9 is impossible even at the first forced pair; j=4 would require five consecutive F. Therefore r>=14 requires exactly G,j=1 or B,j=3. This proves the restriction. It does not say either surviving calendar necessarily produces a new stock.

## Theorem 2: classify the 28 proposed replacement birth caps under a genuine preceding stock epoch

For the previous replacement families write

    Y(i,k,r) = (i+2)(i+k-9)k 9^(2r) (k+1)(i+k-9)(i+1)
    1<=i<=7, 0<=k<=8, i+k>=9, r odd.

All parenthesized expressions are single decimal digits. For r>=15, such an immediate birth from an epoch started with stock at least two must have the preceding last-consumption calendar from Theorem 1. Since the leading digit of Y is at least3, its last edge is F. Inverting the flat carry equations from the true exterior (low incoming/high outgoing both zero), its contact predecessor W must have folded row [i+1,i+k+1,k,9^r]. Indeed the first three emitted pairs force successive inside cuts (0,1),(1,0),(0,0), and every remaining 9/9 pair forces q=9 and cut00. This is unique.

The final physical boundary must now be imposed, rather than merely finding a central cycle. If the first mode is G, the original cap width is m=r+1: the first r regular labels are 9, then one ordinary column emits k, then the first growth's extra exterior label 1+z propagates through the flats and final growth to emit i+k+1. The first growth cut at its boundary has l=0,h=1. Every flat finishes at (0,0). The final growth cut must be exactly (0,1,i), emitting the last exterior pair 1+i. The last regular source q is positive. In B mode the original cap width is again m=r+1: the initial forced label17 gives the first 9, r-1 regular columns give the remaining 9s, two regular columns emit k and i+k+1, and the last growth's exterior label is i+1. The first flat and all middle flats must finish at (0,0), the growth at (0,1,i), and the final regular source q is positive. In both modes the innermost original cap q cannot be18 by maximality.

These tests exhaust the physical center and exterior constraints. The exact reachable cut enumeration (all lengths, not bounded rank scanning) gives the following sets of (i,k):

    G F G F: (2,8),(4,5),(4,6),(4,8),(5,4),
             (6,6),(6,7),(6,8),
             (7,2),(7,3),(7,4),(7,5),(7,6).
    B F F F G F: (6,3),(6,4),(6,5),(6,6),(6,7),(6,8),
                 (7,2),(7,3),(7,4),(7,5),(7,6),(7,7),(7,8).

Their union has 18 of the previous 28 caps. In particular ten are excluded from large-rank immediate return following ANY genuine preceding centered-nine epoch started with at least two stock digits, not merely the original fixed starting cap. In addition, both surviving calendars are realizable for arbitrarily large odd r for every respective listed cap: expand the graph by parity of regular-label path length, restrict the first q as above, and remove all vertices with no incoming edge iteratively in the reachable graph. The remaining states are exactly those reachable from a reachable cycle; repeating that cycle supplies arbitrarily long paths of the required parity. All 314 and 832 reachable parity states respectively survive, and the exterior tests admit exactly the respective listed caps. This provides spatially unbounded genuine last-consumption relays starting at actual stock two or three. For any accepted path choose its recorded physical raw q at every column and realize with left digit min(q,9), right q-min(q,9), and central literal 99 or 999. All cuts match, including positive leading digit and true maximal old stock. Safety after this source through W follows from the earlier epoch safety theorem; the reborn Y has unequal first and last digit, so is safe as well. No assertion is made that every sufficiently large odd r is accepted.

This is a forward terminal-calendar restriction on a genuine stock epoch and a physically closed finite relay construction, not a DFA lower bound, sampled ancestry extension, or a proof of temporal renewal.

## Executed controls and remaining obligation

Executed the identical audit.py source locally with Python, including exhaustive finite product-state traversal, true exterior closure, parity graph cycle pruning, and literal witness extraction. It found 13 cap/calendar witnesses per surviving mode, with r from 15 through 35, and verified their actual reverse-and-add transitions, actual stock lengths, width changes, literal output and every positive-time palindrome guard. Total 26 witnesses, 130 original integer transitions (13*4+13*6). These finite integer controls are separate from the unrestricted carry-graph argument.

No lean or lake executable found locally; no new kernel verification or axiom assertion. Serotine not used to avoid displacing other agents. No change to reverse10, step, orbit, IsLychrel or DecimalLychrelExistence.

Next decisive obligation: restrict the *autonomous forward master cap trajectory* to the two remaining entry regimes, namely a residual stock-two G F G F relay or stock-three B F F F G F relay, and prove that one of the 18 surviving caps returns at a larger rank, or construct a different safe closed family. The local realizability theorem supplies the correct true-center and exterior terminal targets; it does not establish that any fixed finite initial birth reaches such a target. The missing all-time temporal closure remains essential. DecimalLychrelExistence is unproved.
