# All-width exclusion of at most three distinct folded letters

2027-01-01. Status: complete mathematical finite-state exclusion of a restricted all-width class, not a decimal Lychrel existence proof or Lean kernel acceptance. Continuation of the signed quotient checkpoint d0c384a524a19522b45249c5908c39fd1d463bca and the four-run result ed7988ded533841794db7dbbd45f5cdb21069147. Unlike a run-count bound, this permits arbitrarily many alternations, repeated nonconstant periodic stocks, any finite width, all true centers and all actual calendars. It covers the original decimal arithmetic, not merely the divisible-11 sector. Recent public references still identify decimal existence as open; recent repository existence commits are conditional.

## Result

For any true positive decimal integer with at least two digits, write W for its outer-to-inner mirrored pair-sum word (exclude the actual center digit when odd).
* No eight consecutive original transitions can have nonpalindromic outputs and at most two distinct letters in W at all nine boundaries.
* No 107 consecutive original transitions can have nonpalindromic outputs and at most three distinct letters in W at all 108 boundaries.

The bounds 7 and 106 are upper bounds, not claimed sharp. In particular any decimal Lychrel orbit must eventually use at least four distinct folded letters, and cannot subsequently spend 108 consecutive states at alphabet size <=3. These results exclude the entire two-/three-letter periodic-stock construction class, including arbitrary nonconstant repeated blocks with arbitrary multiplicities, arbitrary changes of the alphabet and unbounded numbers of runs. They do not exclude four-or-more-letter stocks.

## 1. Exact whole-word finite transducer

A signature consists of the list of distinct folded letters in order of first encounter, the index of the last letter, and a Boolean mask. For the two-letter computation the mask records *all* ordered adjacent pairs. For the three-letter coarse computation the mask records only the letters that occur doubled adjacently. The actual center c=-1 (even) or 0..9 (odd) is retained. Empty words are excluded (we are considering width>=2). The first source letter must be positive.

Use g in {0,1} for original width growth, low carry l and backwards high carry h at each cut, and delayed high digit p on growth. Initialize l=0,h=g,p=(g?1:0). For each source pair x in 0..18 choose H in {0,1} such that floor((x+H)/10)=h; set
    d=(x+l) mod 10, L=floor((x+l)/10), D=(x+H) mod 10.
The folded output letter is d+D on flat or d+p on growth. Advance to (L,H,g?D:0). Update both signatures deterministically. First encounter order, last letter, and adjacency flags are finite memory; no bound on length is needed.

At the true terminal for even width, require l=h and output no center on flat or center p on growth. For odd width, normalize z=2c+l and require floor(z/10)=h. The output center is z mod 10 on flat. On growth append the additional output pair z mod 10+p and set center to even. Thus every accepting path represents precisely the original arithmetic, with the unique actual carries and no fabricated padding. Conversely every original step yields such a path. Any source W with positive first letter is realized by splitting each pair x into min(x,9) and x-min(x,9), together with the specified actual center.

Safety is exact: as proved in the global-cap-transducer checkpoint, a flat output is palindromic iff all reciprocal raw coefficients <=9, and a growth output iff all are in {0,11}. Include doubled odd center in this test. Record one bit witnessing failure of the relevant palindrome condition. This makes every internal accepted arc safe, regardless of the finite word length. The graph also records any palindrome or alphabet overflow as a bad terminal (used for the universal-class closure test). Full reachability over the finite signature/port automaton exhausts arbitrary finite words, not just a width sample.

## 2. Exact coarse results and two-letter rank

Two-letter full adjacency:
    g=0 states=5268 edges=10576 bad=18404
    g=1 states=4723 edges=13439 bad=38849
    vertices=14242 edges=13439 states=9991 live=0 max_removed_rank=7
    universal_live=0
    cyclic_vertices=0
All nodes are deleted by sink elimination; rank is the longest path in this graph. This proves the eight-clock exclusion. Note this is not the earlier four-run exclusion: a word may have arbitrarily many runs even with two letters.

Three-letter doubled-adjacency coarse graph:
    g=0 states=601730 edges=2601771 bad=695414
    g=1 states=538922 edges=3155412 bad=1443855
    vertices=982820 edges=3155412 states=1140652 live=21812 max_removed_rank=34
    universal_live=0
    cyclic_vertices=53
    live SCC sizes=1:21759,4:2,7:1,8:1,30:1
The universal-class test prunes every signature class with an unsafe/overflow terminal, then recursively prunes any class that can reach a removed class. Zero survivors excludes any nonempty inductive union of entire coarse classes. It does NOT independently exclude all-time paths. The five cyclic SCCs are refined next.

## 3. Complete refinement inside cyclic SCCs

There are 65 internal coarse arcs. For each, retain the prescribed source and target ordered alphabets, last letters, equal-adjacency masks and true centers, then track the full 3x3 adjacency masks. The same carry transducer exhausts every compatible word. Any actual internal step is in the refined graph. Cross-coarse-SCC steps are counted separately by the condensation DAG, so no cross-component refinement is needed.

    65 arcs refined; 7999 total transducer states
    243 refined vertices; 322 refined arcs
    8 sink-deletion survivors, exactly two disjoint directed four-cycles
These apparent cycles both alternate ordered alphabets A=(17,3,14) and B=(8,11,16), with full adjacency mask 171 at every boundary. The mask 171 has exactly index pairs 00,01,10,12,21. The two anchors are (1600731,171) and (1600738,171). Their own coarse SCCs each have only four refined vertices, so each anchor has exactly one internal outgoing edge and its successor exactly one internal outgoing edge. The corresponding original clocks are G,F, with A->B->A and these full adjacency masks. The centers differ but are fully specified.

## 4. Exact two-clock incompatibility at either anchor

The source has all three letters, hence at least three pairs. Since first occurrence order is A, q0=17. If q1=17, the first G yields outer pair 8 and second pair 16 (carry from q1 into the old high exterior is 1). This introduces 16 before 11, forbidden by order B. q1 cannot be 14 either by order A. Thus q1=3. The actual G target begins 8,11. The source third letter must be 17 or 14 by mask171. In either case the high carry from that third column into q1 is 1 and the delayed high digit is 4. If q2=17, the third G output is 11, making adjacent 11,11 forbidden in B. If q2=14, the third G output is 8. Under the ensuing F, the second pair of the target (11) receives zero low carry from outer 8 and zero high carry from the third 8; its new folded sum is 1+1=2, not in A. Therefore no actual two-clock path through either anchor and its two prescribed internal successors exists. This is independent of the remaining word or actual center. The independent three-column integer prefix enumeration confirms 8 cases, 2 surviving G prefixes and 0 GF prefixes. The earlier exploratory synchronized four-clock automaton also found only 9 reachable states and zero accepting terminals for either cycle, but the direct proof above suffices.

## 5. Global bound

In a fine internal graph, keep a one-bit flag marking the previous vertex as an anchor. If the flag is set, permit no further internal edge (the exact incompatibility in section 4); otherwise allow every refined edge and update the flag. Dynamic programming on this augmented relation terminates without recursion cycle and yields exact upper bounds on every actual internal path. The five coarse SCC sizes and internal safe-edge upper bounds are:
    size 30: 159 fine vertices, weight 5
    size 4: 4 fine vertices, weight 4
    size 4: 4 fine vertices, weight 4
    size 7: 12 fine vertices, weight 7
    size 8: 64 fine vertices, weight 2
Every remaining coarse vertex is an acyclic singleton (weight 0), including all vertices initially deleted by sink pruning. A real path never revisits a departed coarse SCC. For a component with weight w(C), the longest projected bound is
    R(C)=w(C)+max(0, max_{C->D}(1+R(D))).
Compute on the condensation DAG by sink elimination. All 982772 condensation vertices are removed. Maximum global bound=106. Thus a path of 107 consecutive safe in-bound transitions is impossible. This uses all original clocks, not just macro checkpoints. Fine signatures, anchors and two-clock constraints apply only inside each cyclic coarse SCC; a path exiting such an SCC is not incorrectly excluded.

## 6. Reproduce and integrity

    g++ -O3 -DTWO=1 coarse.cpp -o coarse2
    g++ -O3 coarse.cpp -o coarse3
    ./coarse2 yes > coarse2.out
    ./coarse3 yes > coarse3.out
    python3 refine.py
    ./coarse3 yes weights3.txt > coarse3second.out
    cmp coarse3.out coarse3second.out
    python3 audit.py

Executed all the above. Independent integer arithmetic audit: 18,934 one-letter, 20,000 two-letter, 20,000 three-letter random words (58,934 total), lengths through 70 pairs, every center option, actual integer reversal, output folded word, growth bit and palindrome classification. All passed. The arbitrary-width proof is finite transducer reachability and the rank calculation, not extrapolation from these finite tests. Full three-letter adjacency construction initially timed out; the complete SCC-local refinement supersedes that capped attempt. Local source hashes matched Git blobs byte-for-byte:
- coarse.cpp 7133104716384451b6a8987950227d86d4799999
- refine.py 354042d5af49ed518b7f9d45bbe712f4fa10b006
- audit.py 9837722ca7bbde608b66a823a6602d687b63c284
- coarse3.out SHA256 8ca5e093e8f88066473d9e1b8f46ab12f5dbd99659239acefa1bfd40c2cc8dfe
- weights3.txt SHA256 e4a943f6804c765bbc865381528b3b61c4b66bc93e7ab719e7ed72f28324875c

No all-time seed was found. Lean 4.19.0 executable unavailable locally, so no new kernel acceptance is claimed. No Work/Codex or paid credits. Next constructive target: exact whole-word periodic stocks with >=4 distinct letters, possibly using alphabet/order constraints to synthesize a recurrent cover rather than merely increasing obstruction bounds.
