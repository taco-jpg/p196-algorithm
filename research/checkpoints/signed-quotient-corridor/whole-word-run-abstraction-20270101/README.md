# Autonomous whole-word run-length abstraction, all widths

2027-01-01 UTC. **No finite decimal Lychrel seed and no new Lean kernel acceptance.** Read main through de3f4ac330f20fa57fff2da27ed8eba0db8335a7, the original global signed-quotient nonclosure checkpoint d0c384a524a19522b45249c5908c39fd1d463bca, the folded language, scalar gate, and the latest variable-length cap composition. Public references still describe decimal existence as open. This is an independent constructive search architecture: no prescribed head, calendar, cap, fixed center, or divisible-11 restriction, and no local wall search.

## Exact global finite abstraction with unbounded physical run lengths

For a positive integer of true width L, write W for the outer-to-inner sequence of its floor(L/2) mirrored digit sums in 0..18, and record either even width or the genuine central digit 0..9. If the pair sequence is nonempty its first symbol is positive. Every such description is physically realizable by splitting each sum x as high min(9,x) and low x-min(9,x). A single-digit description must have positive center. Expand W, doubled center if present, reverse(W) into the full symmetric raw column word, normalize from units carry zero, append the terminal overflow if nonzero, and refold. This gives the exact original next folded word for every realization. Palindrome exclusion is exact: in a flat clock the output is palindrome iff all raw sums <=9; in a growth clock it is palindrome iff all raw sums are 0 or 11. See the proof in global-cap-transducer-20270101 and physical-edge-substitution-architecture. No artificial center, wraparound carries, or assumed growth calendar.

Write W as maximal constant runs x_1^r_1 ... x_k^r_k. Define abstraction A_h to retain every x_j, truncate r_j to min(h,r_j), and retain the exact center choice. For a finite run-number limit R, retain transitions only if the target also has <=R runs and the output is not a palindrome.

**Representative theorem:** to enumerate ALL abstract arcs, it suffices to test each source run length in 1,...,h+2; there is no physical width limit. Indeed the column carry function for a fixed sum x is c -> floor((x+c)/10), with c in {0,1}. This is either constant or identity, so on a constant run a low-side output consists of its first digit followed by constant digits, and the high-side output in outer-to-inner order consists of constant digits followed by its last digit. If a run has length at least 3, its outgoing low/high carries and first/last digits are independent of its length. For F, each corresponding target run segment is first symbol, a constant middle of length r-2, and last symbol. For G, the high output is delayed by one place: the first symbol uses the preceding high output (or the true overflow 1), and all remaining symbols in the run are constant. In either case extending any run of length >=h+2 changes only the multiplicity of a constant target segment already of length >=h. The carry functions before/after the run are unchanged, as are the actual width branch, delayed last high digit, and true terminal computation. Any adjacent equal output segments merge by adding their lengths; truncating their lengths at h commutes with such merging. Therefore simultaneously shortening each source run to min(r,h+2) gives exactly the same source and target abstract words, true center, and palindrome flag. The flag also follows from the raw-sum classifications above and preservation of all labels. Conversely every representative is a physical finite integer. This proves exact one-step abstract edge enumeration for all widths, although composing edges is only a necessary condition: a successor may not retain the previous exact run lengths.

A nonempty recurrent abstract component is a candidate for a multi-stock inductive family, NOT an existence proof; the precise run lengths must still be composed. An empty recurrent graph is an all-width exclusion of every genuine orbit staying in the run-number bound.

## Complete executed results

The global graph is generated with no bounds on a concrete stock count or on number of clocks. Integer keys encode the center and the sequence of run labels and truncated lengths injectively (base64 and final run count). Enumerate all concrete representatives, retain safe in-bound edges, sort and deduplicate, then iteratively delete sinks. Rank of a deleted vertex is maximum successor rank + 1, or zero for a sink.

| R | h | Representatives | Palindrome outputs | Nonpalindrome outputs escaping bound | Incident vertices | Distinct arcs | Sink-deletion survivors |
|---|---|---|---|---|---|---|---|
| 3 | 1 | 1764783 | 122716 | 1478244 | 56237 | 68910 | 1342 |
| 3 | 2 | 4163553 | 288100 | 3633607 | 169843 | 117407 | 0 |
| 4 | 1 | 95298399 | 3311524 | 85059722 | 1078586 | 1870194 | 303528 |

For R=3,h=2 the rank maximum is 14. Thus **no fifteen consecutive nonpalindrome-output transitions can keep the entire folded word within three constant runs at every boundary**, for ANY positive finite seed, ANY actual widths and centers, and ANY autonomous calendar. Equivalently a Lychrel orbit must visit a word with at least four runs in every sixteen-state interval. A candidate global recurrent family with <=3 runs (including arbitrary independent stock lengths) is impossible. This is not a finite-width test. The coarse h=1 graph misleadingly has 1342 survivors; retaining the singleton-versus-multiple distinction is decisive.

The R=4,h=1 graph remains cyclic. The unrestricted R=4,h=2 attempt and a subsequent restricted refinement attempt timed out; no emptiness claim for R=4. The coarse graph needs exact length transport or further finite refinement before lifting any surviving cycle.

A separate heuristic global search generated 10,000 structured folded seeds (2..10 constant blocks, random true center, unrestricted clocks), executed 1,026,991 original folded transitions (1,482 palindrome stops), and looked for identical run-label sequences and center with all run lengths nondecreasing and at least one increasing. No such return was found in the first 120 clocks per seed. This is not an exhaustive exclusion and is secondary to the complete abstract graph result.

## Independent original arithmetic checks and reproduction

Run:
    g++ -O3 -std=c++17 run_graph.cpp -o run_graph
    ./run_graph 3 1
    ./run_graph 3 2
    ./run_graph 4 1
    python3 audit.py

The Python audit generated 20,000 independent physical integers with run lengths up to 100, compared direct integer reverse-and-add to folded output and palindrome flag, and checked the representative theorem at truncations 1,2,3,4 (80,000 comparisons). All passed. These are diagnostics; the paper representative theorem provides the unbounded-length argument. The completed graph results are computational claims with reproducible source, not a new Lean theorem. Lean/elan/lake unavailable locally; no official kernel replay attempted. No Work/Codex or paid credits.

Next constructive target: refine the R=4 recurrent graph, preferably by computing coarse recurrent SCCs and enumerating only their representative descendants, then lift survivors by exact affine run-length transport. The same method works with arbitrary calendars and can be combined with the signed quotient gate. A genuine all-time finite root is still missing.
