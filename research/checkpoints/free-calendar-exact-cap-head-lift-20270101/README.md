# Free-calendar exact cap/head lift (2027-01-01)

**OPEN. Constructive paper reduction and computation, not a Lean proof. No decimal Lychrel seed found.** Main README and recent commits through 6a82a9383d2a6f1c511ce19eb7ef7d88ca284005 checked first; no accepted existence proof reported. Read the required free-calendar-periodic-quotient-20261231 README. Further commit search identified the earlier all-width/all-time fixed P53 port exclusion (5d724b35963d37ff84fa23f07c542df65e1c86e1). Its scope includes variable-width normalized caps, so do not repeat fixed-P53 port searches, including mixed temporal periods. Pivot: let the cap choose its own physical clock and synthesize a matching exterior, maintaining full temporal correlations.

## Exact constructive criterion

At a cut in homogeneous nine stock, write the full symmetric raw coefficient row as head ++ 9^k ++ cap ++ 9^k ++ reverse(head), k>=1. Cap consists of mirrored pair coefficients and an optional true even central coefficient. Canonicalize by moving every leading paired nine of the cap into the stock. For a nonempty canonical cap, the first coefficient is nonnine. If it is below 9, the cap outward high carry is 0 independently of the inner carries, so its opposite low carry must be p=1; if above 9, p=0. The same holds for a center-only cap (center even). An empty cap cannot give opposite carries. Thus the opposite carry choice is forced, but the growth bit g can provisionally be chosen freely.

Normalize the actual full cap from p, requiring final 1-p. Let D be its emitted digit word. For F fold D; for G fold D ++ [9p]. Canonicalize the output by extracting r leading nine pairs, increasing the reserve k by r. In the presence of a compatible actual head this is exact for every k>=1: both nine stocks loop opposite carry bits, so each paired output is nine, and on G the high head's displaced digit is 9p, giving precisely the extra high stock digit before folding. No center or terminal carry is fabricated. The width identity for the normalized full cap is W'=W+g-2r.

Build a finite directed graph of exact canonical cap states, with both permitted growth choices, retaining the edge labels (g,p,1-p,9p on G or -1 on F). On transition vertices, adjacency means that the exact cap destination is the next cap source. The bounded graph is a constructive subgraph, not a complete enumeration of all finite caps. Initial states are all canonical caps with zero or one pair and an actual optional even center; reachability is retained only up to a chosen width and state limit.

Given a graph at an interior cut with edge labels (g,l_n,h_n,d_n), add one outer physical pair coefficient x. Enumerate binary l, let h=floor((x+h_n)/10), B=(x+h_n)%10, require floor((x+l)/10)=l_n and on G B=d_n. Choose pending outer d in 0..9 for G and -1 for F. The successor coefficient is y=(x+l)%10+(d on G, B on F). New label is (g,l,h,d). An edge between lifted vertices requires an original edge and y equal to the next vertex's x. At the genuine leading boundary require x>0, l=0, h=g, and d=1 on G. Thus a growing directed cycle in the induced boundary graph glues an exact cap, a stationary head and the physical stock. No assumed repetition of temporal blocks.

Every such cycle would give an actual infinite decimal orbit: sum W'=W+g-2r around the cycle to get gain sum(r)=sum(g)/2>0. Every phase has a high coefficient: p=1 forces a low carry through the head from initial carry zero, requiring a high coefficient; p=0 forces a high cap coefficient. Each phase also contains coefficient 9, which is not 0 or 11. Consequently the original no-overflow and overflow palindrome criteria (lean/P196/Foundations/LychrelDigitSums.lean) exclude palindromicity at every next ordinary image. Realize the first full symmetric coefficient row by actual decimal digits (positive leading end and even true center), and take its first ordinary image as the finite positive seed. Induct on the cycle with its stock gain. This is a conditional paper argument using original arithmetic, not a Lean-checked result or an accepted checker instance.

Exact label-preserving successor bisimulation compression is valid for this search. At each refinement round split a class by the set of successor classes. At stability every vertex of a class can lift any specified quotient edge. Repeat a quotient cycle and use finite pigeonhole on (vertex, cycle phase) to obtain a genuine finite cycle, possibly a multiple of the original cycle. At every earlier column-lift stage preserve the chosen x sequence and lift the old quotient walk in the same manner; the finite product of these lifts gives an actual complete cap/head cycle. No quotient cycle has yet met the leading gate, and explicit witness extraction through all compressed stages is not implemented. The uncompressed source records actual caps and full head fields.

## Executed evidence

All sources are standalone Node.js and were executed as the corresponding functions in a JavaScript runtime; the CLI wrapper is included for reproduction.

| run | cap states | cap edges | completed head layers | next layer |
|---|---:|---:|---:|---|
| lift.js 3 200000 10 | 6253 | 8532 | 1 | 2 truncated at 200000 |
| lift.js 5 300000 12 | 300000 (truncated) | 361682 | 0 | 1 truncated at 300000 |
| quotient.js 2 500000 30 | 741 | 1208 | 3 | 4 truncated at 500000 |
| quotient.js 3 500000 30 | 6253 | 8532 | 1 | 2 truncated at 500000 |

370214 independent sentinel normalization and exact width identity controls passed in the two uncompressed runs. No genuine boundary SCC with growth found in any run. Truncated layers are underapproximations and not exclusions. Completed layers are exact only for the explored cap graph.

Quotient run K=2: 632 classes at layer 0; 2986, 11528, 54534 at layers 1,2,3. K=3: 7500 classes at layer 0; 37018 at layer 1. Partition consistency is explicitly checked. This preserves temporal correlations but the graph still grows rapidly.

A separate outside-in search (outside.js 500000 12) starts from the actual leading boundary and allows both inward carry bits, deriving the growth flag instead of fixing a clock. Every periodic head projects to a cyclic SCC with a growth edge at every narrower width. Retain such vertices, then extend by one coefficient; the stock-compatible edge is unique since the low carry fixes the high bit. Complete widths 1..4: respectively 18,342,5966,79686 candidate head words; 36,684,11913,159372 edges; zero growing stock cycles. Width 5 was not attempted (911620 candidates exceeds limit). 1119 independent whole decimal integer reverse-and-add checks passed for stock-compatible edges with an actual even center realizing the required carry. This excludes only those head widths, not longer heads.

Exact readback confirmed published source blobs:
- lift.js b25a540b05ec53b40a7ef37022dd4c9aedf68a72
- quotient.js adcdf329635687876e601485bdff48a8a259f625
- outside.js 09397a84162ac56b5faab0f1c20ca73e3116595b

The earlier scout at p53-variable-width-canonical-renewal-20270101 is preserved for reproducibility but is superseded by the already published weighted-prefix exclusion; do not continue its fixed calendar.

Next: bidirectional join of the two exact labelled cut graphs, rather than independently increasing the cap-side layer count; compress by actual boundary-language constraints before expansion. A growing product cycle would meet the complete physical criterion above. Lean and Lake were not installed in this runtime. Serotine authenticated but did not expose an available slot; no registration or interference. No new Lean verification or global impossibility claim.
