# All-width weighted-potential obstruction, 2027-01-01

Status: unresolved. Intake main 0c52849e85278e0cc974fd0335b059e964fa13f7; README explicitly unresolved. Read the requested terminal-scalar-front checkpoint at 2988f90fd609a1841e5451016ae96a8bb506e15d and original Lychrel196 definitions. No Lean executable was available. No kernel-verified or all-time existence claim.

## Exact construction attempted

For a canonical folded row q=(q0,...,q_(m-1)), q0=1..18, other entries 0..18, center c=-1 (absent) or 0..9 (actual digit), seek a score V with V(next)>=V(source) on every physical row and V(source)<=0 whenever the next integer is a palindrome. A single V-positive row would imply DecimalLychrelExistence by using its first successor. Width is unrestricted and no temporal calendar or stock shape is fixed.

Plain score V=H(q0)+E(c)+sum W(q_i), i>=1. Head-conditioned variant uses two separate tables, selected by the actual first coefficient >=10. Adjacent-pair variant uses V=H(q0)+E(q_last,c)+sum W(q_(i-1),q_i).

At the cut retain low incoming l, high outgoing h, previous high emitted digit p (initial p=1 if actual overflow g=1), and previous input/output symbols as needed. Start l=0,h=g. For each input q choose hn in {0,1}; (ln,u)=divmod(q+l,10), (hh,v)=divmod(q+hn,10); require hh=h. Output folded symbol u+v on F, u+p on G, then update p=v. On palindrome-next graph require the two emitted digits equal. Even source center requires l=h; target center absent on F, p on G. Odd source requires divmod(2c+l,10)=(h,d); on F new center d, on G append pair d+p with no center, requiring d=p on palindrome-next graph. Thus every accepted path is an actual ordinary addition; every valid source word has exactly one path. All raw words in this domain have canonical decimal realizations using min(q,9) on leading half and max(q-9,0) on other half. Single-digit seeds are already palindromic; all n>=10 remain in domain.

For each parity/overflow/bad-filter combination, trim to reachable/coaccessible vertices. Label transition edges by Vout-Vin, bad edges by -Vin. All start-to-sink path costs nonnegative iff finite node potentials exist satisfying pi(t)-pi(s)<=cost, with start and sink potentials zero: a negative cycle on a trimmed graph would give a negative path, otherwise shortest path distances supply potentials, and lowering the sink distance to zero is valid. This proves equivalence to the all-width global inequalities.

## Exact obstruction

LP discovery was followed by exact rational sparse elimination and independent replay. For each objective b, nonnegative rational y with A^T y=b, where Ax<=0 are the graph constraints, proves b.x<=0. The normalization bounds [-1,1] on score coefficients are not used in the exact dual. Initial denominator-rounding attempt failed and was replaced by exact elimination.

* Plain one-site: all 19 W(q) and all 18*11 H(a)+E(c) objectives nonpositive, 217/217 exact duals, 5983 positive multipliers; hence V<=0 on every finite row.
* Actual-head-conditioned one-site: all 38 W_r(q) and all 18*11 correct-mode boundary objectives nonpositive, 236/236 exact duals, 12250 positive multipliers; hence V<=0 on every finite row.
* Pair score: exact duals exclude V>0 for initial folded rows of 196,879,1997,7059 (supports 963,959,965,932). No all-word conclusion for pair scores.
* Matrices: 2054,3994,22666 rows respectively. Independent decimal audit 10990 cases, 6009 actual growths, 5880 odd sources, 495 next palindromes; unique true paths and full output centers checked against literal integer reversal.
* Exploratory lambda=1/2,2 and head-conditioned pair runs produced no positive witness in completed solves; some were interrupted. No exact conclusion for those variants.

This excludes these two entire globally nondecreasing one-site proof architectures at arbitrary width, including arbitrarily many internal stocks. It does not exclude Lychrel numbers, general sign-preserving scores, nonlinear scores, or conditional monotonicity. Next: use the same exact physical relation for genuinely order-sensitive or coupled scores rather than repeating one-site searches.

Reproduce with Python 3 and SciPy 1.17.0: the companion code generates rational duals and checks all coordinates exactly. The full independently executed source, JSON certificates, failed attempts, and logs were preserved in the run archive (SHA256 5f2760ed7b5ad30f9df988020df0da42c32699b0317e5f3de3a68efe54bcfc81). No definitions changed.