# Exact four-clock anti-overlap alternating-stock relay

This checkpoint gives an exact positive finite relay, an all-width parity obstruction to repeating that relay, and its exact safe output language. **It is not a recurrence or a decimal Lychrel existence proof.**

## Physical family

Let (Q=10^k), (0<E<Q), and let
[
N=(Q-1)(Q+E+1).
]
Its decimal blocks are (	exttt{1} |(E-1)_k|operatorname{comp}(E)_k). If the units digit of (E) is 2, its odd folded raw word is ([8]U,c=2), where (U) is anti-reflected ((U_i+U_{|U|-1-i}=18)). Conversely every such (U) of length (k-1) admits a digit realization (E) with units2 (choose each opposed digit pair to realize its signed difference). Equal folded rows have exactly the same next integer. The same description with guard (a) uses nonzero units (10-a) and true center (18-2a).

For the original four-clock sequence (F,G,F,G), the following *all-parameter* rows are exact.

| time | raw ordinary coefficients | true center |
|---|---|---|
| 0 | ([8](11,7)^r) | 2 |
| 1 | ([17](2,16)^{r-1}[2,15]) | 4 |
| 2 | ([8,10]9^{2r-2}[8,10]) | even |
| 3 | ([17,0]9^{2r-2}[18,1]) | even |
| 4 | ([8,8,10]9^{2r-3}[8,10]) | 2 |

Here (r\ge2). For (r=3), the first four physical cut sequences at cut3,4,5 are ((10,20,10),(26,13,26),(20,20,20),(10,10,10)), respectively in the encoding (20l+10h+d). Thus the two-cell block can be independently repeated with unchanged complete ports at every clock. The base (r=2) is also direct.

A second independent all-parameter family, (s\ge0), is:

| time | raw ordinary coefficients | true center |
|---|---|---|
| 0 | ([8,18,7](11,7)^s[11,0]) | 2 |
| 1 | ([17,16,16](2,16)^s[2,1]) | 4 |
| 2 | ([8,15,14]9^{2s+1}[3,5]) | even |
| 3 | ([17,11]9^{2s+2}[7,10]) | even |
| 4 | ([8,10,1]9^{2s+1}[17,8]) | 2 |

The cut3→5 loop for (s=1) has the same two-cell source tile and the last (G) port29 instead of10. The base (s=0) is direct. Every displayed source clock is genuine; both flat rows have a high coefficient and the growth heads are 17, so the intermediate numerical successors are nonpalindromic. The final rows also contain high coefficients. Both output shapes are the same anti-overlap guard with increased (k), but that alone does not make the macro reusable.

## Exact all-width paired relation

Source and target use odd anti-reflected raw tails, with the target one ordinary pair longer. A two-sided scan matches the source paired coefficients by complement; the target mirror partner is displaced by one spatial position, so its right-side pending output is retained. Each column uses the complete original F/G carry and delay states. The initial carry root and both true terminal parities remain in the product. A completed endpoint is compared with the full center (including the newborn ordinary coefficient). This constructs an exact finite graph on every admissible length, not a fixed-width scan.

| macro and guard | reachable | edges | accepting gates | terminal-live | recurrent live |
|---|---:|---:|---:|---:|---:|
| FGFG 8→8 | 35440 | 100000 | 34 | 271 | 268 |
| FGFG 8→6 | 69220 | 163760 | 43 | 411 | 407 |
| FGFFG 6→8 | 21680 | 20320 | 1 | 2 | 0 |

In each case every accepted source has **even anti-tail length** (odd (k)); no odd anti-tail source (even (k)) is accepted. Consequently the FGFG 8→8 relation cannot be used on its own target immediately again. This does not exclude other clocks, other guard families or intervening contact phases.

## Exact safe image of FGFG 8→8

The terminal-live relation has271 states, 666 reduced arcs and five safety-labeled roots. Project onto the independent left anti-half of (U) and onto the output independent left anti-half. Preserve the mask of actual high witnesses in both flat phases; growth head17 excludes the exceptional growth palindrome gate. The minimized source reader has27 states, and the minimized output reader has6 states (5 live). The complete live output edges are

[
0\xrightarrow{8}2,\quad0\xrightarrow{9}3,\quad0\xrightarrow{10}4,
\quad2\xrightarrow{10}5,\quad4\xrightarrow{1}5,\quad5\xrightarrow{9}5.
]
The accept set is ({2,3,5}). Hence the output half-word language is exactly
[
\{[8],[9]\}\ \cup\ [8,10]9^*\ \cup\ [10,1]9^*.
]
In particular, all safe long outputs belong to the two sparse target families above. The positive macro cannot be treated as a general nonperiodic payload substitution.

Literal examples: (E=202,Q=1000) gives (N=1201797), then after four original steps 171812817; its next value equals the next value of the larger overlap with (E'=12,Q'=10000), namely (N'=100119987). Both (E=20202) and (E=64002) at (Q=100000) have a four-clock output with the same next value as (E'=10012,Q'=1000000). These are actual same-folded coalescences, not assertions of literal equality at the macro boundary.

Run `node relay.js` and `node image.js`. Exact source blobs `e840636747384c961b878f6120ab84dc2ff87496` and `a982ef7d09882f0c28ae54a931063817222a2d06` were independently inspected, hash-checked and replayed by the coordinator under Node. The all-parameter original Walk formalization is tracked separately; no kernel claim is made here.
