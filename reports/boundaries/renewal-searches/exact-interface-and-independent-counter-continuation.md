# Renewal continuation: exact interfaces and independent-counter models

**COMPUTED:** the stated finite formulas, explicit interface paths, and ordinary
arithmetic controls. **UNDECIDED:** a decimal Lychrel witness. This continuation
contains no new Lean theorem or accepted all-time decimal return.

The first corpus was published at
`5bf66a61eab26010b902bffa96a0a5029292e796`. The mathematical fixtures retain their
original baseline, `9959500fc224934d808725feff52f5175b6bdf1d`. The owner requested
publication of all concrete findings, including incomplete constructive attempts.
Code, exact inputs, run records, and reproduction guides are in the `resume_*`
directories of
[`calculation/renewal_synthesis_20261221`](../../../calculation/renewal_synthesis_20261221).

## Independent-counter X07 pairword synthesis

The new direct-CNF construction uses two independent repeat counts and exchanges
the order of the latent digit-word blocks between two modes. The exact target is

`mode0(m,n) -> mode1(n,m) -> mode0(m+1,n+1)`.

The clocks contain 12 and 20 ordinary additions, respectively. The repeated word
lengths are 3 and 5, the outside collars have length 8, and the two middle collars
have lengths 3 and 6. One shared formula enforces the independent reference grid
`(m,n)=(4,4),(4,5),(5,4)`, complete pairword endpoints, the specified p8 boundary
ports, canonical legal source realization, and actual normalized-digit mismatch
at every step. It imposes no additional charge or ancestry condition.

Glucose first returned UNKNOWN at its 90-second limit. CaDiCaL195 subsequently
returned **UNSAT for the identical formula** in approximately 5.64 seconds and
4,101 conflicts. The formula SHA256 is
`931cfc890b5194a6f97126a9622ef90373f7720f501771be4509f3cd50a60025`.
These are two solver attempts on one finite predicate, not two regions of
mathematical coverage. The UNSAT outcome includes every stated restriction;
larger collars, other ports, other clocks, and families valid only beyond the
reference grid remain outside its scope.

Independent controls check all 38 decimal coefficient/carry cases, all 100 decimal
digit sums and complementary digit pairs, uniqueness of normalized outputs, and a
known binary four-step growing family. The direct encoding completed within its
recorded memory use; the earlier killed bit-vector run remains a distinct,
unresolved formula with an unestablished kill cause.

The swapped latent digit blocks are not automatically swapped physical pairword
domains. Folding produces seams near both independent block lengths. Finite
propagation therefore does not, by itself, exclude this construction. A compatible
outer cross-field and the self-overlap fields in both parameter chambers remain
necessary before an all-parameter carry argument could be attempted.

Two smaller bulk-only predicates were subsequently tested with independent cyclic
low and high carries. The first includes the outer period-15 cross-field and both
self-overlap parameter chambers; it remained UNKNOWN at 100,000 conflicts. The
second keeps only the outer field and the five length-5 overlap phases in the
invariant region where `5n-3m` is sufficiently positive. Adding one to both counters
increases that difference by two, so a future return confined to this region would
not need the other chamber. That predicate remained UNKNOWN at 200,000 conflicts.
Both explicitly require a spatially nonconstant outer field and omit physical
collars and a centre. These bulk-only runs leave constant outer fields unsearched. Independent ordinary
integer controls check 300 one-step interior carry/shift cases; no bulk model or
whole decimal return is claimed.

## Incremental rooted-interface synthesis

The continuation removes known exterior digits from the unknown formula and keeps
their exact temporal carry interface. It adds complete periodic columns while
reusing learned clauses across widths and band-phase assumptions. A second direct
table encoding reduces auxiliary digit variables. These implementations target
the existing period-24 growing centres inside a complete period-48 exterior.

The first incremental encoder tested all 2,196 width/phase cells through 60 added
columns for each of birth cases 69 and 1961. The respective counts were
300 UNSAT / 1,896 unresolved and 284 UNSAT / 1,912 unresolved. The direct-table
encoder's 120-second tranches for cases 3824 and 9669 returned, respectively,
361 UNSAT / 986 unresolved and 261 UNSAT / 1,018 unresolved. Across those four
recorded runs: **7,018 finite queries, 1,206 UNSAT, 5,812 conflict-limited UNKNOWN,
and zero SAT**. A width budget or conflict budget is not a global exclusion.

Positive controls reconstruct the four unknown final columns of the known B34
exterior from its first 30 columns; they do not simply plant the full answer.
Independent literal carry replay checks the reconstructed periodic rows.

A separate exact-column sampler retains only a bounded selection of spatial
paths. Its viability-pruned run generated 5,524,850 local candidate interfaces
and exhausted the retained beam at depth 17. Sampling and pruning make this an
incomplete search, so that exhaustion is not an exclusion. A saved checkpoint
extends birth case 14772 from width 52 to width 60 and passes all 48 literal
phase checks. It remains 24-periodic with an open terminal boundary, not a
complete exterior. A free-terminal width-24 query also remained conflict-limited.

The reduced encoder uses an explicit carry-interface fact: at nonoverflow phases
the successor's last coefficient determines the incoming high bit; at overflow
phases both bits work if the last source coefficient differs from 9, while a 9
passes that bit into the shifted neighboring high digit. The lane's README gives
the exact equations. Four separate controls reconstruct the known missing B34
columns, including the two SAT encoders and the two path-sampling variants.
For a target at a nonzero temporal origin, a future positive exterior would also
need its correspondingly shifted centre reconstructed and checked.

## Translating W20-to-scalar junction

This target uses the rooted width-39 exterior with its spatial-period-20 band,
and the scalar cycle `[8,16,14,10,2,4]`. Its complete pairword has the form

`B ++ W^q ++ J ++ [8]^L ++ reverse(J) ++ reverse(W)^q ++ reverse(B)`.

Both reserves must be tracked. An advancing junction adds W20 cells but consumes
twice that displacement from the scalar length, while actual overflow adds one
digit. The existing W20 odd-coefficient guard protects nonpalindromicity whenever
a complete tile remains. The missing object is a returned physical junction.

### Necessary arithmetic, specialized from existing charge gates

Let a literal return take `T=24r` steps, increase the W20 count by `e` tiles, and
increase scalar length by `delta_L`. The actual alternating overflow clock gives

`40e + delta_L = 12r`.

Pair-coefficient sum doubles modulo 9 at each addition. Since `sum(W)=180` and
the returned scalar is 8, temporal closure gives `8*delta_L=0 (mod 9)`. Hence
`delta_L=0 (mod 9)` and `e=3r (mod 9)`. The first case with **both gains positive**
is `r=13, e=3, delta_L=36`, or 312 additions. At `r=10`, `e=3` instead gives a
constant scalar reserve. These are necessary arithmetic cases, not physical
models. This bookkeeping specializes `REPORT_205`,
[`AgentQ21SlowManifoldChargeGate`](../../digit-carry/modular-charges/two-counter-slow-cycle-charge-condition.md), and the related spatial charge formulation;
no new general charge theorem is claimed.

The fixed-width model uses a 26-step mask with five one-column advances, repeated
12 times. It enforces both carry streams, normalized digits, the overflow partner
shift, and exact return of the junction after a 60-cell translation. Width 16
returned **UNKNOWN after 55.484 seconds**. No width-16 exclusion follows.

A separate deterministic search lets the junction width and its signed motion
vary. From all 381 starting junctions of lengths 0, 1, or 2 at the selected phase,
it visited 10,771 states: 116 paths exceeded width 80 and 265 merged into visited
paths. No closed profile cycle was found. Wider excursions and other seeds remain
open. The published 22-step defect motion has negative exterior drift; it is not
evidence of positive W20 regeneration.

Two exact local SAT controls cover an identical scalar field and a nonconstant
W20 field. An independent checker additionally constructs canonical decimal
sources at all 24 temporal and 20 spatial phases, performs 480 ordinary integer
reverse/add operations, and checks complete successor pairwords. Every edge uses
a fresh source, so these 480 checks are functional controls rather than one
continuous orbit.

## Verification boundary

Every lane retains its reproduction commands and exact scope. A finite candidate,
if one is eventually found, still needs uniform insertion/carry closure at all
parameter sizes and nonpalindromicity at every intermediate phase. None is supplied
by the current decimal runs. No Lean source is changed in this continuation.

The local official changed-file gate passed against
`e17a4e9a3ee143e1dd7dc661a56ef5e2f5fbe912`, with zero changed Lean modules and zero
new endpoints to audit. Existing and concurrent upstream Lean results are preserved;
that gate is not a new kernel proof of the computations in this report.

