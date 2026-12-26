# Third-growth local collar: an unbounded repeated-nine path

Status: source-only; Lean/native verification is pending.

## Result

The retained local model admits marker `j = 19`, 和 more generally every
`j = 17 + 2*n` for `n : Nat`. A finite maximum `j <= 17` is therefore
false for this model. The new actual-history lower bound `j >= 18`
cannot close the route by local width alone.

This is a local path certificate. It does not assert a canonical numerical
history at each pumped width, preservation of divisibility residues under
pumping, or occurrence in the orbit of 196.

## Exact model labels

The engine labels eight rows:

`[u,t,s,r,q,a,b,p]`

There are seven joins between them. Their clocks are:

`[G,NG,NG,NG,G,NG,NG,NG]`

Their widths are:

`[2*j+12,2*j+13,2*j+13,2*j+13,2*j+13,2*j+14,2*j+14,2*j+14]`

A state contains the previous u coefficient, previous q coefficient,
then all eight low/reflected carry pairs. For growing u 和 q, emission
uses the previous coefficient with the CURRENT reflected carry.
For the other rows, emission uses the current coefficient with the
NEXT reflected carry. The Lean definition retains this distinction.

The fixed four-cell inlet is extracted from the saved complete control.
It has output `9,9,10,9`, p coefficients `4,9,15,9`, 和 the stated
outer clocks. Thus the explicit `p(1)=9` 和 `p(3)=9` guard is retained.

## The exact two-cell cycle

| Source state | Target state | Output | Coefficients [u,t,s,r,q,a,b,p] |
|---|---|---|---|
| 11818648 | 611992 | 9 | [0,9,9,9,9,9,9,9] |
| 611992 | 11818648 | 9 | [9,9,9,9,9,9,9,9] |

The first state is the saved cut-four inlet. State 611992 occurs in
the saved cut-five set; the inlet returns in the saved cut-six set.
Both states belong to the retained complete 84,942-state set.

These two prescribed edges were checked by direct scalar arithmetic.
The transition engine, predecessor generator 和 state census were not
executed.

The saved j=17 suffix starts at exactly 11818648. It contains thirteen
nine-output cells followed by:

`[4,17,16,5,9,13,2]`

Prepending the cycle n times adds exactly 2*n nine-output cells 和
returns to the identical inlet before that suffix. Hence the marker
is 4 + 13 + 2*n = 17 + 2*n. One repetition gives j=19.

## Proper centre, including the delayed growing cut

The final two saved edges are:

- 1730624 → 596992, output13, coefficients [0,1,2,4,9,16,13,6].
- 596992 → 3072, output2, coefficients [0,0,0,0,0,9,0,1].

The last two cells are literally unchanged under every repetition.
The centre certificate checks all of the following:

- u's current low 和 reflected cuts agree.
- u's current coefficient equals its preceding coefficient.
- u's outgoing reflected cut equals its actual preceding low cut.
- t,s,r,q have even central coefficients 和 crossing carry cuts.
- a,b,p have equal outgoing low/reflected cuts.

The third condition is the extra delayed-u condition omitted by the
original overapproximate graph filter. The selected exact-centre record
3072 satisfies it.

The final column is j+6. The source separately proves the matching
width identities: u has width 2*(j+6), t/s/r/q width 2*(j+6)+1, 和
a/b/p width 2*(j+6)+2.

## Lean certificate

Module:

`P196.Actual196NongrowthAdjacency.ZeroGapOuterFiveThirdGrowthNineCycle`

Source: `a24fdd582bcc7cd4d370580651946f117c88b27a`

The sole public endpoint is:

`third_growth_local_nine_strip_unbounded`

Its complete closed type retains all three claims:

1. `LocalCollarWitness 19`.
2. `forall n, LocalCollarWitness (17+2*n)`.
3. For every bound, some j above that bound 和 at least18 has
   `LocalCollarWitness j`.

The proof uses five ordinary kernel-decide certificates for fixed data,
four structural inductions for repeated path validity/output/length/
suffix, 和 linear Nat arithmetic for marker/width identities.
There are no holes, custom axioms, native_decide calls or command
extensions. The imported audit preserves both universal quantifiers.

## Verification 和 preserved records

The direct verifier checks 26 explicit cells: four inlet cells,
two cycle cells 和 twenty saved suffix cells. That is 832 individual
row-law checks, plus exact path joins, saved memberships, all centre
conditions 和 source/data bindings. It records 34 direct checks.
Six additional source/type/creation checks give 40 author checks.

Certificate data: `aba67abe859f5b01b479fbc4f79c35b637454cf8`

The full source/type/API/imported-audit creation journal records four
complete forward/inverse pairs. Every newly published file was read
back exactly.

The saved prefix/closure records contain state sets 和 counts, while
their witness fields are null. They do not preserve a complete
adjacency table. No global acyclicity or maximum-length claim was
inferred from those counts. The two-cell certificate is sufficient
for the positive unbounded local-path result, so no further graph
search was needed.

## Remaining actual-history obligations

The original196 branch remains a separate problem. The certificate
does not connect its pumped local paths to actual orbit time, the
large-value bound, canonical digit splits, all downstream F8 steps or
modular invariants. Such additional actual-history restrictions may
still exclude a local path. This result only rules out a closure that
uses the stated local collar 和 j>=18 alone.
