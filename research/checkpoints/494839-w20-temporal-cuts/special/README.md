# Special phase52 exclusion from the saved five-cell projections

Status: source-complete Lean draft; canonical compilation, replay, and axiom
audit pending. No local Lean build, new prefix census, solver, or producer
mutation was run.

## Public scope

Module: `P196.W20ScalarT240.SavedFiveSpecial52`.
Namespace: `W20ScalarT240.PrefixWindow45.SavedFiveSpecial52`.

`caps_phase52_special_excluded` states, for an original accepted cap,
explicit width at least4, and an independent offset b in {0,80,160}:

```lean
(rows.getD (b+52) []).take 3 ≠ [13,8,9]
```

`caps_phase52_special_excluded_of_caps` derives width4 with the already
existing `caps_width_four`. The public arguments are width, rows, hw, hc,
b, hb for the explicit-width endpoint. The optional wrapper omits hw.

The scope is one triple exclusion at each of three distinct original rows.
No actual cap witness, head9 exclusion, full constructor contradiction,
period80 row identification, or P196 decision is asserted.

## Short obstruction

The existing Forward domains and original accepted three-prefix edges give
the unique predecessor chain

```text
49 [10,6,4] -> 50 [0,13,9] -> 51 [6,4,4] -> 52 [13,8,9].
```

Each three-prefix inward carry in that selected chain is1. The proposed
Lean classifier statements need only the exact predecessor triple; they
retain the actual carry as an argument to the same original checker.

The previously suspected alternative [6,4,9] at51 with inward1 produces
[13,9,9], whose second coordinate is9. It cannot produce the requested
[13,8,9]. Therefore no earlier46->47 fifth-cell dependency is needed.

The four-prefix obstruction uses only49->50->51->52. Write the actual
phase49 prefix as A=[10,6,4,x], with x<=18, and let a,b,c be its three
successive actual suffix carries. Define

- h=floor((x+a)/10);
- z=x mod10+(x+a) mod10.

The first actual edge produces B=[0,13,8+h,z]. If h=0, the next prefix has
third coefficient12, forcing phase52 second coefficient9. This already
contradicts the target second coefficient8.

If h=1, then z<=17. Put r=floor((z+b)/10). The next prefix is
C=[6,4,3+r,y], where y=(z+1) mod10+(9+r) mod10. Put
k=floor((y+c)/10). The phase52 third coefficient is6+2*r+k, with r,k in
{0,1}. Obtaining9 forces r=k=1. Then y=(z+1) mod10 and k=1 force y=9,
so z is8 or18. But r=1 forces z>=9, whereas the first edge gave z<=17.
This contradiction uses the same full four-prefix at every intermediate
row.

The Lean source packages this arithmetic in a152-valuation fixed-source
three-edge implication, computed directly from `partialEdgeB` and
`observedNext`. It does not replace any internal normalization carry with
an independent bit. Only the omitted suffix carries, which may differ
between actual time rows, are quantified separately.

## Finite obligations

| Obligation | Valuations |
| --- | ---: |
| Existing Forward51 triples and two carries | 17*2=34 |
| Existing Forward50 triples and two carries | 20*2=40 |
| Existing Forward49 triples and two carries | 13*2=26 |
| One actual fourth source coefficient and three suffix bits | 19*2^3=152 |
| Total | 252 |

All four reductions use `decide +kernel`. They have not been executed by
the author. No trusted external transition graph or `native_decide` is used.

## Physical binding and reuse

The source imports the unchanged Forward package, whose source SHA256 is
7cc1176d0fabc81bfc671b90a2ac09800d837ae1b5faa8c94f809a397417a777.
It reuses `caps_offset_forward_profile`, `caps_window_partial_edge`,
`caps_head_data.source_length`, and `caps_width_four`.

For each original time b+s and prefix length k, the inward carry is

```lean
(norm ((rows.getD (b+s) []).drop k).reverse (scalarCarry (b+s))).2
```

The cap proof first applies the three-prefix classifiers, then uses the
same actual four-prefixes at49,50,51,52 for the coherent contradiction.
At width4 the omitted suffix is empty, so the carry is the actual scalar
inlet. The proof does not substitute an arbitrary value for it.

## Provenance and preserved sources

Motivating saved five-cell graphs were already published at
994dc301e1c169a916224a01116efea0992e0e09 under
[the saved window45 directory](https://github.com/taco-jpg/p196-algorithm/tree/994dc301e1c169a916224a01116efea0992e0e09/research/checkpoints/494839-w20-window45_and_assembly/window45/).
The existing backward-four edges were inspected by filtering their saved
records against the existing Forward domains. This selection did not
evaluate a transition or enumerate a new state space.

The pending PrefixWindowEdges bc8f9824 source, the parent Boolean consumer,
and SavedFiveCuts876874b8 remain unchanged. The other three phase52 cuts
belong to runtime_setup; the phase53 inverse/consumer belongs to
frontier_audit.

Coordination: issue481, claim8027803879.
