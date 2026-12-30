# REPORT_205 D4–D5: actual isolated-interface growth obstructions

## Source and theorem scope

This package converts Theorems D4 and D5 in `reports/boundaries/multiband/interfaces-finite-states-and-run-growth-paper.md`: the repeated-interface obstruction, homogeneous alternating-band drift restrictions, the five-or-more-run consequence, and the symmetric three-run exception's necessary drift vector. It imports the actual two-sided carry model, ordinary computed itinerary, finite isolation, canonical first-departure cuts, and phase-by-phase literal isolation bridge already proved in `PaperIsolatedInterfaces` and `PaperInterfaceSymmetry`.

Every finite-word hypothesis refers to `Agent109.pairWord` of the original ordinary integer or one of its actual iterates. Every overflow count is `overflows (itinerary n m)`, computed from those actual steps. Neither guessed modes nor desired coordinate increments are substituted for the ordinary bridge.

## Canonical physical cuts and returns

For a profile with distinct eventual non9 tails, `canonical_cut_in_core` proves that its unique first departure from the left-tail symbol lies between its support cutoffs. `atCut u p` translates the profile so that this canonical cut occurs at physical coordinate `p`. `atCut_spec` proves the defining first-departure property, and `ordinary_canonical_cut` transfers it to any actual literal window containing that coordinate.

`Returning n m u p q` means there is an `IsolatedTrace` through all actual additions, whose initial profile is `atCut u p` and whose final profile is `atCut u q`. A trace consists of literal source/target finite-word agreement and complete-core containment at each step; its global updates were derived in the imported theorem, not included as premises.

`returning_velocity` derives `Uu = S_(q-p) u`. If the source additionally specifies `Uu=S_vu`, translation rigidity yields `q=p+v`. The canonical normalization fixes any leading constant symbols in the bounded core, so cut changes cannot be manufactured by assigning those symbols to adjacent runs.

## Initial separation constructs the trace

`trace_from_initial_margins` proves that initial literal agreement on `[a,b)` and the source's `2m+3` margins construct a complete `IsolatedTrace`. At time `t`, it uses the actual prefix itinerary's derived profile and the retained window `[a+t,b-t)`. D3 leaves three reset symbols at both ends, which verifies every source/target support condition for the next actual step. No intermediate agreement or transition recurrence is assumed.

`returning_from_windows` also assumes the fixed returned profile agrees with the actual final word on `[a+m,b-m)` and both its cutoffs lie strictly inside that retained window. The initial margins already put the evolved core there. Equality on the common window determines both entire profiles and their tails; this gives the endpoint return and hence the `Returning` witness.

These are explicit sufficient geometric conditions. The general growth endpoints also accept any complete literal trace satisfying the stated per-step noncollision conditions. They do not claim that an arbitrary returned layout automatically supplies isolation.

## D4: repeated oriented interfaces

`repeated_return_cuts` takes two actual isolated returns of the same distinct-tail profile, at initial canonical cuts `p<q` and returning cuts `p',q'`. Both derive a translated return of the same profile under the same actual itinerary. Translation rigidity gives

`p'-p = q'-q`, and `q'-p' = q-p`, with `p'<q'`.

This is slightly stronger than the source formulation: a separately supplied common velocity is unnecessary.

`RegionAt W R p q` means the actual word literally decomposes as `prefix ++ R ++ suffix`, with `p` the prefix length and `q` the length through the end of `R`. Therefore the region length is derived as `q-p`; it is not an assumed increment equation.

`region F s N Z L` concatenates, for each listed run index, a fixed finite block and a complete run of its specified symbol and length, followed by a fixed final block. Its length theorem derives the fixed-block sum plus the complete-run length sum directly from list concatenation. The first endpoints use the same fixed words and run symbols. The stronger `Lengths` endpoints permit different bounded words and run symbols before and after return, requiring only equality of each bounded-piece length.

`repeated_interface_run_sum` combines those actual decompositions with the cut theorem and concludes that the sum of all signed run increments is zero. `repeated_interface_nonnegative_runs` proves that nonnegative increments force each listed run's increment to vanish. `repeated_interface_no_strict_growth` excludes strict growth of every listed run when at least one complete run occurs. The complete-run and unchanged-fixed-piece hypotheses are explicit. `repeated_run_sum_same_fixed_lengths`, `repeated_nonnegative_same_fixed_lengths`, and `repeated_no_growth_same_fixed_lengths` prove the full length-only variant stated in D4.

## D5: reflected interfaces and alternating bands

`reflected_cut_displacement` combines an actual isolated return of the reflected profile with the established covariance law. A profile returning at velocity `v` has reflected velocity `O-v`.

`Between` records two actual canonical returning interfaces with matching adjoining tail symbols, together with a literal intervening region consisting of fixed bounded pieces and one complete run. Its data include the initial and final actual pair words; they do not include a run-drift equation. `single_run_displacement` derives the run increment as the change in canonical cut separation.

For interfaces `u` then `Ru`, `internal_B_drift` derives `Delta B=O-2v`. For interfaces `Ru` then `u`, `internal_A_drift` derives `Delta A=2v-O`. Hence two internal runs of opposite types cannot both grow strictly. If both increments are nonnegative, both vanish and `2v=O`.

`AlternatingInternal` indexes every internal run of an alternating sequence starting with the first tail type. Odd internal indices have the first interface order and even indices the second. Each entry retains its own complete actual trace and literal region decomposition. For `k>=5`, indices1 and2 are internal and supply both types. `five_runs_no_all_strict_growth` excludes strict growth of every long run. `five_runs_nonnegative_internal_zero` derives zero drift for every internal run from nonnegative internal drift. It makes no zero-drift claim for outside runs.

The argument does not need an extra whole-word symmetry premise once the stated actual alternating-interface data are supplied, and therefore includes the source's symmetric alternating case.

## The actual symmetric three-run exception

The literal three-run word is

`P ++ a^G ++ I ++ b^H ++ reverse I ++ a^G ++ reverse P`.

`three_run_width_identity` assumes actual initial and final pair-word equalities with these same fixed blocks and phases. The complete list length and the ordinary width theorem derive `2*Delta G+Delta H=O`.

The returning left interface's origin is the end of the fixed cap and first run. Its canonical cut positions are therefore `P.length+G+canonicalCut u` and `P.length+G'+canonicalCut u`. An actual isolated return at these physical positions, together with the source return `Uu=S_vu`, gives `Delta G=v`. Symmetry in the literal template gives the same right outer increment. The derived width identity then gives the entire vector

`(Delta G_left,Delta H,Delta G_right) = (v,O-2v,v)`.

`three_run_strict_requirements` proves that simultaneous strict outer and central growth requires `0<v`, `2v<O`, and `O>=3`; the actual clock bound also gives `m>=3`. The central run is single, so its increment is not constrained to be even. Existence of a template meeting these necessary conditions is not asserted.

## Modules and verification

| Module | Responsibility |
|---|---|
| `Cuts` | Canonical physical cuts, literal-window cuts, derived return displacement |
| `Isolation` | Complete traces from initial margins and returned literal windows |
| `Regions` | Actual finite-word region decomposition and complete-run sums |
| `Repeated` | D4 zero total drift and its nonnegative/strict consequences |
| `Alternating` | D5 opposite internal drifts and five-run consequences |
| `ThreeRuns` | Literal symmetric three-run width, full drift vector, strict bounds |
| `Lengths` | D4 with unchanged bounded-piece lengths, allowing different words |

The root is `P196.Bands.Interfaces.InterfaceGrowth.Lengths`: seven modules and34 fully qualified endpoints. Every module compiles with Lean4.19.0 without Mathlib and uses only `propext`, `Classical.choice`, and `Quot.sound`. Official verification and lean4checker replay occur during integration.

The package preserves the exact return, homogeneous-profile, fixed-block, complete-run, and isolation hypotheses. It does not provide an interface return, establish boundedness of all actual interfaces, remove finite-template compatibility obligations, prove the D6 dictionary bound, or prove decimal Lychrel existence.
