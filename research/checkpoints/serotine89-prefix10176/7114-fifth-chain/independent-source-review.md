# FifthChain7114 independent source review

**PASS_STATIC_CONTRACT. No concrete blocker found.** Native invocations: 0. Actual strict Lean compilation, same-object replay, 和 imported full-type/axiom checking remain pending. No accepted dependency proof was rerun.

## Exact reviewed inputs

- `FifthChain7114.lean.txt`: 9679 bytes; SHA-256 `62e17aa6f80bd5ca8992b8230926a5c155d0862f89266f8634c7de16dd33db96`.
- `FifthChain7114.expected-audit.lean.txt`: 1750 bytes; SHA-256 `1a9d910668ccb1b0257010b11d739c0e61ed92c813f8bf0cf51fc4edec09b890`.
- Endpoint: `P196.Prefix10176.FifthChain7114.physical_fifth_chain_correlations`.
- The actual `FourthCorrelations` tuple was checked against the accepted repaired source `fe6dc12cd0a417b8aac31143f0e7b43e47cf3ec5e3c219875e55d2a9eca8330b`.

## Physical indices 和 overlap

The same C/D/E/F/Q history, four edges, clocks, prefixes, 和 explicit future Q3 premise are retained. The accepted fourth endpoint is called once. D/E/F admissibility is transported along these same edges.

At index 4, width-W C/D/E have high inlet W−5 和 outlet W−4. F has width W+1, giving inlet W−4 和 outlet W−3. Each `local_facts` quotient uses those exact cuts.

E→F uses `physical_growth_shifted` at index 3. Its F4 emission combines E4's low output with E3's high output; the latter uses `carry E (W−4)`. The E4 quotient instead uses inlet W−5. These indices are correctly distinct.

`W ≥ 5` supplies `4 < W` for every C/D/E index-4 call 和 the growth index-3 call. Reflections at W=5/6 can overlap low columns, but every cut remains an application of the actual row carry. No disjointness or independent physical realization is assumed.

The low carries `carry C 4 = 1` 和 `carry D 4 = 1` follow from the accepted low carries at 3, fourth cases, 和 admissibility bounds. The E low carry is `carry E 4 = E3/10`, because `carry E 3 = 0`. It is never replaced by the unrelated high carry `carry E (W−4)`.

## Necessary scalar ranges

The four private scalar helpers use the actual quotient/emission equations. Their inputs match the accepted tuple projections. E's high carry remains binary in the C3=17/18 branches; it is fixed to 1 only in the accepted C3=16 branch.

| C3 | Q3 | Necessary C4 conclusion |
|---|---|---|
| 16 | 9 | 11 ≤ C4 ≤ 14 |
| 17 | 8 | 10 ≤ C4 ≤ 13 |
| 17 | 9 | 14 ≤ C4 ≤ 17 |
| 18 | 17 | C4 = 14 or C4 = 16 |
| 18 | 18 | 14 ≤ C4 ≤ 18 |

The common `10 ≤ C4` conclusion follows in every branch. These are necessary conditions, without a realization or all-time exclusion claim. The accepted generic first-12 control has C3=16, Q3=9, C4=13 和 survives the first range.

## Complete expected type

The audit's complete binder/proposition text is byte-identical to the public declaration header. Every one of its 22 named binders is applied, including W, each same-history edge, every clock/prefix premise, 和 `hQ3`. The direct `by exact` application names the sole endpoint; one matching `#print axioms` query is present. No reduced proposition or unbound history was substituted.

The source has one direct accepted import, one public endpoint, four private scalar helpers, 和 unchanged strict options. Source bytes were not modified by this review. Actual proof acceptance belongs to the target-only gate.
