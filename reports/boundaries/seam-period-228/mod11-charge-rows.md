# N228 transport of the existing modulo-11 charge rows

**LEAN-VERIFIED:** one module / seven audited endpoints. Independent semantic review and the unchanged public build, official kernel replay, and axiom gate passed.

The original N228 acceptance predicate plus `Width18 Q` implies 114 necessary modulo-11 charge rows: the existing 38 rows on each of three independently indexed 76-phase seam blocks. The proof imports the established charge-case calculations and canonical quotient bound. Its new content is the exact transport from actual N228 physical edges to those existing cases.

## Physical premises and lap boundaries

The only physical premises are `N228Construction.First228 Q` and `N228Construction.Width18 Q`, from [`N228CycleLift`](cycle-lift-scalar-compatibility.md). `First228` checks the original absolute-phase edge

```lean
N76CycleLift.localEdge t (Q (t % 228)) (Q ((t + 1) % 228))
```

The bridge uses these nonclosing prefixes:

| Lap index `j` | Actual edges supplied to the prefix API | Seam block |
|---|---|---|
| 0 | 0 through 74 | `Q 0` through `Q 75` |
| 1 | 76 through 150 | `Q 76` through `Q 151` |
| 2 | 152 through 226 | `Q 152` through `Q 227` |

The closing edges at 75, 151, and 227 are not requested by this charge derivation. They remain part of the original `First228` premise. In particular, the bridge never replaces a genuine lap transition with an artificial return to that lap's initial seam.

For each `j : Fin 3`, it defines a local stream `R s = Q (s + 76*j)`. Accepted source coefficients are bounded using `first228_seams_bounded`; the shared `N76Fixture.localEdge_mod76` transports each original absolute edge to the corresponding canonical local edge, preserving the same source and target seam words. For every local edge below 75, both seam indices are below 76, so the old modulo-76 case interface does not wrap.

## Reuse of the established charge cases

The source imports `N76AssemblyMod11.firstCases`, `first_cases_checked`, `first_cases_table`, and `checked_case_filter`. No old charge formula, residue calculation, or private N152 prefix proof is copied.

The new finite certificate `first_cases_nonclosing` checks only

```lean
c.start + 1 < 75 ∧ c.target < 75
```

for each existing charge case. The already established `CaseValid 76 c` supplies all remaining arithmetic and frame facts. Lowering the index limit to 75 makes it possible to call the existing `checked_case_filter` on the actual nonclosing block. The endpoint `first228_three_lap_charge_rows` therefore proves, for every `(t,r)` in the existing `seamTable`,

\[
\operatorname{alternatingSum}(Q_{t+76j})\equiv r\pmod{11}
\qquad(j=0,1,2).
\]

This theorem has no root-mass selection, no N152 acceptance premise, and no equality between seam words from different laps.

## Exact row interface

`gateTable228` is generated from the existing table:

```lean
(List.range 3).flatMap
  (fun j => seamTable.map (fun p => (p.1 + 76*j, p.2)))
```

Lean proves its length is 114. Its phase projection is exactly the increasing list of `t < 228` with `t % 4 = 1` or `t % 4 = 2`; `gateTable228_row_bounds` also proves `t < 228` and `r < 11`. The generated table does not introduce new handwritten residues. The old `observedTable` with 228 rows describes a different, 456-phase interface; its numerical row count alone does not establish this N228 transport.

`first228_mod11_residue` ties every generated row to the actual N228 seam. `first228_mod11_affine_rows` then supplies one explicit simultaneous quotient assignment

\[
z_t=\operatorname{alternatingSum}(Q_t)/11
\]

such that

\[
-15\le z_t\le14,\qquad
\operatorname{alternatingSum}(Q_t)-r_t-11z_t=0.
\]

The interval comes from the existing `N152Audit.charge18_quotient_bounds`; the theorem is general arithmetic on one width-18 coefficient word, so its namespace does not introduce an N152 physical premise. The wider historical numerical domain `[-16,16]` is also implied, but this source exports the stronger proved bound.

## Verification and publication scope

The final source passed source-matched Lean 4.19.0 compilation and official `lean4checker` replay: 2.025118 successful CPU seconds in total, with peak RSS 456276 KiB, under the existing one-CPU / 8 GiB / 1200-second limits. A retained first build failed only because simplification rewrote a case target before its modulo bound; an explicit prior rewrite resolved the same statement. The finite index, table-length, and phase-coverage certificates are axiom-free. The other printed endpoints use only standard `propext`, `Classical.choice`, and `Quot.sound` where needed.

The earlier eight-module / 26-endpoint N228 package remains frozen. This is a separate one-module / seven-endpoint result, with import-only public relocation. Its numerical use requires an exact binding between any exported row data and `gateTable228`; this source alone does not certify an independently typed numerical table.

The author made no numerical model edits or solver invocation. The rows are necessary conditions, not a formal equivalence between an entire numerical model and original acceptance. No accepted seam, feasibility verdict, 196 reachability proof, or decision of the 196 conjecture is supplied.

The unchanged `python3 tools/verify.py --changed 2e72724a2fc0cc6dff454426a630868a49fea62e` gate passed the public module build, fresh official kernel replay, and all seven endpoint audits in66.557757 seconds wall time,65.637315 CPU seconds, with484456 KiB peak child memory. The source and registry bytes match the frozen reviewed candidate.
