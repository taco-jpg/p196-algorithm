> **Physical relocation proposal.** The verification and publication statements below describe the original published sources and invocations. This proposal changes physical imports, module locations and documentation links; it claims no new compilation or kernel replay. The accompanying correspondence retains the complete original source, registry and result-note bytes.

# Original rotation-zero right caps: minimum width four

## Accepted result

For every `R : Nat → List Nat` satisfying the original
`N76UniformCapGluing.Right228 R 0` predicate,

```lean
4 ≤ (R 0).length
```

and, for every `t : Fin 228`,

```lean
4 ≤ (R t).length
```

The Lean module is [RightWidthThree.lean](../../../lean/P196/Boundaries/UniformCaps/UniformCapGluing/RightWidthThree.lean).
The name records the final width-three obstruction used in the proof.
The [registry fragment](../../../lean/registry.d/boundaries/uniform-caps/uniform-cap-gluing/UniformCapRightWidthThree.json)
registers these four endpoints in namespace `N76RightWidthThree`:

- `right228_root_width_ne_three`
- `right228_phase_width_ne_three`
- `right228_root_width_ge_four`
- `right228_phase_width_ge_four`

Rotation is fixed to zero. Constant width is derived from all 228 original
transitions, including the closing transition from phase 227 to phase 0.
The theorem adds no constant-width, left-cap, First228 or global rank premise.

## Proof structure

The existing automatic-width theorem transfers the root length to every
actual phase. The root charge is parity-sensitive: its residue is 10 for
even width and 3 for odd width. Existing terminal constraints force the final
root cell to be 4 and the penultimate cell to be 1 or 10.

Those constraints rule out widths zero, one and two. At width three, the
charge restricts the root to `[0,1,4]`, `[11,1,4]` or `[9,10,4]`.
Exact original-window equalities propagate the first two possibilities to
a phase-four terminal mismatch; the third already contradicts the
phase-one collar. All equalities and contradictions are in the Lean source.

This supplies the width-four premise used by earlier actual-prefix results.
Width-four and width-five exclusions, complete cap exclusion, cap existence,
and a bridge to the actual 196 orbit remain separate obligations.
P196 remains unresolved.

## Actual verification

Native session **27575** completed with controller and verifier exit code 0.
The canonical verifier compiled one new module, ran one fresh official
kernel replay on its actual object, and checked all four endpoint inventories.
All 100 genuine dependency object/trace pairs remained byte-identical.
Dependency cache work receives no additional mathematical credit.

| Evidence | Identity |
| --- | --- |
| Accepted source Git blob | `2ff306d357a34b9e8073ab674c697b3d144c2d4c` |
| Accepted source SHA256 | `5efed40cb140ce6c403d9bdff9e4b2d64015703623151a23f842a2cef6ed5d90` |
| Actual object SHA256 | `37299a0dc55a3b99a86fe87d0631310185bb5a77edc142f61b27f14d0cb39925` |
| Actual trace SHA256 | `31e99754cf4cdf7075d1f654b09570f704ba0cfef1e116189505cdc9fe11393e` |
| Canonical report SHA256 | `47cd7ae98cbaa506f838fdfcefc80bf3e2d3001602e14b524fc94314fd78f16f` |
| Independent actual-review SHA256 | `b48a92ec77894bb8f255c7ebd1e7be21f78f3af5b7c212380d453e82acf8c4cb` |
| Whole invocation wall time | 11.344553423 seconds |
| Child CPU time | 9.733868 seconds |

The unchanged allowed axioms are `Classical.choice`, `Quot.sound` and
`propext`. The accepted source contains no `sorry`, `admit`,
custom axiom or native-decision bypass.

The [independent actual review](../../../reports/boundaries/uniform-caps/right-minimum-width-four/actual_review.json)
records the rehashed exports, unchanged dependencies, actual object and trace,
recomputed replay key, four axiom inventories and resource observations.
The [native handoff](../../../reports/boundaries/uniform-caps/right-minimum-width-four/native_handoff.json)
provides the complete retained preparation/result locators.

Complete native archive:
[P196_Right_Minimum_Width_Four_Native_Attempt03_000001.tar.gz](https://chatgpt.com/library?file_id=libfile_feeb3e7cb85c8191ad0ba8366819b48e&account_id=personal),
SHA256 `fe048f5be70d9f1520986012b3585e6524d8991f6c669cdfb25b5303600d69e4`.
Its 29 members include the original source, object, trace, replay ledger,
logs, report, manifest and review bindings.

## History and publication status

The earlier V3 invocation, native 51474, failed with three elaboration
errors and accepted no target. Its complete evidence remains in
[P196_Right_Minimum_Width_Four_Native_Attempt02_000001.tar.gz](https://chatgpt.com/library?file_id=libfile_e84a7a3f5b6481919050d1493666ac7b&account_id=personal).
V4 made seven reviewed proof-code edits without changing imports,
statements, options or endpoints. The historical pending note is preserved
in the actual input archive and Git blob
`97f8c7a6e6d31f0245669e26c316a029466b533b`.

This publication preserves the exact accepted source and registry bytes.
The original draft's offline metadata gate is retained in Git history.
Fresh publication gates ran in [GitHub Actions](https://github.com/taco-jpg/p196-algorithm/actions/runs/51902227119).
The [publication receipt](../../../reports/boundaries/uniform-caps/right-cap-publication-repair-20261225/receipt.json)
and [canonical verification report](../../../reports/boundaries/uniform-caps/right-cap-publication-repair-20261225/verification.json)
record the current checks. The final candidate is committed only after
catalog, reference, checkpoint, preservation and language checks pass
again on the final generated tree; its exact tree is bound in the run artifact.
The fresh publication gate adds no mathematical credit to the accepted proof.
