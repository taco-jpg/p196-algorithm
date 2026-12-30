# Research table exporters

## Scalar cap, period 240: prefix windows and temporal edges

These five current Lean IO exporter sources live together under the mathematical subject [scalar cap, period 240](scalar-cap-240/). They import the existing scalar-cap modules and emit explicit JSON tables. They remain .lean.txt source tools outside the registered proof set. A table export is not an additional theorem or a new verified certificate.

| Exported table | Source |
| --- | --- |
| Phase-45 triples and four-prefix domain | [Phase-45 triples](scalar-cap-240/export-phase45-triples.lean.txt) |
| Independent forward-prefix window rows | [Forward prefix windows](scalar-cap-240/export-forward-prefix-windows.lean.txt) |
| Derived minimum-width prefix profiles | [Prefix width profiles](scalar-cap-240/export-prefix-width-profiles.lean.txt) |
| Refined temporal edges | [Refined temporal edges](scalar-cap-240/export-refined-temporal-edges.lean.txt) |
| Retained temporal edges | [Retained temporal edges](scalar-cap-240/export-retained-temporal-edges.lean.txt) |

To reproduce an export, use the pinned project toolchain and build the imported Lean modules. Copy the selected .lean.txt source to a temporary .lean file outside the proof tree and run it under the project's Lake environment. The source bytes and original path are recorded in the [preservation receipt](../../docs/audit/preservation_changes.json); earlier historical provider reviews remain unchanged. This relocation does not rerun any export or establish compilation.
