# First-I saved-edge-only analysis

Root prefix: [13,7,8,2,9]. This report uses only the 233 saved older rows and the 256 newly reviewed rows. It does not invoke the inverse calculator or the exploration producer.

## Result

One saved-edge analysis completed with 65 checks and zero failures. The available data contains 489 unique rows. From the selected root, 490 words are reachable: 276 rows are expanded through 522 saved edges, five declared closed words are stopping boundaries, and 209 words have no stored row.

The 276 expanded rows form 276 strongly connected components, with no cyclic component. This is a bounded statement about the inspected reachable saved graph, not a claim that unexplored continuations cannot contain cycles.

All 209 missing-row boundary words are exactly within the saved pending frontier, and every saved pending word is reachable. No shared target or shared frontier is crossed in this traversal.

## Finite empty-tree candidates

Forty-eight expanded rows have a finite saved predecessor tree whose leaves are stored empty rows. The counts by height are: height0=15, height1=12, height2=9, height3=7, height4=5. These are graph-derived candidate heights, not new Lean rank certificates or native-admitted exclusions.

The five height4 candidates are:

- [16,6,6,5,9]
- [16,6,6,14,18]
- [16,6,15,5,9]
- [16,6,15,5,18]
- [16,6,15,14,18]

All five are already present in the saved SixtyOne source. Their new empty descendants are recorded with exact row indices and saved-source pins in REPORT.json. No old inverse or certificate was replayed.

## Remaining root boundary

The selected root has the saved sole predecessor [6,13,13,10,14]. Its saved graph reaches both finite leaves and the 209 open boundary words. The root therefore has no finite empty-tree height in this analysis.

The maximum saved path length to any stopping boundary is10. This is a graph path length, not a numeric time or rank bound. The five declared closed stopping words are [15,16,15,4,9], [15,16,6,4,9], [3,6,16,14,16], [16,15,6,14,18], and [16,6,6,5,18]. Their metadata is used only to stop traversal; no numerical ranks are invented for them.

## Qualifications and custody

Finite-prefix predecessor relations overapproximate full words. A local graph cycle, had one been found, would not establish an actual orbit cycle. No actual-orbit realization or global first-I exclusion is asserted.

The exact input and checker were saved and wholly read before execution. The report and execution record were saved and wholly read afterward. The separate fixed source-table review is referenced without replay.

Inverse, explorer, builder, old-review, native and host executions are all zero. There were no source changes or analysis failures.
