# Inactive Remaining ancestry gate

Status: source frozen; original Growing receipt bound; workflow template inactive. Remaining still requires its own strict native acceptance.

The gate targets one new module, `P196.Prefix10176.RemainingPredecessorFourth`, with two endpoints:

- `physical_6314_predecessor_fourth_cases`
- `physical_689_predecessor_fourth_cases`

The source is `7114-remaining-ancestry/RemainingPredecessorFourth.lean.txt`, 7055 bytes, SHA256 `9d0d3f2cdadf099b4b3e2f3d5be634ae76c4d681be994639a990f7528f697d60`. Its imported audit is 2695 bytes, SHA256 `68f2e7781651fb8b0fa0f17d1f9b8c08f1b3f19915943238e62e3c40bc21f932`. Both examples contain the complete expected types. The full type text is also preserved in `static-review.json`.

## Exact dependency scope

Only three accepted project objects enter the new module's object directory:

| Module | Selected original evidence members |
| --- | ---: |
| `P196.Foundations.LychrelDigitSums` | 4 |
| `P196.Prefix10171.Branch1279.PhysicalTransport` | 16 |
| `P196.Prefix10176.GrowingPredecessorFourth` | 14 |
| Total | 34 |

Growing directly imports PhysicalTransport, which directly imports Foundation. The source/audit admission checks retain this closure. No old module is rebuilt or replayed. The only new proof stages are Remaining compile, replay of that same object, 和 imported full-type audit.

Growing's producer was the original two-module/four-endpoint gate at commit `6c8806568da1a5ccd47e4f3f9e254bdfab9dbc73`, run `51678482564`, job `159747842035`, artifact `17805512113`. Its report states global two-module/four-endpoint success with four accepted producer imports. `load_accepted_growing` validates that complete report context while selecting only Growing's source, object, audit, three stage receipts, six raw streams, result, 和 runtime: 14 members. FourthChain7114 is a producer peer, with its status retained in the original global report; it is not an import of Remaining.

The actual Growing object is 820824 bytes, SHA256 `d87c3d1732ac68060dc0a7a61506a965da4d7429575f4fbcde04a8644840bc9d`. Compile, replay, 和 audit all returned zero with that object identity. No Growing trace or accepted-key record exists; those fields remain null.

The portable original-evidence carrier is `accepted-51678482564/proof-evidence.zip`, 958891 bytes, SHA256 `4f2f33377d7db1d0be1f1352b7dd097a40edb877200ba990841cc229d1d9f2c9`, Git blob `4a3f172771af7e0e654591526019e60479a0900c`, published at commit `173a2ac325fefae5c90e3fba01ecb29dd22607ec` / tree `0e38c6b43623987b98071ce340e7853b1562f7b6`. All 14 selected members were compared directly with the full original artifact, 12034358 bytes, SHA256 `e818fb7ecb37d747194dee14a19e950e24b9fb445982d47ba8d8c5eda52aed1e`.

## Execution policies

The stage runner, resource limits, runtime identity checks, endpoint axiom parser, frozen-input checks, collection, 和 old 20-member intake functions remain unchanged from `fourth-chain-gate`. Lean flags remain `-j1 -s65536 -DwarningAsError=true -DautoImplicit=false -DElab.async=false`; the checker cache identity 和 toolchain remain pinned. New success requires exactly one compile, one replay, 和 one imported audit, with two endpoint axiom reports.

`workflow.yml.txt` is an inactive template. No workflow was written under `.github/workflows`, no ref was changed, 和 no Lean/checker process was invoked during preparation. Original Foundation/Transport archive carriers are absent locally, so full local preflight was not claimed. The actual Growing receipt loader did run successfully without any native proof execution.

`build_scaffold.py` records generation from the pinned prior gate 和 original artifact. It expects the full original artifact at `/tmp/r89-fourth-chain-original.zip`; that support script is not called by the workflow. `review_scaffold.py` records the scoped review; its local helper fallback came from `/tmp/r89-fourth-gate-review-inputs.json`. Runtime CI uses the original pinned repository helper 和 receipts directly.
