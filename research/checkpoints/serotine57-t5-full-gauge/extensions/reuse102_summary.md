# Compatibility: exact later reuse map

Read-only inventory. No compilation, replay, restoration, cache query, ledger mutation, or archive extraction was performed.

| Set | Count | Actual condition |
|---|---:|---|
| Fresh57 import artifact |38| All source/object/trace hashes, current accepted keys, original per-object receipts and replay-log hashes match. |
| Researcher19 scoped objects |10| All source/object bytes and original compile/replay receipts match; original audit receipts match where declared. No Lake trace or canonical accepted key is declared for these objects. |
| Missing canonical object pairs |54| Exact accepted source hashes are available; no materialized matching object was found in /workspace/scratch. |

The source/object pairs are therefore48 available identities, not an already unified102-module cache. Researcher19's accepted33-input closure overlaps our38 in23 modules. All23 source hashes match;12 object hashes differ. Both accepted variants and their own receipts are retained in reuse102_map.json. This inventory does not assert contextual interchangeability or invent a trace/key for a scoped object.

The original compiler and checker receipt pins match: official Lean4.19 binary92c3d35b, official checker sourcee11f65c and binary4265f596.

## Exact reusable locations

- Fresh38: gauge/hosted_verify/attempt1/imports, immutable artifact17795473441 from run51653028348. bootstrapped-inputs.json SHA c502b1c447ba1f9f5dee335a52b0ba1243b7a9d8ca197c89080f3231918b1b26.
- Researcher19's P196.X07FourStep.{Templates,Source,Dynamics,Terminal,Complete}: /workspace/scratch/40601b1e08c0/p196/lean/P196/X07FourStep, with exact original receipts under research/checkpoints/serotine19-x07-fourstep and serotine19-x07-complete-accepted.
- Researcher19's EndpointAContinuation, EndpointFactorRigidity, LeadingResidue, EndpointANoReturn, EndpointAMinimal: /workspace/scratch/40601b1e08c0/x07-endpoint. Original receipts and raw logs are preserved under serotine19-x07-fourstep/endpoint_factor.
- Exact per-module source/object/trace/receipt paths, hashes, checks, and12 variant differences are in reuse102_map.json SHA 84926f4d42c586701dae6acdc371f479dd392bafdafadd23b1775ca7d06959e3.

## The11 shared future recovery imports

These belong to researcher19's separate later FirstReturn intake. Current OriginalThird uses its existing33 accepted pairs and restores NONE of these11. No scheduled recovery was started or duplicated by this inventory.

- `P196.X07GuardBridge.Complement`
- `P196.X07GuardBridge.Exit`
- `P196.PaperX07Rigidity.Padded`
- `P196.PaperX07Rigidity.Valuation`
- `P196.PaperX07Rigidity.SecondStep`
- `P196.PaperX07Rigidity.Scalars`
- `P196.PaperX07Rigidity.Blocks`
- `P196.PaperX07Rigidity.Arithmetic`
- `P196.PaperX07Rigidity.ThirdStep`
- `P196.PaperX07Rigidity.Canonical`
- `P196.PaperX07Rigidity.UReversal`

## Other43 missing canonical imports

- `P196.PaperX07NextExit.Blocks`
- `P196.PaperX07NextExit.Quotients`
- `P196.PaperX07Rigidity.VReversal`
- `P196.PaperX07Rigidity.Head`
- `P196.PaperX07Rigidity.Scale`
- `P196.PaperX07Rigidity.UElimination`
- `P196.PaperX07Rigidity.Minimality`
- `P196.PaperX07Rigidity.Main`
- `P196.PaperX07NextExit.Orbit`
- `P196.PaperX07NextExit.Main`
- `P196.PaperX07Renewal.Renewal`
- `P196.PaperX07PalindromicSources.Dynamics`
- `P196.PaperX07PalindromicSources.Realizations`
- `P196.PaperX07Predecessors.Definitions`
- `P196.PaperX07Predecessors.DigitArithmetic`
- `P196.PaperX07Predecessors.Inverse`
- `P196.PaperX07Predecessors.Certificates`
- `P196.PaperX07Predecessors.Paths`
- `P196.PaperX07Predecessors.Digits`
- `P196.PaperX07Predecessors.Borrow`
- `P196.PaperX07Predecessors.Windows`
- `P196.PaperX07Predecessors.Actual`
- `P196.PaperX07Predecessors.ShortTest`
- `P196.PaperX07Predecessors.BlockCuts`
- `P196.PaperX07Predecessors.ShortBlocks`
- `P196.PaperX07Predecessors.ShortRows`
- `P196.PaperX07Predecessors.ShortCertificates`
- `P196.PaperX07Predecessors.ShortSource`
- `P196.MovingCorridorFlux.Core`
- `P196.Agent102AffineScalar.Agent102RunDefs`
- `P196.Agent102AffineScalar.Agent102AffineArithmetic`
- `P196.PaperAffineRuns.Sums`
- `P196.PaperAffineRuns.Numeric`
- `P196.PaperX07Predecessors.PrecedingLength`
- `P196.PaperX07Predecessors.History`
- `P196.PaperX07Predecessors.Restarts`
- `P196.PaperX07Predecessors.ExitExistence`
- `P196.PaperX07Predecessors.Constructed`
- `P196.PaperX07Predecessors.DoublingSource`
- `P196.PaperX07Predecessors.Main`
- `P196.PaperX07PalindromicSources.Prefix`
- `P196.PaperX07PalindromicSources.LiteralPrefix`
- `P196.PaperX07PalindromicSources.Main`

The minimal missing-source graph root is `P196.PaperX07PalindromicSources.Main`. That is a dependency fact, not a restoration authorization or a claim that the11 shared inputs are available. Any later restoration must coordinate one owner and preserve reusable exact objects/receipts; it must not repeat19's later recovery.

Search boundary:12,222 materialized .olean paths were inspected by filename in /workspace/scratch. No old cache miss was retried, and no additional archive census was performed. The failed transport call started no process; the resumed byte checks completed successfully after reconnect.
