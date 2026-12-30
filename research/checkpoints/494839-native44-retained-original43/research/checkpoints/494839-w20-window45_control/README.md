# Frozen354 application of the phase45 triple relation

Status: completed computational application control. The mathematical input is the necessary `W20ScalarT240.PrefixWindow45.caps_phase45_triples` relation for accepted original cap cycles of width at least4. Its canonical proof status is managed by the parent. This script does not certify the JavaScript bitmask serializer or the physical propagator in Lean.

## Fixed scope

The original width23, period240 model and frozen frontier come from `taco-jpg/p196-algorithm` at `35434c6bac9717442ae5c30a4f0a1375dd28b376`. The exact same original X variables are used: `X[t][j]=23*t+j`, with bit v meaning coefficient v. Only the necessary relation on the first three coefficients at original rows45,125,205 is added. The three rows remain independent. No row rotation, reversed columns, phase80 equality, joint44 cuts, DFS, new branch choice, current/live cursor assumption, or producer edit is used.

The input arrays are the already saved `results/root/baseline-domains.json` and `results/cursor/baseline-domains.json` in the earlier mod11 control. They are checked against the original frozen root and deepest restored frame. That frame is BEFORE its next alternative:18 existing ancestor decisions,19 frames, next5. `checkpoint.json` is a separate retired width11 artifact and is not the cursor input.

`control.js` parses the literal21 tuples directly from the saved Lean definition `triples45`, checks tuple length/range/uniqueness, intersects each with the actual three domain masks, then calls the byte-identical `propagateJoined` on a clone. Table filtering and unchanged physical propagation alternate to a fixed point. All original16800 physical constraints and whole-strip support remain present. No branching function is called.

## Results

Both original snapshots reach a consistent fixed point. Each gains exactly45 value removals across12 variables:36 coefficient values and9 low-digit values. The two snapshots have identical changed-variable masks. No variable becomes a singleton and neither head branch is eliminated.

For each independently indexed t in45,125,205:

| Variable | Original mask | Final mask | Values removed | Origin |
| --- | ---: | ---: | --- | --- |
| X[t][2] |131071|95965|1,5,8,11,15|21-triple relation |
| X[t+1][2] |524287|324595|2,3,10,11,16,17|unchanged physical propagation |
| X[t+2][2] |24278|24262|4|unchanged physical propagation |
| U[t][2] |1023|733|1,5,8|unchanged physical propagation |

The first relation pass removes15 values; its physical closure removes30 more. The second relation pass removes zero values, proving the reached arrays are a fixed point of this combined control. This is an application measurement, not a proof of impossibility or a full cap witness.

| Snapshot | All values before | All values after | X values before | X values after |
| --- | ---: | ---: | ---: | ---: |
| frozen root |195666|195621|83111|83075|
| saved cursor |185822|185777|78417|78381|

The original cursor remains nodes103, failures71, frames19, next5. All input bytes and saved baseline bytes are checked unchanged. Each output still has all240 scalar tail units,120 odd pre-tail units, and120 clock-one last-high-digit units.

## Exact artifacts

- `control.js`: executed source; no imports are edited.
- `results/receipt.json`: all input/source pins, runtime, domain statistics, round receipts, compact array hashes, cursor preservation.
- `results/relation.json`: exact Lean-parsed21 tuples, source hash, original phases.
- `results/{root,cursor}/input-domains.json`: exact input arrays.
- `results/{root,cursor}/after-domains.json`: exact fixed-point arrays.
- `results/{root,cursor}/round-0-table.json`: exact tuple support and masks for each actual row.
- `results/{root,cursor}/round-0-physical-changes.json`: all induced removals.
- `results/{root,cursor}/round-1-table.json`: unchanged final tuple supports.
- `results/{root,cursor}/all-domain-changes.json`: exact12-variable deltas.
- `MANIFEST.json`: byte hashes of every new artifact, excluding the manifest itself.

## Reproduction

Run `node control.js` with `P196_FROZEN_CONTROL` pointing to the earlier immutable mod11-control directory and `P196_PREFIX_SOURCE` pointing to the saved Lean module directory containing `PrefixWindow45.lean` and `PrefixWindowCaps.lean`. Defaults are the original local paths. The receipt pins every imported source and input, including original Git blob identifiers from the frozen audit. Reproduction must use those exact sources and arrays; the current producer cursor is not interchangeable.

The formal snapshot recorded when this control ran was `4c7d491d74c898c2ed516db6347c0a9f6c1480ca`. Any later parent gate receipt supersedes only the proof-status note; the exact tuple table and computational source pins remain recorded here.
