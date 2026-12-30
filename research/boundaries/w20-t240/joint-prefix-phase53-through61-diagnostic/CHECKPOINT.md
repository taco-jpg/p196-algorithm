# Joint original prefix53 through61

Status: COMPUTATIONAL RESULT with corresponding Lean-verified necessary support at eae1efde.

Conditioned on initial second y in{10,14}, test every z in0..18 in[12,y,z], under eight original shared partialEdgeB edges and all head guards. The independently indexed starts53,133,213 use lengths3,3,3,3,2,2,2,2,1. Exactly14pairs survive: y10 with z in[0,1,2,4,5,6,7], or y14 with z in[10,11,12,14,15,16,17]. Counts38,76,82,122,70,92,94,150,14;1448attempts peroffset. The diagnostic ran once; representative paths do not determine every inward carry.

Reproduction: invoke inspectJointPrefix53to61 in inspect-prefix.js on input-leftRows.json. Exact output is result.json. This is a newjoint8edge calculation, not a repeat of the53 or57 unary checks. The accepted actual consumer retains original capsB,width>=3 and reuses the accepted caps_second_domain. Original eae1efde/run51581376289 passed2fresh official replays and3endpoint audits; its subsequent publication-reference failure did not invalidate those proofs. No row-period equality or chosen suffix is permitted.

mask-comparison.json records the read-only old-root comparison. Its12outer-third values all remain; the14newpairs eliminate12crosspairs from the old24pair unaryproduct perlap. That is not a measured propagation/solver improvement, and the full original network may already imply these exclusions. No query or model change occurred.

Root owns computation and gate publication; route_audit owns the distinct Lean-only finite/actual draft. Coordination: issue481 comment8030977999;494839 owns backward45..53 and must not be duplicated.

## Canonical scope and saved replay

The accepted [finite interface](../../../lean/P196/W20ScalarT240/OuterJoint53To61Finite.lean) and [actual-cap consumer](../../../lean/P196/W20ScalarT240/OuterJoint53To61.lean) belong to the [three-endpoint registry](../../../lean/registry.d/W20ScalarT240OuterJoint53To61.json). The [current report](../../../reports/W20ScalarT240OuterJoint53To61.md) distinguishes the necessary pair restriction from this external diagnostic's exact survivor census and representative paths. In particular, registered necessity does not itself prove a converse for every retained pair or the JavaScript-to-Lean correspondence.

The [input](input-leftRows.json), [source](inspect-prefix.js), [complete saved result](result.json) and [mask comparison](mask-comparison.json) are retained. To reproduce deliberately from the repository root, without treating reproduction as a fresh proof:

```sh
node - <<'JS'
const fs = require('fs');
const vm = require('vm');
const folder = 'research/checkpoints/4363-joint-prefix53/';
const context = {};
vm.runInNewContext(fs.readFileSync(folder + 'inspect-prefix.js', 'utf8'), context);
const rows = JSON.parse(fs.readFileSync(folder + 'input-leftRows.json', 'utf8'));
process.stdout.write(JSON.stringify(context.inspectJointPrefix53to61(rows), null, 2) + '\n');
JS
```

The old mask excludes the newly retained third values 0 and 17. Thus the intersection with its 24-pair unary product contains 12 pairs; the full necessary relation has 14. No diagnostic was rerun for this organization update.
