# Discovery repair: frozen source delta review

**PASS for the bounded source delta. Execution remains unverified.** The source author confirmed final controller 和 plan hashes; no controller, Lean, checker, native probe, or numerical query was run by this reviewer.

| Artifact | SHA256 |
|---|---|
| `run_discovery_repair_bundle.py` | `db81445f53df3a91b5b437a10f35cba26219d23d36345d3e5ca817ef0ad6bdf4` |
| `DISCOVERY_REPAIR_PLAN.json` | `1db87628be865c252d42c5a96c64c012e26026efcf43d8262f51e42022418a16` |
| `controller.diff` | `960ba38deeaacac7e3743eb18b64dec5a27dc971e198df1a737625a03d7b0497` |
| `plan.diff` | `3eeb1530c3b2c68c72878824d7a0d213a6f42c1c143aba2392ec14b05d2c7020` |

The actual controller diff exactly matches the supplied frozen diff. Only the new plan path/hash, fresh output pointer, 和 reused Algebra target materialization change. The plan changes only `prospective_slot` to `UNASSIGNED` 和 the pointer path to `runtime/native009_discovery_repair/DISCOVERY_REPAIR_OUTPUT_POINTER.json`. All mathematical, import, tool, runtime, prerequisite, registry 和 endpoint pins are unchanged.

Only the reused Algebra target `.olean` takes the new copy branch. It opens the destination with exclusive creation, copies the protected bytes, rejects a symlink/non-file destination, 和 verifies object SHA256 `b18fc669690045aadf209512f5e107828d762fa5bfaa6631e5e96aee556dca4d`. The existing original-object preflight pin 和 per-stage target pin remain. Dependency entries retain their existing symlink behavior.

This correction addresses the observed discovery cause: `IO.FS.realPath` now leaves the target beneath the isolated search root, preserving its requested module-relative name. The original successful Algebra build is reused; its stage list still contains only missing replay 和 audit. Count 和 Cycle stages remain unchanged.

Exact unchanged source bytes preserve the aggregate 60-second deadline, 56-second native cutoff, cleanup reserve, pre-exec cutoff, fork/SIGALRM ownership handling, 2 GiB limit, one CPU, actual-output-filesystem disk guard, first-failure stop 和 receipt timestamps. No full closure audit was repeated.

The fresh pointer did not exist during review. The previous native009 run tree, original controller5ab/plan3204, prior reviews 和 protected mathematical files remain unchanged. This review supplies no native lease, route acceptance, replay result, audit result, or canonical acceptance. A successful corrected execution remains outstanding.
