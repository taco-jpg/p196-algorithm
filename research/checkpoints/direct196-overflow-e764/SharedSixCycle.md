# Saved width-six projected cycles

Status: the fixed saved edges pass the existing Python forward map.
The new Lean closed checks and their four public endpoints are pending the
canonical hosted gate. No local Lean build or predecessor query was run.

## Exact finite witnesses

The coefficient prefixes use ordinary integers, with binary shorthand
101000, 101001 and 110000 standing for eleven times each displayed bit.

| Target | Entry edges | Cycle root | Cycle edges |
|---|---:|---|---:|
| [11,0,11,0,0,0] | 84 | [2,13,9,11,15,14] | 42 |
| [11,0,11,0,0,11] | 84 | [2,13,9,11,15,14] | 42 |
| [11,11,0,0,0,0] | 217 | [2,10,13,0,9,16] | 94 |

The first two entries have a shared 77-edge suffix. That suffix is stored
once. There are 444 stored segment edges including the two distinct cycles.
Every destination word has six coefficients in 0..18 and positive first
coefficient. Each edge includes an inlet in {0,1} satisfying the unchanged
forward-prefix equation; a matching saved predecessor row was also retained
in the original archive. No new inverse row was evaluated.

## Lean interface and scope

The module is P196.Direct196Overflow.SharedSixCycle. Its public endpoints are:

- entries_checked: exact entry walks, endpoint words, width and lengths.
- cycles_checked: exact closed walks, width and lengths.
- long_paths: the corresponding BackPath (LongEdge 6) statements.
- cycle_repetitions: any specified finite repetition count, using the existing
  Agent117.backPath_trans and Agent117.backPath_cycle_pow theorems directly.

The accepted SharedFiveCycle source at de08810b772a64bbcb624002c605e3832b0c9cc4 has blob
9a017deb117a957a6f4d6ca32eede808b4b64db8. The only prerequisite change is to make its existing
as_long theorem public: replacement blob 11543f2455cd09212f93d3fd85178aacb268f091. Its statement
and proof are unchanged. The new module imports and uses that bridge.

The projected inlet may be chosen separately at every edge. These certificates
do not supply a coherent full-word center, exact finite-width short crossings,
an ordinary decimal orbit, an infinite ordinary ancestry, or a conclusion
about the truth of P196. They preserve the precise finite-path obstruction
available from the already saved cycles.

## Provenance

Root archive: research/direct196_predecessors_e764/four_sixth_column_branches.json.gz

- Git blob: 50dae0423caa45b56da8a3668cc265ae1cf3f906
- SHA256: 451207f13f6cae0bcc1b36fc9e2bf1670097bc662efc62f97332cfd5a18be810
- Uncompressed SHA256: f26d95b7ee3d6affd1a498b9369ff361d7fba0f8283dcfb5301890f2ec011aad
- Selected probes: 0 and 1 only.

Sibling archive: research/direct196_overflow_e764/prefix1100_sixth_probe.json.gz

- Git blob: 0ab38d31600abc4ca42c71f1f699b568a7a829df
- SHA256: 6a29f702dcd9f8c3ed9e6496b4d5c510cfb0268501c8749871ca703424354adf
- Uncompressed SHA256: 54a522aaf2eb4fdbb65019432723996cd9320eaeadd7f0c0014cdfec2bde1ee4
- Selected probe: 0 only.

The existing forward/pack helper has SHA256 7eef63922e49beb8eebf08f67219a037378d5fffb3cd4fda9c810264a4d332a3.
Both archives are read without mutation; the complete saved rows stay intact.
The smaller witness JSON contains all selected paths, both valid-inlet lists
where applicable, the chosen inlets and the exact packed Lean data.

## Reproduction

From the repository root:

    python research/direct196_overflow_e764/extract_shared_six_cycle.py

The defaults resolve relative to the script. Optional --root-data,
--sibling-data, --forward-helper and --out-dir parameters support other local
locations. Source and helper hashes are checked before extraction.
The command writes SharedSixCycle.lean, shared_six_cycle_witness.json,
SharedSixCycle.md and shared_six_cycle_manifest.json in the selected directory.
All outputs are deterministic. The source manifest is an encoding receipt,
not a Lean compilation or official replay receipt.
