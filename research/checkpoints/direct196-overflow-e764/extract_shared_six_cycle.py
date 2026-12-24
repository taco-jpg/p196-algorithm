#!/usr/bin/env python3
"""Encode only the three saved width-six cycle witnesses.

This reads existing probe output and applies the existing two-inlet forward
map to its fixed edges. It never invokes a predecessor query or graph search.
The generated Lean module uses the accepted walk checker and exact-width
bridge; its new closed checks remain pending until the canonical Lean gate.
"""
import argparse
import gzip
import hashlib
import json
import runpy
from pathlib import Path

ROOT_RAW_SHA256 = "f26d95b7ee3d6affd1a498b9369ff361d7fba0f8283dcfb5301890f2ec011aad"
SIBLING_RAW_SHA256 = "54a522aaf2eb4fdbb65019432723996cd9320eaeadd7f0c0014cdfec2bde1ee4"
HELPER_SHA256 = "7eef63922e49beb8eebf08f67219a037378d5fffb3cd4fda9c810264a4d332a3"
ACCEPTED_SOURCE = "de08810b772a64bbcb624002c605e3832b0c9cc4"
ACCEPTED_FIVE_BLOB = "9a017deb117a957a6f4d6ca32eede808b4b64db8"
PUBLIC_FIVE_BLOB = "11543f2455cd09212f93d3fd85178aacb268f091"
TARGETS = [[11, 0, 11, 0, 0, 0],
           [11, 0, 11, 0, 0, 11],
           [11, 11, 0, 0, 0, 0]]


def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def source_json(path, expected_sha256, published_path):
    stored = path.read_bytes()
    raw = gzip.decompress(stored) if path.suffix == ".gz" else stored
    assert hashlib.sha256(raw).hexdigest() == expected_sha256, str(path)
    return json.loads(raw), {
        "published_path": published_path,
        "storage_git_blob": git_blob(stored),
        "storage_sha256": hashlib.sha256(stored).hexdigest(),
        "storage_bytes": len(stored),
        "uncompressed_sha256": expected_sha256,
        "uncompressed_bytes": len(raw),
    }


def main():
    here = Path(__file__).resolve().parent
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--root-data", type=Path,
                   default=here.parent / "direct196_predecessors_e764" /
                   "four_sixth_column_branches.json.gz")
    p.add_argument("--sibling-data", type=Path,
                   default=here / "prefix1100_sixth_probe.json.gz")
    p.add_argument("--forward-helper", type=Path,
                   default=here / "extract_shared_four_cycle.py")
    p.add_argument("--out-dir", type=Path, default=here)
    args = p.parse_args()
    root_data, root_pin = source_json(
        args.root_data, ROOT_RAW_SHA256,
        "research/direct196_predecessors_e764/four_sixth_column_branches.json.gz")
    sibling_data, sibling_pin = source_json(
        args.sibling_data, SIBLING_RAW_SHA256,
        "research/direct196_overflow_e764/prefix1100_sixth_probe.json.gz")
    helper_raw = args.forward_helper.read_bytes()
    assert hashlib.sha256(helper_raw).hexdigest() == HELPER_SHA256
    helper = runpy.run_path(str(args.forward_helper))
    forward, pack = helper["forward"], helper["pack"]

    # Select precisely the already assigned saved roots, with no expansion.
    probes = root_data["probes"][:2] + sibling_data["probes"][:1]
    assert [p["root"] for p in probes] == TARGETS
    assert all(p["status"] == "COMPUTED_CYCLE" and not p["capped"] for p in probes)
    cycles = [p["cycle"] for p in probes]
    assert cycles[0] == cycles[1]
    assert [len(c) - 1 for c in cycles] == [42, 42, 94]
    assert all(c[0] == c[-1] for c in cycles)
    entries = [
        p["entry_stack"][:p["entry_stack"].index(c[0]) + 1]
        for p, c in zip(probes, cycles)
    ]
    assert [len(e) - 1 for e in entries] == [84, 84, 217]
    assert [e[0] for e in entries] == TARGETS

    # Verify provenance by membership in the saved rows, never by recomputing
    # an inverse row. The Lean certificate itself checks the forward equation.
    for p, entry, cycle in zip(probes, entries, cycles):
        saved_rows = {tuple(row["word"]): row["predecessors"] for row in p["rows"]}
        for words in (entry, cycle):
            for target, source in zip(words, words[1:]):
                assert source in saved_rows[tuple(target)], (target, source)

    cut = 0
    for i, (a, b) in enumerate(zip(entries[0], entries[1])):
        if a != b:
            cut = i + 1
    assert cut == 7 and entries[0][cut:] == entries[1][cut:]
    parts = {
        "lead0": entries[0][:cut + 1],
        "lead1": entries[1][:cut + 1],
        "tailA": entries[0][cut:],
        "entry2": entries[2],
        "cycleA": cycles[0],
        "cycleB": cycles[2],
    }
    encoded = {}
    for name, words in parts.items():
        pairs, choices = [], []
        for target, source in zip(words, words[1:]):
            assert len(target) == len(source) == 6
            assert source[0] > 0 and all(0 <= a < 19 for a in source)
            ports = [e for e in (0, 1) if forward(source, e) == target]
            assert ports, (name, target, source)
            pairs.append([source, ports[0]])
            choices.append(ports)
        encoded[name] = {
            "words": words, "pairs": pairs, "valid_inlets": choices,
            "packed": list(map(pack, pairs)),
        }
    assert sum(len(v["pairs"]) for v in encoded.values()) == 444

    witness = {
        "status": "fixed saved paths; Python forward checks passed; Lean gate pending",
        "scope": "finite projected BackPath witnesses, not coherent ordinary orbits",
        "accepted_semantics_commit": ACCEPTED_SOURCE,
        "accepted_shared_five_blob": ACCEPTED_FIVE_BLOB,
        "public_bridge_shared_five_blob": PUBLIC_FIVE_BLOB,
        "public_bridge_change": "remove private from unchanged as_long theorem only",
        "source_archives": [root_pin, sibling_pin],
        "forward_helper_sha256": HELPER_SHA256,
        "forward_helper_git_blob": git_blob(helper_raw),
        "selected_probe_indices": {"root_data": [0, 1], "sibling_data": [0]},
        "relation": "SevenColumnProjection.forwardPrefix / LongEdge 6",
        "targets": TARGETS,
        "cycle_roots": [c[0] for c in cycles],
        "entry_lengths": [84, 84, 217],
        "cycle_lengths": [42, 42, 94],
        "common_first_two_entry_suffix_edges": 77,
        "stored_segment_edges": 444,
        "parts": encoded,
    }

    lean = """import P196.Direct196Overflow.SharedFiveCycle

/-! Exact fixed walks from the saved width-six probes. The first two roots
share a forty-two-edge cycle; the third reaches a ninety-four-edge cycle.
Only recorded entry and cycle edges are encoded. Each projected edge retains
its own checked inlet. No coherent ordinary-orbit realization is asserted. -/
namespace Direct196Overflow.SharedSixCycle
open SevenColumn SevenColumn.Certificate Agent117
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def target (i : Fin 3) : List Nat :=
  if i.val=0 then [11,0,11,0,0,0]
  else if i.val=1 then [11,0,11,0,0,11]
  else [11,11,0,0,0,0]

def cycleRoot (i : Fin 3) : List Nat :=
  if i.val<2 then [2,13,9,11,15,14] else [2,10,13,0,9,16]

"""
    for name, part in encoded.items():
        lean += "def " + name + "Data : List Nat := " + str(part["packed"]) + "\n"
    lean += """
def entryData (i : Fin 3) : List Nat :=
  if i.val=0 then lead0Data ++ tailAData
  else if i.val=1 then lead1Data ++ tailAData
  else entry2Data
def entry (i : Fin 3) : List (List Nat × Nat) :=
  (entryData i).map (unpack 6)
def cycle (i : Fin 3) : List (List Nat × Nat) :=
  (if i.val<2 then cycleAData else cycleBData).map (unpack 6)

/-- The saved entry edges, endpoint words, widths and exact lengths. -/
theorem entries_checked :
    ∀ i : Fin 3,
      walkOK ((target i,0)::entry i)=true ∧
      ((entry i).getLastD (target i,0)).1=cycleRoot i ∧
      (target i).length=6 ∧
      (entry i).length=(if i.val<2 then 84 else 217) := by
  decide +kernel

/-- Both recorded cycles close at the exact word and retain width six. -/
theorem cycles_checked :
    ∀ i : Fin 3,
      walkOK ((cycleRoot i,0)::cycle i)=true ∧
      ((cycle i).getLastD (cycleRoot i,0)).1=cycleRoot i ∧
      (cycleRoot i).length=6 ∧
      (cycle i).length=(if i.val<2 then 42 else 94) := by
  decide +kernel

/-- The unchanged accepted exact-width bridge is reused from SharedFiveCycle.
These are paths in the fixed-width inverse abstraction. -/
theorem long_paths (i : Fin 3) :
    BackPath (LongEdge 6) (if i.val<2 then 84 else 217) (target i) (cycleRoot i) ∧
    BackPath (LongEdge 6) (if i.val<2 then 42 else 94) (cycleRoot i) (cycleRoot i) := by
  have he := entries_checked i
  have hc := cycles_checked i
  have hentry := SharedFiveCycle.as_long
    (walkOK_sound (entry i) (target i) 0 he.1) he.2.2.1
  rw [he.2.1,he.2.2.2] at hentry
  have hcycle := SharedFiveCycle.as_long
    (walkOK_sound (cycle i) (cycleRoot i) 0 hc.1) hc.2.2.1
  rw [hc.2.1,hc.2.2.2] at hcycle
  exact ⟨hentry,hcycle⟩

/-- Any specified finite number of repetitions follows from the existing
generic cycle-power theorem. This supplies no actual-orbit realization. -/
theorem cycle_repetitions (i : Fin 3) (n : Nat) :
    BackPath (LongEdge 6)
      ((if i.val<2 then 84 else 217) + n*(if i.val<2 then 42 else 94))
      (target i) (cycleRoot i) :=
  backPath_trans (long_paths i).1 (backPath_cycle_pow (long_paths i).2 n)

#print axioms entries_checked
#print axioms cycles_checked
#print axioms long_paths
#print axioms cycle_repetitions
end Direct196Overflow.SharedSixCycle
"""
    args.out_dir.mkdir(parents=True, exist_ok=True)
    data_path = args.out_dir / "shared_six_cycle_witness.json"
    lean_path = args.out_dir / "SharedSixCycle.lean"
    report_path = args.out_dir / "SharedSixCycle.md"
    data_path.write_text(json.dumps(witness, indent=2) + "\n", encoding="utf-8")
    lean_path.write_text(lean, encoding="utf-8")
    report = f"""# Saved width-six projected cycles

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
coefficient. Each edge includes an inlet in {{0,1}} satisfying the unchanged
forward-prefix equation; a matching saved predecessor row was also retained
in the original archive. No new inverse row was evaluated.

## Lean interface and scope

The module is P196.Direct196Overflow.SharedSixCycle. Its public endpoints are:

- entries_checked: exact entry walks, endpoint words, width and lengths.
- cycles_checked: exact closed walks, width and lengths.
- long_paths: the corresponding BackPath (LongEdge 6) statements.
- cycle_repetitions: any specified finite repetition count, using the existing
  Agent117.backPath_trans and Agent117.backPath_cycle_pow theorems directly.

The accepted SharedFiveCycle source at {ACCEPTED_SOURCE} has blob
{ACCEPTED_FIVE_BLOB}. The only prerequisite change is to make its existing
as_long theorem public: replacement blob {PUBLIC_FIVE_BLOB}. Its statement
and proof are unchanged. The new module imports and uses that bridge.

The projected inlet may be chosen separately at every edge. These certificates
do not supply a coherent full-word center, exact finite-width short crossings,
an ordinary decimal orbit, an infinite ordinary ancestry, or a conclusion
about the truth of P196. They preserve the precise finite-path obstruction
available from the already saved cycles.

## Provenance

Root archive: research/direct196_predecessors_e764/four_sixth_column_branches.json.gz

- Git blob: {root_pin['storage_git_blob']}
- SHA256: {root_pin['storage_sha256']}
- Uncompressed SHA256: {ROOT_RAW_SHA256}
- Selected probes: 0 and 1 only.

Sibling archive: research/direct196_overflow_e764/prefix1100_sixth_probe.json.gz

- Git blob: {sibling_pin['storage_git_blob']}
- SHA256: {sibling_pin['storage_sha256']}
- Uncompressed SHA256: {SIBLING_RAW_SHA256}
- Selected probe: 0 only.

The existing forward/pack helper has SHA256 {HELPER_SHA256}.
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
"""
    report_path.write_text(report, encoding="utf-8")
    produced = [lean_path, data_path, report_path, Path(__file__).resolve()]
    manifest = {
        "status": "source encoding complete; Lean gate pending",
        "required_public_bridge_blob": PUBLIC_FIVE_BLOB,
        "entry_edges": [84, 84, 217],
        "cycle_edges": [42, 42, 94],
        "fixed_segment_edges": 444,
        "printed_endpoints": [
            "Direct196Overflow.SharedSixCycle.entries_checked",
            "Direct196Overflow.SharedSixCycle.cycles_checked",
            "Direct196Overflow.SharedSixCycle.long_paths",
            "Direct196Overflow.SharedSixCycle.cycle_repetitions",
        ],
        "files": [
            {"filename": path.name, "bytes": len(raw),
             "sha256": hashlib.sha256(raw).hexdigest(), "git_blob": git_blob(raw)}
            for path in produced for raw in [path.read_bytes()]
        ],
    }
    (args.out_dir / "shared_six_cycle_manifest.json").write_text(
        json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(manifest, indent=2))


if __name__ == "__main__":
    main()
