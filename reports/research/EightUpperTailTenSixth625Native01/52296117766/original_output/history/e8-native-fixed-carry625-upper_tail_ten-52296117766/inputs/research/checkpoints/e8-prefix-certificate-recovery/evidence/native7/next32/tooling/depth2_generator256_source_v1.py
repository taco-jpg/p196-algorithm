#!/usr/bin/env python3
"""Emit bounded Lean production blocks; never evaluate a certificate predicate."""
from pathlib import Path
import argparse, hashlib, json, os, re

DATA_SHA256 = "0774f49dca6f1cfadfc37f778c6ee0ccc9b7221d6bc716508068d63351eebf74"
DATA_BYTES = 1884894
PRODUCTION_SHA256 = "556a4bf505cd3932eebf7f9c3642466615f3d6b9279a9f2cbf6fad6eaccfedc4"
PRODUCTION_BYTES = 4684
LIMITS = {"source": 219488, "retained": 4156}
MAX_BLOCK_COUNT = 256
MAX_NEW_BLOCKS = 32

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def read_pinned(path, expected, size=None):
    path = Path(path).absolute()
    assert path.is_file() and not path.is_symlink()
    raw = path.read_bytes()
    assert sha(raw) == expected
    assert size is None or len(raw) == size
    return raw

def block(value):
    fields = value.split(":")
    assert len(fields) == 3 and fields[0] in LIMITS
    assert all(re.fullmatch(r"[0-9]+", x) for x in fields[1:])
    kind, start, count = fields[0], int(fields[1]), int(fields[2])
    assert 0 < count <= MAX_BLOCK_COUNT
    assert 0 <= start < LIMITS[kind] and start + count <= LIMITS[kind]
    return kind, start, count

def identity(kind, start, count):
    label = ("Source" if kind == "source" else "Retained")
    stem = label + f"{start:06d}Count{count:06d}"
    module = "P196.NeutralNineCap.DepthTwoProduction." + stem
    theorem = "NeutralNineCap.DepthTwoProduction." + stem + ".valid"
    return stem, module, theorem

def render(kind, start, count):
    stem, module, theorem = identity(kind, start, count)
    check = "sourceCheck" if kind == "source" else "retainedCheck"
    text = f"""import P196.NeutralNineCap.EightBulkDepthTwoProduction

/-! Proposed production interval [{start},{start+count}). This is a new finite proof
obligation, not an evaluation result. Once checked, later assemblies
must import valid and must not re-run this interval. -/
namespace NeutralNineCap.DepthTwoProduction.{stem}

open P196.PackedRankData
open NeutralNineCap.EightBulkDepthTwoProduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

private theorem checked :
    rangeCheck {check} {start} {count}=true := by
  decide +kernel

theorem valid : ValidRange {check} {start} {count} :=
  rangeCheck_sound _ _ _ checked

#print axioms valid
end NeutralNineCap.DepthTwoProduction.{stem}
"""
    return text.encode()

def overlaps(a, b):
    return (a[0] == b[0] and
            max(a[1], b[1]) < min(a[1]+a[2], b[1]+b[2]))

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data-source", required=True)
    parser.add_argument("--production-source", required=True)
    parser.add_argument("--block", action="append", required=True,
                        help="source:START:COUNT or retained:START:COUNT; count at most256")
    parser.add_argument("--out", required=True)
    parser.add_argument("--reuse-manifest")
    parser.add_argument("--reuse-sha256")
    args = parser.parse_args()
    assert not __import__("sys").flags.optimize
    data = read_pinned(args.data_source, DATA_SHA256, DATA_BYTES)
    production = read_pinned(args.production_source, PRODUCTION_SHA256, PRODUCTION_BYTES)
    assert data.startswith(b"import P196.PackedRankData\n")
    assert b"namespace NeutralNineCap.RankDataRecovered.Depth2\n" in data
    assert b"def n : Nat := 219488\n" in data and b"def k : Nat := 4156\n" in data
    assert 1 <= len(args.block) <= MAX_NEW_BLOCKS
    proposed = [block(x) for x in args.block]
    assert len(set(proposed)) == len(proposed)
    assert bool(args.reuse_manifest) == bool(args.reuse_sha256)
    reused, prior_pin = [], None
    if args.reuse_manifest:
        old_raw = read_pinned(args.reuse_manifest, args.reuse_sha256)
        old = json.loads(old_raw)
        assert old["schema"] == "e8-depth2-production-blocks-v1"
        assert old["data"]["sha256"] == DATA_SHA256
        assert old["production"]["sha256"] == PRODUCTION_SHA256
        prior_pin = {"sha256": sha(old_raw), "bytes": len(old_raw)}
        reused = old["all_blocks"]
        assert isinstance(reused, list)
    old_ranges = []
    for record in reused:
        kind, start, count = block(
            str(record["kind"])+":"+str(record["start"])+":"+str(record["count"]))
        stem, module, theorem = identity(kind, start, count)
        assert record["module"] == module and record["theorem"] == theorem
        assert re.fullmatch(r"[0-9a-f]{64}", record["source_sha256"])
        old_ranges.append((kind, start, count))
    all_ranges = old_ranges + proposed
    for index, left in enumerate(all_ranges):
        assert not any(overlaps(left, right) for right in all_ranges[index+1:]), (
            "Overlapping emitted or reused range; import the existing valid theorem", left)
    out = Path(args.out).absolute()
    assert not os.path.lexists(out), "Refuse to overwrite an existing source attempt"
    out.mkdir(parents=True)
    records = []
    for kind, start, count in sorted(proposed):
        stem, module, theorem = identity(kind, start, count)
        raw = render(kind, start, count)
        relative = "P196/NeutralNineCap/DepthTwoProduction/" + stem + ".lean"
        target = out / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        with target.open("xb") as stream:
            stream.write(raw)
        assert target.read_bytes() == raw
        records.append({"kind": kind, "start": start, "count": count,
                        "module": module, "theorem": theorem, "path": relative,
                        "bytes": len(raw), "source_sha256": sha(raw),
                        "status": "SOURCE_READY_NOT_RUN"})
    source_raw = Path(__file__).read_bytes()
    result = {
        "schema": "e8-depth2-production-blocks-v1",
        "status": "SOURCE_READY_NOT_RUN",
        "generator_sha256": sha(source_raw),
        "data": {"sha256": DATA_SHA256, "bytes": len(data),
                 "module": "P196.NeutralNineCap.RankDataRecovered.Depth2"},
        "production": {"sha256": PRODUCTION_SHA256, "bytes": len(production),
                       "module": "P196.NeutralNineCap.EightBulkDepthTwoProduction"},
        "limits": {"maximum_block_count": MAX_BLOCK_COUNT,
                   "maximum_new_blocks": MAX_NEW_BLOCKS},
        "reused_manifest": prior_pin,
        "new_blocks": records,
        "all_blocks": reused + records,
        "all_source_indices": 219488,
        "all_retained_indices": 4156,
        "assembly_rule": "Import existing valid theorems and use ValidRange.join; never reevaluate a reused interval.",
        "reused_records_are_not_accepted_here": True,
        "candidate_predicates_evaluated": False,
        "CSR_read": False,
        "graph_query": False,
        "Lean_compile": False,
        "official_replay": False,
        "HeadRigid7_proved": False,
    }
    raw = (json.dumps(result, indent=2) + "\n").encode()
    with (out / "manifest.json").open("xb") as stream:
        stream.write(raw)
    assert (out / "manifest.json").read_bytes() == raw
    print(json.dumps({"status": result["status"], "blocks": len(records),
                      "manifest_sha256": sha(raw)}))

if __name__ == "__main__":
    main()
