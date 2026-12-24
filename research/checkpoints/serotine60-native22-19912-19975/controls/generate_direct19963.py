#!/usr/bin/env python3
"""Generate only the new ordinary Lean local proof for original action 19963.

The original inspected emitter is imported from its byte-identical preserved
copy. No Lean process, SAT solver, LRAT verifier, or new shape census is run.
"""
from pathlib import Path
import hashlib
import importlib.util
import json

ROOT = Path(__file__).resolve().parents[1]
INPUT = ROOT / "data/selected64_independent.json"
DONOR = ROOT / "controls/donor_direct_original.py"
DONOR_SHA256 = "6f871110f5919665b93a883f4a0aa0f47caf05578f51a35b7ed37eadaffea628"
CORE_SHA256 = "39e12842170f5c347992a5159eb34a86fb179af99d4116d331a51ac3b61b8529"
LRAT_SHA256 = "9223b267a2d1dcdabe02bb3c701346f66579d0ee0d92fad1ea7586a5100c44c1"
INPUT_SHA256 = "6dbd42b1f27b4caac2d75f1567e57e7a03d6afc373f64f811e92d177f9d05e10"
ACTIONS_SHA256 = "ec56474d1b74891c95d03c8e26dbd74477849fc979c87b1267533b45a17ddc60"


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def main():
    raw = INPUT.read_bytes()
    assert digest(raw) == INPUT_SHA256
    data = json.loads(raw)
    assert data["schema"] == "p196-r60-independent-saved-bindings-v1"
    assert {r["sha256"] for r in data["inputs"]} == {CORE_SHA256, LRAT_SHA256}
    assert data["normalized_actions"]["sha256"] == ACTIONS_SHA256
    records = data["records"]
    assert [r["saved_id"] for r in records] == list(range(19912, 19976))
    selected = [r for r in records if r["saved_id"] == 19963]
    assert len(selected) == 1
    row = selected[0]
    assert row["learned_index"] == 500
    assert row["trace_position_zero_based"] == 1000
    assert row["learned_clause"] == [-10407, 11736]
    assert len(row["saved_hints"]) == len(row["hint_clauses"])
    by_id = {}
    for hid, clause in zip(row["saved_hints"], row["hint_clauses"]):
        assert 0 < hid <= 19462
        assert hid not in by_id or by_id[hid] == clause
        by_id[hid] = clause
    step = dict(row)
    step["unique_hint_clauses"] = [
        {"id": hid, "clause": clause} for hid, clause in by_id.items()
    ]
    assert digest(DONOR.read_bytes()) == DONOR_SHA256
    spec = importlib.util.spec_from_file_location("r60_preserved_direct_emitter", DONOR)
    emitter = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(emitter)
    emitter.FIRST = emitter.LAST = 19963
    source, record = emitter.emit(step, digest(raw))
    target = ROOT / record["source_path"]
    target.parent.mkdir(parents=True, exist_ok=True)
    if target.exists():
        assert target.read_bytes() == source, "Refusing changed-source overwrite"
    else:
        target.write_bytes(source)
    record.update({
        "generator_sha256": digest(Path(__file__).read_bytes()),
        "donor_sha256": DONOR_SHA256,
        "input_path": str(INPUT),
        "input_sha256": digest(raw),
        "core_sha256": CORE_SHA256,
        "lrat_sha256": LRAT_SHA256,
        "learned_index": row["learned_index"],
        "trace_position_zero_based": row["trace_position_zero_based"],
        "selection": [19963, 19963],
        "new_native_processes": 0,
        "scope": "Exact local implication only. Original global formula binding and native acceptance remain separate.",
    })
    receipt = ROOT / "reviews/direct19963_generation.json"
    receipt.write_text(json.dumps(record, indent=2) + "\n")
    print(json.dumps({
        "status": record["status"],
        "source": str(target),
        "source_sha256": record["source_sha256"],
        "source_bytes": record["source_bytes"],
        "hint_count": record["hint_count"],
        "unit_steps": record["unit_steps"],
        "endpoints": record["endpoints"],
        "receipt": str(receipt),
    }, indent=2))


if __name__ == "__main__":
    main()
