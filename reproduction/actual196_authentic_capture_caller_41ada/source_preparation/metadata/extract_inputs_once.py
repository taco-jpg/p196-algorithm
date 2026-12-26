"""One new data-only custody comparison; never imports or parses subject code."""

import hashlib
import json
from pathlib import Path


BASE = Path("/workspace/scratch/41adaf5a294f/authentic_caller_offline")
INPUT = Path(
    "/workspace/scratch/41adaf5a294f/root_offline_resume_c149/"
    "authentic_capture_caller_inputs.json"
)
RESULT = BASE / "validation/input_custody_comparisons_0001.json"
EXPECTED_HANDOFF = {
    "bytes": 342197,
    "sha256": "26c025a6da4f53a007bfe2f4abc56e4d1d4a59ac5462bca3e16ed6fc67376dfc",
}


def pin(raw):
    return {
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "git_blob": hashlib.sha1(
            b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw
        ).hexdigest(),
    }


def write_new(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as output:
        output.write(raw)


def main():
    if RESULT.exists():
        raise SystemExit("Comparison already retained; do not replay.")
    raw = INPUT.read_bytes()
    actual_handoff = pin(raw)
    comparisons = []

    def compare(label, actual, expected):
        comparisons.append({
            "label": label, "actual": actual, "expected": expected,
            "pass": actual == expected,
        })

    for field, expected in EXPECTED_HANDOFF.items():
        compare("handoff." + field, actual_handoff[field], expected)
    records = []
    if all(row["pass"] for row in comparisons):
        handoff = json.loads(raw)
        compare("handoff.record_count", len(handoff["records"]), 24)
        seen = set()
        for item in handoff["records"]:
            key = item["key"]
            components = Path(key).parts
            safe = (
                type(key) is str and not Path(key).is_absolute()
                and ".." not in components and key not in seen
            )
            compare(key + ".unique_relative_destination", safe, True)
            seen.add(key)
            payload = item["raw_utf8"].encode("utf-8")
            actual = pin(payload)
            for field in ("bytes", "sha256", "git_blob"):
                compare(key + "." + field, actual[field], item["expected_pin"][field])
            records.append({
                "key": key, "expected_pin": item["expected_pin"],
                "observed_pin": actual, "origin_cache": item["origin_cache"],
                "local_path": str(BASE / "source_inputs" / key),
            })
        if all(row["pass"] for row in comparisons):
            write_new(BASE / "source_inputs/handoff.json", raw)
            for item in handoff["records"]:
                path = BASE / "source_inputs" / item["key"]
                write_new(path, item["raw_utf8"].encode("utf-8"))
                path.chmod(0o444)
    result = {
        "schema": "p196.authentic_caller.input_custody_comparisons.v1",
        "status": "PASS" if all(row["pass"] for row in comparisons) else "FAIL",
        "invocations": 1,
        "scope": "New exact handoff and extracted-record custody comparisons only.",
        "handoff_path": str(INPUT),
        "handoff_pin": actual_handoff,
        "comparisons": comparisons,
        "comparison_count": len(comparisons),
        "records": records,
        "accepted_adapter_validator_replays": 0,
        "subject_imports": 0,
        "subject_source_parses": 0,
        "subject_calls": 0,
        "runtime_probes": 0,
        "provider_calls": 0,
        "P196": "UNRESOLVED",
    }
    write_new(RESULT, (json.dumps(result, indent=2) + "\n").encode("utf-8"))
    print(json.dumps({
        "status": result["status"],
        "comparisons": len(comparisons),
        "records": len(records),
        "result": str(RESULT),
        "result_pin": pin(RESULT.read_bytes()),
    }, indent=2))


if __name__ == "__main__":
    main()
