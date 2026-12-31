#!/usr/bin/env python3
"""Join carrier job logs into exact original bytes; performs no network or execution."""
import argparse
import base64
import hashlib
import json
import pathlib
import sys

PREFIX = "P196_JOB_LOG_CARRIER_V1 "
MAX_CARRIER_LOG = 4 * 1024**2
MAX_ORIGINAL_LOG = 32 * 1024**2
PART_BYTES = 2 * 1024**2
RAW_CHUNK = 9216
ORIGINAL = {
    "repository": "taco-jpg/p196-algorithm",
    "branch": "research/serotine95-host-recovery-r173",
    "run_id": "53026898057", "run_attempt": "1",
    "head": "93bd10d9af204d7521d65dee4c06dccc6d2a17da",
    "job_id": "164193537598", "job_name": "exact-native",
    "workflow_path": ".github/workflows/research-serotine95-durable-history.yml",
}

def require(condition, code):
    if not condition:
        raise ValueError(code)

def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True)

def pin(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(("blob " + str(len(data)) + "\0").encode("ascii") + data).hexdigest()}

def unique(pairs):
    value = {}
    for key, item in pairs:
        require(key not in value, "duplicate JSON key")
        value[key] = item
    return value

def records(path):
    with open(path, "rb") as stream:
        raw = stream.read(MAX_CARRIER_LOG + 1)
    require(len(raw) <= MAX_CARRIER_LOG, "carrier job log exceeds limit")
    result = []
    for line in raw.decode("utf-8", errors="strict").splitlines():
        start = line.find(PREFIX)
        if start < 0:
            continue
        # GitHub may add its timestamp before a record. Payloads are canonical JSON.
        result.append(json.loads(line[start + len(PREFIX):], object_pairs_hook=unique))
    require(result and result[0].get("kind") == "part_begin"
            and result[-1].get("kind") == "part_end", "missing complete carrier part")
    return result

def decode_part(items):
    begin, end = items[0], items[-1]
    plan = begin["plan"]
    require(plan["schema"] == "p196-original-job-log-parts-v1"
            and plan["execution_kind"] == "ORIGINAL_JOB_LOG_RECOVERY_ONLY"
            and plan["original"] == ORIGINAL and plan["native_acceptance_interpreted"] is False,
            "original authority mismatch")
    require(plan["part_bytes"] == PART_BYTES and plan["maximum_log_bytes"] == MAX_ORIGINAL_LOG
            and plan["raw_chunk_bytes"] == RAW_CHUNK, "plan limit mismatch")
    rows = plan["parts"]
    require(1 <= len(rows) <= 16, "part count")
    full_size = plan["full_log_pin"]["bytes"]
    require(type(full_size) is int and 0 < full_size <= MAX_ORIGINAL_LOG, "full size")
    require(len(rows) == (full_size + PART_BYTES - 1) // PART_BYTES, "complete partition count")
    for index, row in enumerate(rows):
        require(row["index"] == index and row["offset"] == index * PART_BYTES
                and row["pin"]["bytes"] == min(PART_BYTES, full_size - index * PART_BYTES),
                "partition layout")
    row = begin["part"]
    index = row["index"]
    require(type(index) is int and 0 <= index < len(rows) and row == rows[index], "part identity")
    common = {"schema": plan["schema"], "execution_kind": plan["execution_kind"],
              "original": ORIGINAL, "recovery": plan["recovery"], "part": row,
              "full_log_pin": plan["full_log_pin"],
              "plan_pin": pin(canonical(plan).encode("ascii")),
              "native_acceptance_interpreted": False}
    require(all(begin.get(key) == value and end.get(key) == value
                for key, value in common.items()), "part frame mismatch")
    require(begin["observed_metadata"]["projection"] == plan["metadata"]["projection"]
            and begin["observed_metadata"]["projection_pin"] == plan["metadata"]["projection_pin"],
            "metadata projection mismatch")
    require(plan["metadata"]["projection_pin"] ==
            pin(canonical(plan["metadata"]["projection"]).encode("ascii")), "metadata pin")
    blocks = []
    offset = 0
    for ordinal, item in enumerate(items[1:-1]):
        require(item.get("kind") == "part_chunk" and item["part_index"] == index
                and item["index"] == ordinal and item["offset"] == offset, "chunk ordering")
        text = item["data"]
        block = base64.b64decode(text, validate=True)
        require(base64.b64encode(block).decode("ascii") == text, "noncanonical base64")
        expected = min(RAW_CHUNK, row["pin"]["bytes"] - offset)
        require(0 < expected <= RAW_CHUNK and len(block) == expected and item["bytes"] == expected,
                "chunk length")
        blocks.append(block)
        offset += len(block)
    data = b"".join(blocks)
    require(end["chunks"] == len(blocks) and pin(data) == row["pin"], "part pin")
    return plan, index, data

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True)
    parser.add_argument("carrier_job_logs", nargs="+")
    args = parser.parse_args()
    require(1 <= len(args.carrier_job_logs) <= 16, "carrier file count")
    parts = {}
    plan = None
    for path in args.carrier_job_logs:
        current, index, data = decode_part(records(path))
        require(plan is None or current == plan, "different recovery plans")
        plan = current
        require(index not in parts, "duplicate part")
        parts[index] = data
    require(set(parts) == set(range(len(plan["parts"]))), "missing part")
    original = b"".join(parts[index] for index in range(len(plan["parts"])))
    require(pin(original) == plan["full_log_pin"], "complete original log pin")
    target = pathlib.Path(args.output)
    report = pathlib.Path(str(target) + ".recovery.json")
    require(not target.exists() and not report.exists(), "output already exists")
    summary = {"execution_kind": "ORIGINAL_JOB_LOG_RECOVERY_ONLY", "original": ORIGINAL,
               "recovery": plan["recovery"], "full_log_pin": pin(original),
               "plan_pin": pin(canonical(plan).encode("ascii")), "part_count": len(parts),
               "native_acceptance_interpreted": False}
    with target.open("xb") as stream:
        stream.write(original)
    with report.open("x", encoding="ascii") as stream:
        stream.write(json.dumps(summary, sort_keys=True, indent=2) + "\n")
    print(canonical(summary))

if __name__ == "__main__":
    try:
        main()
    except Exception:
        print("ORIGINAL_JOB_LOG_ASSEMBLY_FAILED", file=sys.stderr)
        sys.exit(1)
