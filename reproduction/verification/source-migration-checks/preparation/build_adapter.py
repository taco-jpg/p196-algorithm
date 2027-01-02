#!/usr/bin/env python3
"""Derive a fixed four-archive adapter; retain the preceding complete source pair."""
import difflib
import json
from pathlib import Path
from prepare import HERE, WORK, encoded, pin, put

before = (WORK / "common06-prefix-carriers/restore_products.py").read_text()
mr = (HERE / "package/MANIFEST.json").read_bytes()
m = json.loads(mr)
expected = {r: {"id": v["artifact_id"], "parts": len(v["parts"]), "original_source_path": v["original_source_path"],
                "zip": v["original_zip"], "compressed": v["compressed"]} for r, v in m["roles"].items()}

start = before.index("MANIFEST_PIN = ")
end = before.index("\n\n\ndef load_literal", start)
after = before[:start] + "MANIFEST_PIN = " + repr(pin(mr)) + "\nEXPECTED = " + repr(expected) + "\nRUNS = " + repr(m["runs"]) + "\nLITERAL_TESTS = " + repr(m["literal_tests"]) + before[end:]
start = after.index("def validate_manifest(value):")
end = after.index("\n\ndef load_manifest", start)
replacement = '''def validate_manifest(value):
    R.need(type(value) is dict and set(value) == {"schema", "status", "repository", "runs", "roles", "literal_reader",
        "literal_tests", "publication_claim", "native_acceptance", "original_endpoint_requests", "ref_writes", "scope"}, "Exact four-archive manifest fields")
    R.need(value["schema"] == "p196.source-migration-checks.closed-archives.v1" and value["status"] == "LOSSLESS_CARRIER_RECIPE", "Exact closed-archive recipe schema")
    R.need(value["repository"] == "taco-jpg/p196-algorithm" and value["runs"] == RUNS, "Exact two distinct selected run/source domains")
    for run in value["runs"].values():
        R.need(all(type(run["run"][k]) is int for k in ("id", "number", "attempt")), "Actual integer run counters")
    R.need(value["literal_reader"] == READER_PIN and value["literal_tests"] == LITERAL_TESTS and value["native_acceptance"] is False
           and type(value["original_endpoint_requests"]) is int and value["original_endpoint_requests"] == 0
           and type(value["ref_writes"]) is int and value["ref_writes"] == 0, "Closed-byte restoration grants no network or native acceptance")
    R.need(type(value["roles"]) is dict and set(value["roles"]) == set(EXPECTED), "Exactly the four selected closed archives")
    for role, expected in EXPECTED.items():
        row = value["roles"][role]
        R.need(type(row) is dict and set(row) == {"artifact_id", "original_source_path", "original_zip", "compressed", "parts", "totals",
            "original_endpoint_state", "new_original_requests", "whole_raw_or_compressed_Git_blob_hosted"}, "Exact closed-archive fields")
        R.need(type(row["artifact_id"]) is int and row["artifact_id"] == expected["id"]
               and row["original_source_path"] == expected["original_source_path"], "Exact distinct original artifact and filename")
        R.need(row["original_endpoint_state"] == "CLOSED_BY_ROOT" and type(row["new_original_requests"]) is int
               and row["new_original_requests"] == 0 and row["whole_raw_or_compressed_Git_blob_hosted"] is False, "No original reopening or computed-whole hosting claim")
        original = R.typed_pin(row["original_zip"])
        compressed = R.typed_pin(row["compressed"])
        R.need(original == expected["zip"] and compressed == expected["compressed"], "Exact complete ZIP and gzip identities")
        totals = row["totals"]
        R.need(type(totals) is dict and set(totals) == {"parts", "carrier_bytes", "compressed_bytes", "original_bytes"}
               and all(type(v) is int and v > 0 for v in totals.values()), "Exact finite integer totals")
        R.need(totals["parts"] == expected["parts"] and totals["compressed_bytes"] == compressed["bytes"]
               and totals["original_bytes"] == original["bytes"], "Whole role totals")
        R.validate_parts(row["parts"], compressed["bytes"], expected["parts"], totals["carrier_bytes"])
        R.need(all(p["carrier"]["bytes"] <= 900001 and p["compressed_bytes"] <= 675000 for p in row["parts"]), "Smaller selected carrier/decoded bounds")
    return value
'''
after = after[:start] + replacement.rstrip() + after[end:]
for a, b in [
    ('Restore exactly two closed product ZIPs using the literal bounded gzip reader.', 'Restore exactly four closed source-migration ZIPs using the literal bounded gzip reader.'),
    ('closed_prefix_literal_recovery', 'source_migration_literal_recovery'),
    ('            directory.mkdir(mode=0o700)\n', '            directory.mkdir(mode=0o700, parents=True)\n'),
    ('p196.common06.closed-prefix-restoration.v1', 'p196.source-migration-checks.closed-restoration.v1'),
    ('PASS_TWO_COMPLETE_ORIGINAL_ZIPS', 'PASS_FOUR_COMPLETE_ORIGINAL_ZIPS'),
    ('p196.common06.closed-prefix-restoration-failure.v1', 'p196.source-migration-checks.closed-restoration-failure.v1'),
]:
    assert after.count(a) == 1, a
    after = after.replace(a, b)
ap = put(HERE / 'package/restore_archives.py', after.encode())
spans = []
for tag, a0, a1, b0, b1 in difflib.SequenceMatcher(a=before, b=after, autojunk=False).get_opcodes():
    if tag != 'equal':
        spans.append({'before_start': a0, 'before_end': a1, 'after_start': b0, 'after_end': b1,
                      'before': before[a0:a1], 'after': after[b0:b1]})
forward = before
for s in reversed(spans):
    assert forward[s['before_start']:s['before_end']] == s['before']
    forward = forward[:s['before_start']] + s['after'] + forward[s['before_end']:]
inverse = after
for s in reversed(spans):
    assert inverse[s['after_start']:s['after_end']] == s['after']
    inverse = inverse[:s['after_start']] + s['before'] + inverse[s['after_end']:]
assert forward == after and inverse == before
pair = {'schema': 'p196.source-migration-checks.reader-pair.v1', 'before': {'identity': pin(before.encode()), 'complete_utf8': before},
        'after': {'identity': ap, 'complete_utf8': after}, 'spans': spans, 'whole_forward_and_inverse': True,
        'unchanged_literal_stream_reader': m['literal_reader'], 'native_acceptance': False, 'new_original_requests': 0}
pp = put(HERE / 'READER_PAIR.json', encoded(pair))
print(json.dumps({'reader': ap, 'pair': pp, 'spans': len(spans)}, sort_keys=True))
