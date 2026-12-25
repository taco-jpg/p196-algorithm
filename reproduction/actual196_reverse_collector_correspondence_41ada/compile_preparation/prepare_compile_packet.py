#!/usr/bin/env python3
"""Install only the reviewed new source and freeze a strict one-target harness."""
from pathlib import Path
import ast
import hashlib
import json
import os

R = Path("/workspace/scratch/41adaf5a294f")
W = R / "collector_reverse_correspondence"
B = R / "anchored_successor_normalization/native/lean"
M = "P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCollectorReverse"
S = "1b820d4a810bfbe939b41f72a18b2f6efc5713ce88b243731efc14070a0fd06c"
OLD = "8ca86b5d0bb4d0323d931cdf3292f93529514cc75ed8cff1af8995322fad342c"
OI = "c69e31746516765b7a00a4c8c944832dd5e85f699a482edeeec2bc1affd84ab8"
REV = "c99557482a36e8cbb4f4fcb48bf6f7d0ba082879b665faa5a9ca54d66fe8260b"
COMMIT = "c14a9bd56cf644725d5e1111128a1954805b9fd9"

def need(v, message):
    if not v:
        raise RuntimeError(message)

def sha(b):
    return hashlib.sha256(b).hexdigest()

def raw(p):
    need(p.is_file() and not p.is_symlink(), "Regular input required: " + str(p))
    return p.read_bytes()

def check(p, h):
    b = raw(p)
    need(sha(b) == h, "Input identity: " + str(p))
    return b

def enc(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()

def put(p, b):
    need(not p.exists(), "Immutable output exists: " + str(p))
    p.parent.mkdir(parents=True, exist_ok=True)
    with p.open("xb") as f:
        f.write(b)
        f.flush()
        os.fsync(f.fileno())

def main():
    H = W / "harness"
    need(not H.exists(), "Preserve the original execution packet")
    parent = check(R / "inactive_tail_concrete_witness/harness/compile_new_module.py", OLD)
    oldinputs = check(R / "inactive_tail_concrete_witness/harness/execution_inputs.json", OI)
    source = check(W / "source_packet/ProfileCollectorReverse.lean.txt", S)
    epraw = check(W / "source_packet/endpoint_plan.json",
        "eb22d8ea03ec80f6da54084b1770aba20a03451a33735d5ec18f3861d375b053")
    ep = json.loads(epraw)
    need(ep["module"] == M and ep["module_count"] == 1 and ep["endpoint_count"] == 4,
         "One new source/four endpoints required")
    invraw = check(W / "source_packet/import_inventory.json",
        "57853e8a89fc4650dcb98aa0964d8f894b9002a0a3f035b3279521e4afdf7ddc")
    inventory = json.loads(invraw)
    need(inventory["accepted_dependency_modules"] == 77 and
         inventory["prospective_total_module_closure"] == 78 and len(inventory["modules"]) == 77,
         "Exact accepted closure required")
    review = check(R / "post_v13_defect_delta/peer_reviews/profile_collector_reverse_source_review.json", REV)
    report = check(R / "inactive_tail_concrete_witness/verification.json",
        "b37586a340671fb9ee2326552162bc09349ea8f4411a0e267246d86b026a31ee")
    pins = {}
    def add(p, h):
        k = str(p)
        need(k not in pins or pins[k] == h, "Do not replace a protected expectation: " + k)
        pins[k] = h
    for row in json.loads(oldinputs)["protected_files"]:
        add(Path(row["path"]), row["sha256"])
    for row in inventory["modules"]:
        p, o = R / row["source"], R / row["object"]
        check(p, row["source_sha256"])
        check(o, row["object_sha256"])
        add(p, row["source_sha256"])
        add(o, row["object_sha256"])
    for p in (W / "source_packet").rglob("*"):
        if p.is_file():
            add(p, sha(raw(p)))
    for p, h in pins.items():
        check(Path(p), h)
    target = B.joinpath(*M.split(".")).with_suffix(".lean")
    need(not target.with_suffix(".olean").exists(), "Reuse any successful target object")
    if target.exists():
        need(raw(target) == source, "Installed owned source differs")
    else:
        put(target, source)
    add(target, S)
    evidence = {"semantic_source_review.json": review, "original_endpoint_plan.json": epraw,
        "accepted_profile_witness_verification.json": report,
        "parent_compile_review.json": check(R / "inactive_tail_concrete_witness/root_first_compile_review.json",
            "c4a13965e378dfae70e961b5705578ef0c57f66698b9fe707b779b003641f6e7")}
    for name, content in evidence.items():
        put(H / "evidence" / name, content)
        add(H / "evidence" / name, sha(content))
    put(H / "import_inventory.json", invraw)
    add(H / "import_inventory.json", sha(invraw))
    inputs = {"schema": "p196-profile-collector-reverse-first-compile-inputs-v1",
        "status": "FROZEN_ACCEPTED_IMPORTS_ONLY", "module": M, "source_sha256": S,
        "dependency_count": 77, "complete_closure_count": 78,
        "semantic_source_review_sha256": REV, "import_inventory_sha256": sha(invraw),
        "primary_dependency_report_sha256": sha(report),
        "protected_files": [{"path": p, "sha256": h} for p, h in sorted(pins.items())],
        "old_import_compiles": 0, "old_import_replays": 0, "new_target_compile_executed": False}
    eb = enc(inputs)
    put(H / "execution_inputs.json", eb)
    text, edits = parent.decode(), []
    changes = [
        ('STAGING = pathlib.Path("/tmp/p196_profile_witness_compile_staging")',
         'STAGING = pathlib.Path("/tmp/p196_profile_collector_reverse_compile_staging")'),
        ('extra_path=ROOT/"inactive_tail_concrete_witness/harness/execution_inputs.json"',
         'extra_path=ROOT/"collector_reverse_correspondence/harness/execution_inputs.json"'),
        (OI, sha(eb)),
        ('extra["dependency_count"]!=76 or extra["complete_closure_count"]!=77',
         'extra["dependency_count"]!=77 or extra["complete_closure_count"]!=78'),
        ('if args.module not in {"P196.FoldedDFAMonitor.AnchoredReachableOrder.InactiveTailProfileWitness"}:',
         'if args.module not in {"' + M + '"}:'),
        ('history=ROOT/"inactive_tail_concrete_witness"/"compile_history"/args.group',
         'history=ROOT/"collector_reverse_correspondence"/"compile_history"/args.group')]
    for before, after in changes:
        need(text.count(before) == 1, "Exact harness replacement")
        i = text.index(before)
        edits.append({"offset": i, "before": before, "after": after})
        text = text[:i] + after + text[i + len(before):]
    back = text
    for e in reversed(edits):
        i = e["offset"]
        need(back[i:i + len(e["after"])] == e["after"], "Inverse boundary")
        back = back[:i] + e["before"] + back[i + len(e["after"]):]
    need(back.encode() == parent, "Byte-exact accepted harness inverse")
    ast.parse(text)
    put(H / "history/compile_new_module.profile_witness.py.txt", parent)
    put(H / "history/execution_inputs.profile_witness.json", oldinputs)
    put(H / "compile_new_module.py", text.encode())
    derivation = {"schema": "p196-profile-collector-reverse-compile-derivation-v1",
        "status": "SOURCE_ONLY_PENDING_EXECUTION_REVIEW", "parent_sha256": OLD,
        "source_sha256": sha(text.encode()), "execution_inputs_sha256": sha(eb),
        "edits": edits, "inverse_byte_exact": True, "new_modules": 1, "new_endpoints": 4,
        "sole_target": M, "memory_limit_bytes": 8589934592, "per_file_limit_seconds": 1200,
        "proposed_first_seconds": 300, "strict_flags_unchanged": True,
        "successful_compile_reuse_refusal_unchanged": True,
        "old_import_protection_retained": True, "harness_calls": 0, "old_replays": 0}
    put(H / "source_derivation.json", enc(derivation))
    plan = {**ep, "schema": "p196-profile-collector-reverse-first-strict-compile-plan-v1",
        "status": "SOURCE_ONLY_READY_FOR_FIRST_COMPILE_REVIEW",
        "source_packet_commit": COMMIT, "installed_source": str(target),
        "semantic_source_review_sha256": REV, "compile_harness_sha256": sha(text.encode()),
        "execution_inputs_sha256": sha(eb), "import_inventory_sha256": sha(invraw),
        "accepted_dependency_count": 77, "complete_closure_count": 78,
        "new_target_object_available": False, "actual_compile_receipt_available": False,
        "proposed_first_seconds": 300, "stack_kib": 262144}
    pb = enc(plan)
    put(H / "endpoint_plan.json", pb)
    summary = {"schema": "p196-profile-collector-reverse-compile-freeze-v1",
        "status": "FROZEN_SOURCE_ONLY_NEW_TARGET_NOT_COMPILED", "module": M,
        "source_sha256": S, "harness_sha256": sha(text.encode()),
        "inputs_sha256": sha(eb), "inventory_sha256": sha(invraw),
        "endpoint_plan_sha256": sha(pb), "protected_files": len(pins),
        "accepted_imports": 77, "complete_closure": 78, "endpoints": 4,
        "source_installation_only": True, "compiler_calls": 0, "checker_calls": 0,
        "finite_table_rechecks": 0}
    put(H / "freeze_receipt.json", enc(summary))
    print(json.dumps(summary, sort_keys=True))

if __name__ == "__main__":
    main()
