#!/usr/bin/env python3
"""Materialize exact already-preserved Carry624 Git leaves into pinned checkout paths."""
from pathlib import Path, PurePosixPath
import argparse, hashlib, json, os, re, resource, signal, stat, subprocess

CONTROL = "research/ci/e8_sixth03_carry624_source_prepare02_v1"
BRANCH = "research/e8-sixth03-carry624-source-prepare02"
PREFIX = "reports/research/EightCarry08AfterTail623Intake01/52141792589"
PARTS = PREFIX + "/original_member_parts/17990293410/packed/intake_delta_content.zip"
PLAN = PREFIX + "/original_output/prefix_intake/source_pins.json"
BINDINGS_SHA = "895bda9350eff5041ecaa5868cbc07c01e1c81f71ddda8bb02688b37de97405f"
BINDINGS_BYTES = 32586

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def checked_path(root, rel, make_parents=False):
    q = PurePosixPath(rel)
    need(isinstance(rel, str) and not q.is_absolute() and q.as_posix() == rel and
         all(x not in ("", ".", "..") for x in q.parts) and "\\" not in rel and "\0" not in rel,
         "Noncanonical fixed relative path")
    current = root
    for name in q.parts[:-1]:
        current = current / name
        if not current.exists() and not current.is_symlink() and make_parents:
            current.mkdir()
        need(stat.S_ISDIR(current.lstat().st_mode) and not current.is_symlink(),
             "Non-directory or symlink parent")
    return root / rel

def read_bound(root, rel, binding):
    path = checked_path(root, rel)
    need(stat.S_ISREG(path.lstat().st_mode) and not path.is_symlink(), "Nonregular input")
    need(path.stat().st_size == binding["bytes"] and 0 <= binding["bytes"] <= 4194304,
         "Exact file size differs")
    raw = path.read_bytes()
    need(len(raw) == binding["bytes"] and hashlib.sha256(raw).hexdigest() == binding["sha256"],
         "Exact file digest differs")
    if "git_blob" in binding:
        oid = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        need(oid == binding["git_blob"], "Exact Git blob differs")
    return raw

def timeout(signum, frame):
    raise TimeoutError("Bounded pinned-input materialization")

def main():
    need(__debug__, "Python optimization forbidden")
    root = Path(os.environ["GITHUB_WORKSPACE"]).absolute()
    need(root == root.resolve() and root.is_dir() and not root.is_symlink(), "Workspace alias")
    need(os.environ["GITHUB_REPOSITORY"] == "taco-jpg/p196-algorithm" and
         os.environ["GITHUB_REF_NAME"] == BRANCH and os.environ["GITHUB_RUN_ATTEMPT"] == "1",
         "Wrong exact workflow context")
    head = os.environ["GITHUB_SHA"]
    need(re.fullmatch(r"[0-9a-f]{40}", head), "Invalid execution head")
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))
    resource.setrlimit(resource.RLIMIT_CPU, (120, 120))
    signal.signal(signal.SIGALRM, timeout)
    signal.setitimer(signal.ITIMER_REAL, 180)
    data = read_bound(root, CONTROL + "/MATERIALIZATION_BINDINGS.json",
                      {"bytes": BINDINGS_BYTES, "sha256": BINDINGS_SHA})
    bindings = json.loads(data)
    records = bindings["records"]
    need(bindings["schema"] == "p196.e8.exact-carry624-checkout-materialization.v1" and
         bindings["repository"] == "taco-jpg/p196-algorithm" and bindings["branch"] == BRANCH and
         bindings["record_count"] == len(records) == 70 and bindings["part_count"] == 68,
         "Fixed exact materialization contract differs")
    expected = {"PARTS.json": PARTS + "/PARTS.json", "source_pins.json": PLAN}
    expected.update({"part-" + str(i).zfill(3) + ".bin": PARTS + "/part-" + str(i).zfill(3) + ".bin"
                     for i in range(68)})
    need(len({r["source"] for r in records}) == len({r["destination"] for r in records}) == 70,
         "Duplicate fixed record")
    for record in records:
        need(set(record) == {"source", "destination", "git_blob", "sha256", "bytes"},
             "Unexpected record fields")
        name = PurePosixPath(record["source"]).name
        need(name in expected and record["source"] == CONTROL + "/materialized_input/" + name and
             record["destination"] == expected[name], "Unlisted source or destination")
        read_bound(root, record["source"], record)
    tree = subprocess.run(["git", "ls-tree", "-r", "--full-tree", head, "--", PARTS, PLAN],
                          cwd=root, check=True, capture_output=True, text=True, timeout=20)
    index = subprocess.run(["git", "ls-files", "-v", "--", PARTS, PLAN],
                           cwd=root, check=True, capture_output=True, text=True, timeout=20)
    need(len(tree.stdout) <= 65536 and len(index.stdout) <= 65536, "Unexpected tree/index output size")
    receipt = {"schema": "p196.e8.carry624-checkout-materialization-receipt.v1",
               "execution_head": head, "bindings_sha256": BINDINGS_SHA,
               "git_tree_before": tree.stdout, "git_index_before": index.stdout,
               "source_admission": bindings["source_admission"], "records": [],
               "direct_network_calls": 0, "read_only_git_commands": 2, "original_artifact_calls": 0, "proof_calls": 0,
               "existing_file_overwrites": 0}
    for record in records:
        destination = checked_path(root, record["destination"], make_parents=True)
        existed = destination.exists() or destination.is_symlink()
        if not existed:
            raw = read_bound(root, record["source"], record)
            with destination.open("xb") as out:
                out.write(raw)
        read_bound(root, record["destination"], record)
        receipt["records"].append({**record, "action": "EXISTING_EXACT" if existed else "CREATED_EXACT"})
    receipt["status"] = "EXACT70_PINNED_INPUTS_MATERIALIZED_ALL_EXISTING_GUARDS_REMAIN"
    evidence = Path(os.environ["RUNNER_TEMP"]) / "e8-sixth03-carry624-source-prepare01/evidence"
    need(evidence.is_dir() and evidence == evidence.resolve() and not evidence.is_symlink(),
         "Missing original workflow evidence root")
    with (evidence / "PINNED_INPUT_MATERIALIZATION.json").open("x", encoding="utf-8") as out:
        out.write(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    signal.setitimer(signal.ITIMER_REAL, 0)
    print(json.dumps({"status": receipt["status"], "records": len(records),
                      "created": sum(r["action"] == "CREATED_EXACT" for r in receipt["records"]),
                      "original_artifact_calls": 0, "proof_calls": 0}, sort_keys=True))

if __name__ == "__main__":
    main()
