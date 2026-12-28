#!/usr/bin/env python3
"""Copy already accepted gate objects to permanent reports. Never invoke Lean."""
import argparse, base64, gzip, hashlib, json, os, re, shutil, stat, sys, tempfile
from pathlib import Path, PurePosixPath

OBJECT_LIMIT = 32 * 1024 * 1024
TEXT_LIMIT = 8 * 1024 * 1024
CHUNK = 48 * 1024
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
RECOVERED_STATUS = {
    "P196.UniformSixRelaxationProbe.SharedThird":
        "STRICT_BUILD_SAME_OBJECT_OFFICIAL_REPLAY_IMPORTED_AXIOM_AUDIT_PASS",
    "P196.UniformSixRelaxationProbe.OddExtremalTurn":
        "STRICT_BUILD_OFFICIAL_REPLAY_AXIOM_AUDIT_PASS",
}

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def hash_file(path, limit=OBJECT_LIMIT):
    h, count = hashlib.sha256(), 0
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(CHUNK), b""):
            count += len(block)
            need(count <= limit, "File size limit exceeded")
            h.update(block)
    return h.hexdigest(), count

def guarded(root, name, directory=False):
    need(isinstance(name, str) and name and "\\" not in name, "Invalid path")
    p = Path(name)
    if p.is_absolute():
        parts = p.relative_to(root).parts
    else:
        need(all(x not in ("", ".", "..") for x in name.split("/")), "Unsafe path")
        parts = PurePosixPath(name).parts
    need(parts and all(x not in ("", ".", "..") for x in parts), "Unsafe path")
    p = root
    for index, part in enumerate(parts):
        p = p / part
        mode = p.lstat().st_mode
        need(not stat.S_ISLNK(mode), "Symlink rejected")
        need(stat.S_ISDIR(mode) if index < len(parts)-1 or directory
             else stat.S_ISREG(mode), "Wrong file type")
    return p

def write_json(path, value):
    with path.open("x", encoding="utf-8", newline="\n") as out:
        out.write(json.dumps(value, sort_keys=True, indent=2) + "\n")

def valid_inventory(value, expected):
    need(isinstance(value, dict) and set(value) == set(expected), "Endpoint mismatch")
    for names in value.values():
        need(isinstance(names, list) and set(names) <= AXIOMS
             and len(names) == len(set(names)), "Unaccepted axiom")
    return value

class Inputs:
    def __init__(self, root):
        self.root, self.watched, self.evidence = root, {}, {}
        self.caller_envelope = None

    def file(self, name, expected=None, limit=TEXT_LIMIT, evidence=True):
        p = guarded(self.root, name)
        if name == "source_pins.json" and self.caller_envelope is not None:
            declared = self.caller_envelope["source_pins"]
            need(limit == TEXT_LIMIT and expected == declared["sha256"]
                 and p.stat().st_size == declared["bytes"], "Exact caller envelope mismatch")
            limit = declared["bytes"]
        actual = hash_file(p, limit)
        if expected is not None:
            need(isinstance(expected, str) and re.fullmatch(r"[0-9a-f]{64}", expected)
                 and actual[0] == expected, "Input hash mismatch: " + str(p))
        if p in self.watched:
            need(self.watched[p][:2] == actual, "Input changed during intake")
        self.watched[p] = (*actual, limit)
        if evidence:
            self.evidence[p] = actual
        return p

    def document(self, name, expected=None):
        p = self.file(name, expected)
        return json.loads(p.read_text(encoding="utf-8"))

    def action(self, value, master):
        need(value in master["actions"] and value.get("status") == "passed"
             and type(value.get("exit_code")) is int and value["exit_code"] == 0
             and value.get("wall_timeout") is False, "Unaccepted current action")
        self.file(value["log"], value["log_sha256"], OBJECT_LIMIT)

    def unchanged(self):
        for path, (digest, count, limit) in self.watched.items():
            need(hash_file(path, limit) == (digest, count), "Input changed before publication")

def files(ctx, name, binding, source_sha, object_sha):
    module_path = name.replace(".", "/")
    need(binding["source"] == "sources/" + module_path + ".lean"
         and binding["object"] == "lib/" + module_path + ".olean"
         and binding["source_sha256"] == source_sha, "Module/source binding mismatch")
    if "object_sha256" in binding:
        need(binding["object_sha256"] == object_sha, "Object binding mismatch")
    src = ctx.file("payload/" + binding["source"], source_sha, TEXT_LIMIT, False)
    obj = ctx.file("payload/" + binding["object"], object_sha, OBJECT_LIMIT, False)
    need(ctx.watched[obj][1] > 0, "Empty object")
    return src, obj

def new_target(ctx, pins, master, name):
    need(name in pins["targets"], "Unpinned target")
    row = master.get("targets", {}).get(name)
    if not row or row.get("status") != "passed":
        return None
    need(name in master["completed_targets"] and row["stage"] == "complete"
         and row["module"] == name, "Target is not complete")
    for flag in ("source_unchanged", "object_unchanged", "object_unchanged_after_replay",
                 "strict_object_and_replayed_object_identical"):
        need(row[flag] is True, "Missing same-object check")
    index = pins["target_order"].index(name)
    need(ctx.document("target-" + str(index) + ".json") == row, "Target/master differ")
    previous = pins["target_order"][:index]
    need(row["completed_predecessors"] == previous
         and all(master["targets"][p]["status"] == "passed" for p in previous)
         and row["predecessor_objects"] == {p: master["targets"][p]["object_sha256"] for p in previous},
         "Earlier target object bindings differ")
    binding = pins["targets"][name]
    src, obj = files(ctx, name, binding, row["source_sha256"], row["object_sha256"])
    need(guarded(ctx.root, row["source"]) == src and guarded(ctx.root, row["object"]) == obj,
         "Actual target paths differ")
    need(row["endpoints"] == binding["endpoints"], "Endpoint pins differ")
    inventory = valid_inventory(row["axioms"], binding["endpoints"])
    need(row["build_axioms"] == inventory, "Build/imported axioms differ")
    for key in ("build", "replay", "endpoint_audit"):
        ctx.action(row[key], master)
        if key != "replay":
            need("-DwarningAsError=true" in row[key]["command"], "Non-strict new target")
    script = ctx.file("AuditTarget" + str(index) + ".lean", row["audit_source_sha256"])
    expected = "import " + name + "\n" + "".join("#print axioms " + x + "\n" for x in row["endpoints"])
    need(script.read_bytes() == expected.encode(), "Audit script mismatch")
    return {"kind": "new_target_already_verified", "source": src, "object": obj,
            "selector": ["targets", name], "axioms": inventory}

def bind_publication_envelope(ctx, args):
    if args.caller_envelope_sha256 is None:
        return None
    value = ctx.document("publication-caller-envelope.json", args.caller_envelope_sha256)
    need(value["schema"] == "p196.exact-publication-caller-envelope.v1"
         and value["status"] == "BOUND_EXACT_REMAINING28_GENERIC_SEVENTEEN_OBSTRUCTION_SOURCE03_CONTROL02_CALLER"
         and value["native_guard"] == "query22_reviewed_remaining28_generic_seventeen_obstruction_source03_control02_native01"
         and value["inventory_blob"] == "f12b511d780c65702e29d6c1cc9a61dbfa23508e",
         "Caller envelope scope mismatch")
    order = value["target_order"]
    need(isinstance(order, list) and len(order) == 28 and len(set(order)) == 28
         and sha(json.dumps(order, separators=(",", ":")).encode()) ==
             "bd2f8e4550edb62db74e14e1ef8bb389007cd18c8819425a4bda426db230aa5e"
         and value["endpoint_audit_count"] == 41, "Remaining28 selection envelope mismatch")
    declared = value["source_pins"]
    need(declared["file"] == "source_pins.json" and type(declared["bytes"]) is int
         and 0 < declared["bytes"] <= OBJECT_LIMIT
         and declared["sha256"] == args.pins_sha256
         and re.fullmatch(r"[0-9a-f]{64}", declared["sha256"])
         and re.fullmatch(r"[0-9a-f]{40}", declared["blob"]), "Caller envelope identity invalid")
    helper = value["publication_helper"]
    need(hash_file(Path(__file__), TEXT_LIMIT) == (helper["sha256"], helper["bytes"]),
         "Caller envelope helper mismatch")
    ctx.caller_envelope = value
    return value

def validate_enveloped_caller(ctx, pins, envelope, selections, args):
    if envelope is None:
        return
    need(not args.recovered and selections == pins["target_order"] == envelope["target_order"]
         and set(pins["targets"]) == set(selections), "Envelope target order differs from caller")
    need(envelope["branch"] == pins["branch"], "Envelope branch differs from caller")
    need(sum(len(pins["targets"][n]["endpoints"]) for n in selections) == 41,
         "Envelope endpoint count differs from caller")
    helper = pins["publication_helper"]
    need(all(helper[k] == envelope["publication_helper"][k] for k in ("blob", "sha256", "bytes")),
         "Caller helper pin differs from envelope")
    expected_path = str(PurePosixPath(helper["path"]).parent / "CALLER_ENVELOPE.json")
    need(envelope["repository_path"] == expected_path and expected_path not in pins["public_files"],
         "Envelope must be an externally pinned acyclic control")
    raw = (ctx.root / "source_pins.json").read_bytes()
    need(hashlib.sha1(("blob " + str(len(raw)) + "\0").encode() + raw).hexdigest()
         == envelope["source_pins"]["blob"], "Caller Git blob differs from envelope")

def recovered_target(ctx, pins, master, name):
    need(name in RECOVERED_STATUS and name in pins["cache_reconstruction"],
         "Recovery is not explicitly pinned")
    row = master.get("cache_reconstruction", {}).get(name)
    if not row or row.get("status") != "EXACT_ACCEPTED_OBJECT_RECONSTRUCTED_PRIOR_REPLAY_REUSED":
        return None
    spec, binding = pins["cache_reconstruction"][name], pins["modules"][name]
    need(master["modules"][name] == binding and row["module"] == name,
         "Recovered module binding mismatch")
    index = pins["cache_reconstruction_order"].index(name)
    need(ctx.document("cache-reconstruction-" + str(index) + ".json") == row,
         "Recovery/master differ")
    for key in ("source_unchanged", "exact_accepted_object_identity"):
        need(row[key] is True, "Recovered identity not checked")
    for key in ("new_mathematical_result", "fresh_official_replay", "repeated_official_replay"):
        need(row[key] is False, "Incorrect recovery scope")
    need(row.get("completed_utc"), "Incomplete recovery")
    need(row["source_sha256"] == spec["source_sha256"], "Recovery source mismatch")
    need(row["expected_object_sha256"] == row["actual_object_sha256"] == spec["object_sha256"]
         and row["expected_object_bytes"] == row["actual_object_bytes"] == spec["object_bytes"],
         "Recovered object differs")
    src, obj = files(ctx, name, binding, spec["source_sha256"], spec["object_sha256"])
    need(ctx.watched[obj][1] == spec["object_bytes"], "Recovered object length differs")
    stem, evidence = name.rsplit(".", 1)[1], {}
    for suffix in ("VERIFIED.json", "paired.json", "audit.json"):
        item = pins["cache_evidence"][stem + "." + suffix]
        evidence[suffix] = ctx.document("payload/" + item["member"], item["sha256"])
    accepted, pair, audit = evidence["VERIFIED.json"], evidence["paired.json"], evidence["audit.json"]
    need(accepted["status"] == RECOVERED_STATUS[name] and accepted["module"] == name
         and accepted["source_sha256"] == spec["source_sha256"]
         and accepted["object_sha256"] == spec["object_sha256"], "Original acceptance differs")
    if stem == "SharedThird":
        need(accepted["original_source_unchanged"] is True, "Original source changed")
        pair_sha, audit_sha = accepted["verification_receipt_sha256"], accepted["imported_axiom_receipt_sha256"]
    else:
        need(accepted["source_unchanged"] is True and accepted["object_unchanged"] is True
             and accepted["strict_object_and_replayed_object_identical"] is True,
             "Original same-object check missing")
        pair_sha, audit_sha = accepted["paired_receipt_sha256"], accepted["endpoint_audit"]["sha256"]
    pair_pin = pins["cache_evidence"][stem + ".paired.json"]
    need(pair_sha == pair_pin["sha256"]
         and audit_sha == pins["cache_evidence"][stem + ".audit.json"]["sha256"],
         "Original receipt hash mismatch")
    key = row["original_replay_identity"]
    need(key == spec["reused_replay_key"] and key["document_member"] == pair_pin["member"]
         and key["document_sha256"] == pair_sha and key["json_selector"] == [1]
         and key["module"] == name and key["source_sha256"] == spec["source_sha256"]
         and key["object_sha256"] == spec["object_sha256"] and key["action"] == "replay"
         and key["original_exit_code"] == 0 and key["new_official_replay"] is False,
         "Original replay selector differs")
    need(isinstance(pair, list) and len(pair) == 2
         and [a["action"] for a in pair] == ["build", "replay"], "Original pair malformed")
    for action in pair:
        need(action["status"] == "PASS" and type(action["exit_code"]) is int
             and action["exit_code"] == 0 and action["module"] == name
             and action["source_sha256"] == spec["source_sha256"]
             and action["olean_sha256"] == spec["object_sha256"]
             and action["source_unchanged"] is True, "Original action not accepted")
    need(type(audit["exit_code"]) is int and audit["exit_code"] == 0
         and audit["object_sha256"] == spec["object_sha256"], "Original audit differs")
    inventory = valid_inventory(spec["expected_axioms"], spec["expected_axioms"])
    need(row["printed_axioms"] == accepted["axioms"] == inventory, "Recovery axioms differ")
    ctx.action(row["strict_build"], master)
    return {"kind": "exact_accepted_object_recovered_original_replay_reused",
            "source": src, "object": obj, "selector": ["cache_reconstruction", name],
            "original_replay_identity": key, "axioms": inventory}

def encode_object(source, destination, scratch):
    compressed = scratch / "object.gz"
    with source.open("rb") as inp, compressed.open("xb") as raw:
        with gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0, compresslevel=9) as out:
            for block in iter(lambda: inp.read(CHUNK), b""):
                out.write(block)
    gz_hash, gz_size = hash_file(compressed, OBJECT_LIMIT + 1024*1024)
    with compressed.open("rb") as inp, destination.open("xb") as out:
        for block in iter(lambda: inp.read(CHUNK), b""):
            out.write(base64.b64encode(block) + b"\n")
    restored = scratch / "roundtrip.gz"
    with destination.open("rb") as inp, restored.open("xb") as out:
        for line in inp:
            need(len(line) <= 65537 and line.endswith(b"\n"), "Invalid base64 line")
            out.write(base64.b64decode(line[:-1], validate=True))
    need(hash_file(restored, OBJECT_LIMIT + 1024*1024) == (gz_hash, gz_size),
         "Base64 roundtrip mismatch")
    h, count = hashlib.sha256(), 0
    with gzip.open(restored, "rb") as inp:
        for block in iter(lambda: inp.read(CHUNK), b""):
            count += len(block); need(count <= OBJECT_LIMIT, "Decoded object too large")
            h.update(block)
    need((h.hexdigest(), count) == hash_file(source), "Gzip roundtrip mismatch")
    b64_hash, b64_size = hash_file(destination, 2*OBJECT_LIMIT)
    compressed.unlink(); restored.unlink()
    return {"encoding": "gzip-mtime0-base64-lines", "compression_level": 9,
            "gzip_sha256": gz_hash, "gzip_bytes": gz_size,
            "base64_sha256": b64_hash, "base64_bytes": b64_size,
            "roundtrip_sha256": h.hexdigest(), "roundtrip_bytes": count}

def copy_checked(source, destination, expected, limit):
    with source.open("rb") as inp, destination.open("xb") as out:
        shutil.copyfileobj(inp, out, CHUNK)
    need(hash_file(destination, limit) == expected, "Published copy differs")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("gate-output", "repo-root", "report-dir", "pins-sha256", "source-commit"):
        parser.add_argument("--" + key, required=True)
    parser.add_argument("--target", action="append", default=[])
    parser.add_argument("--recovered", action="append", default=[])
    parser.add_argument("--caller-envelope-sha256")
    args = parser.parse_args()
    root, repo = Path(args.gate_output).resolve(strict=True), Path(args.repo_root).resolve(strict=True)
    need(root.is_dir() and repo.is_dir(), "Missing root")
    ctx = Inputs(root)
    envelope = bind_publication_envelope(ctx, args)
    selections = args.target + args.recovered
    if envelope is None:
        need(0 < len(selections) <= 32 and len(selections) == len(set(selections)),
             "Select one to thirty-two unique explicit modules")
    else:
        need(not args.recovered and selections == envelope["target_order"],
             "Select exactly the externally bound remaining28 order")
    need(all(len(n) <= 200 and re.fullmatch(r"P196(?:\.[A-Za-z_][A-Za-z0-9_]*)+", n)
             for n in selections), "Invalid module name")
    need(re.fullmatch(r"[0-9a-f]{40}", args.source_commit), "Invalid source commit")
    need(re.fullmatch(r"reports/research/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+/accepted-objects",
                      args.report_dir), "Destination must be a new accepted-objects report")
    need(all(x not in (".", "..") for x in args.report_dir.split("/")), "Unsafe destination")
    parent = guarded(repo, str(PurePosixPath(args.report_dir).parent), directory=True)
    destination = parent / "accepted-objects"
    need(not os.path.lexists(destination), "Never overwrite previous publication")
    master = ctx.document("strict-object-verification.json")
    pins = ctx.document("source_pins.json", args.pins_sha256)
    validate_enveloped_caller(ctx, pins, envelope, selections, args)
    need(master.get("status") in ("passed", "failed") and master.get("completed_utc"),
         "Gate has not completed")
    need(master["manifest_sha256"] == args.pins_sha256
         and master["source_commit"] == args.source_commit
         and master["branch"] == pins["branch"], "Gate/source pins differ")
    need(master["compiler_sha256"] == pins["expected_compiler_sha256"]
         and master["checker_sha256"] == pins["expected_checker_sha256"]
         and master["checker_commit"] == pins["checker_source_commit"],
         "Compiler/checker pins differ")
    selected, skipped = {}, {}
    for name in selections:
        item = (new_target(ctx, pins, master, name) if name in args.target
                else recovered_target(ctx, pins, master, name))
        if item is None:
            skipped[name] = "Not published: no complete accepted row"
        else:
            selected[name] = item
    with tempfile.TemporaryDirectory(prefix="accepted-object-publication-", dir=root) as temporary:
        stage = Path(temporary)
        evidence_dir = stage / "evidence"; evidence_dir.mkdir()
        object_dir = stage / "objects"; object_dir.mkdir()
        scratch = stage / "scratch"; scratch.mkdir()
        rows = {}
        for name, item in selected.items():
            src, obj = item["source"], item["object"]
            src_dest, obj_dest = object_dir / (name + ".lean"), object_dir / (name + ".olean.gz.b64")
            copy_checked(src, src_dest, ctx.watched[src][:2], TEXT_LIMIT)
            encoding = encode_object(obj, obj_dest, scratch)
            row = {key: value for key, value in item.items() if key not in ("source", "object")}
            row.update(module=name, source_sha256=ctx.watched[src][0], source_bytes=ctx.watched[src][1],
                       object_sha256=ctx.watched[obj][0], object_bytes=ctx.watched[obj][1],
                       original_source_path=str(src), original_object_path=str(obj),
                       source_file=src_dest.relative_to(stage).as_posix(),
                       encoded_object_file=obj_dest.relative_to(stage).as_posix(), **encoding)
            rows[name] = row
            write_json(object_dir / (name + ".json"), row)
        evidence = []
        for source, value in sorted(ctx.evidence.items(), key=lambda pair: str(pair[0])):
            dest = evidence_dir / (value[0] + ".raw")
            if not dest.exists():
                copy_checked(source, dest, value, OBJECT_LIMIT)
            evidence.append({"original_path": str(source), "sha256": value[0], "bytes": value[1],
                             "file": dest.relative_to(stage).as_posix()})
        ctx.unchanged()
        scratch.rmdir()
        payloads = {}
        for path in sorted(stage.rglob("*")):
            if path.is_file():
                digest, size = hash_file(path, 2*OBJECT_LIMIT)
                payloads[path.relative_to(stage).as_posix()] = {"sha256": digest, "bytes": size}
        manifest = {"schema": "p196.accepted-object-publication.v1",
                    "status": "BYTES_PRESERVED_FROM_EXPLICIT_ACCEPTED_RECEIPTS",
                    "source_commit": args.source_commit, "source_pins_sha256": args.pins_sha256,
                    "original_master_sha256": ctx.watched[root / "strict-object-verification.json"][0],
                    "original_gate_status": master["status"], "gate_completed_utc": master["completed_utc"],
                    "publication_helper_sha256": hash_file(Path(__file__), TEXT_LIMIT)[0],
                    "new_mathematical_credit": False, "compiler_or_replay_invoked": False,
                    "raw_receipts_preserved": True, "object_limit_bytes": OBJECT_LIMIT,
                    "selected": selections, "published": rows, "not_published": skipped,
                    "raw_evidence": evidence, "files": payloads}
        if envelope is not None:
            manifest["caller_envelope"] = {"sha256": args.caller_envelope_sha256,
                "bytes": ctx.watched[root / "publication-caller-envelope.json"][1],
                "source_pins_bytes": ctx.watched[root / "source_pins.json"][1],
                "inventory_blob": envelope["inventory_blob"], "selected_count": 28}
        write_json(stage / "manifest.json", manifest)
        manifest_hash = hash_file(stage / "manifest.json", TEXT_LIMIT)[0]
        with (stage / "manifest.sha256").open("x", encoding="ascii") as out:
            out.write(manifest_hash + "  manifest.json\n")
        ctx.unchanged()
        destination.mkdir()
        try:
            paths = sorted(stage.rglob("*"), key=lambda x: (x.name == "manifest.json", str(x)))
            for source in paths:
                dest = destination / source.relative_to(stage)
                if source.is_dir():
                    dest.mkdir(parents=True, exist_ok=True)
                else:
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    expected = hash_file(source, 2*OBJECT_LIMIT)
                    copy_checked(source, dest, expected, 2*OBJECT_LIMIT)
            ctx.unchanged()
        except BaseException:
            shutil.rmtree(destination)
            raise
    print(json.dumps({"status": "published", "directory": str(destination),
                      "manifest_sha256": manifest_hash, "modules": list(selected),
                      "not_published": skipped}, sort_keys=True))

if __name__ == "__main__":
    main()
