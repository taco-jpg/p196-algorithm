#!/usr/bin/env python3
"""Transport existing official Gate12 keys into an exact restored A6 cache.

This file never invokes Lean, lake, lean4checker, tools/verify.py, or a solver.
The protected verifier is read as data. Only its pinned replay_key function is
loaded via AST; importing the verifier itself would execute its top-level gate.
Review mode is read-only for the working cache. Import mode requires the exact
review receipt, validates every input again, and preserves the original bytes.
"""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import tempfile
import zipfile

PINS = {
    "repository": "taco-jpg/p196-algorithm",
    "gate12_source": "3be5df40d01b1b7a2583097fac19ecb983d4adf2",
    "gate12_run": 51576611785,
    "gate12_job": 159408062222,
    "gate12_artifact": 17762999876,
    "gate12_zip_bytes": 292210,
    "gate12_zip_sha256": "7a4f181c6a09a9ed85e2eecf01e6228ba2dd82fcf4e1f3ad2acc716e65188ac7",
    "gate12_report_member": "direct196-e764-verification.json",
    "gate12_report_sha256": "1626ebe3911ec0ef2a2b30b351a4b8dc36375372e73b77d3c05214ffec7af840",
    "a6_source": "b22aec9e3fb24a372f956535e3ce1804ea1648ae",
    "a6_run": 51635700482,
    "a6_manifest_sha256": "15bf3c147a4502a6e533c18ecfb3e73bf8c775b5ba72e84f059cc15e1bcc3bf1",
    "a6_report_sha256": "b0d7eb17c7a4ec0ab2b81cf290c934ccad78d5034703c3799f5c6962500c7b81",
    "a6_ledger_sha256": "5bfeef6ca0a1637578a6caf939224301fd450e5e626313f63ac3121ccde78d09",
    "map_sha256": "0a3734f8d0c07a1a38dc6c714589b43011bc79a8ac4df620aed5819c984d061a",
    "inventory_sha256": "1240ea3770173845e823b1df6ea83baa305adb38b75262bfbcd191481792fbfc",
    "toolchain": "leanprover/lean4:v4.19.0",
    "protected": {
        "tools/verify.py": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
        "tools/lean_source.py": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764",
        "lean/lean-toolchain": "55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea",
        "lean/lakefile.toml": "e9ea9a8bac505b92328460ea6d2c7dd9faf7266aeeef5768f5afb087c0db1647",
        "lean/lake-manifest.json": "93f51e0e533f935c6b2cace71b8de50ba507f5b8608b8373b84c226067ad3331",
    },
}

HEX64 = re.compile(r"[0-9a-f]{64}\Z")
MODULE = re.compile(r"P196(?:\.[A-Za-z_][A-Za-z_0-9]*)+\Z")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def strict_json(data):
    def pairs(items):
        out = {}
        for key, value in items:
            require(key not in out, "duplicate JSON key: " + key)
            out[key] = value
        return out
    return json.loads(data, object_pairs_hook=pairs)


def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def pinned_bytes(path, wanted, limit=16 * 1024 * 1024):
    require(path.is_file(), "missing input: " + str(path))
    require(path.stat().st_size <= limit, "oversized input: " + str(path))
    data = path.read_bytes()
    require(sha(data) == wanted, "input digest: " + str(path))
    return data


def pinned_gate12_report(archive):
    data = pinned_bytes(archive, PINS["gate12_zip_sha256"])
    require(len(data) == PINS["gate12_zip_bytes"], "original artifact byte count")
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        require(names == [PINS["gate12_report_member"]], "original artifact member set")
        item = z.getinfo(names[0])
        require(not item.is_dir() and not stat.S_ISLNK(item.external_attr >> 16),
                "nonregular original report member")
        require(item.file_size <= 8 * 1024 * 1024, "oversized original report")
        report = z.read(item)
    require(sha(report) == PINS["gate12_report_sha256"], "original report digest")
    return data, report


def validate_report(report, source, modules, fresh, reused):
    require(report["status"] == "passed" and report["errors"] == [], "unaccepted report")
    require(report["source_commit"] == source, "report source commit")
    require(report["toolchain"] == PINS["toolchain"], "report toolchain")
    require(report["verification_script_sha256"] == PINS["protected"]["tools/verify.py"],
            "report verifier")
    require(report["verification_support_sha256"]["lean_source.py"] ==
            PINS["protected"]["tools/lean_source.py"], "report source parser")
    require(set(report["allowed_axioms"]) == {"propext", "Quot.sound", "Classical.choice"},
            "report axiom policy")
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        require(report["phases"][phase]["status"] == "passed", "report phase: " + phase)
        require(report["phases"][phase].get("errors", []) == [], "report phase errors")
    replay = report["phases"]["kernel_replay"]
    require(replay["module_count"] == modules and replay["incomplete_count"] == 0,
            "report replay scope")
    require(replay["requested_replay_count"] == fresh and
            replay["accepted_unchanged_count"] == reused, "report replay provenance")
    keys = replay["accepted_module_keys"]
    require(len(keys) == modules and all(MODULE.fullmatch(m) and HEX64.fullmatch(k)
                                        for m, k in keys.items()), "official key map")
    require(set(report["requested_build_modules"]) == set(keys), "report build/key scope")
    require(report["phases"]["build"]["returncode"] == 0 and
            report["phases"]["build"]["selected_module_count"] == modules,
            "report build acceptance")
    return keys


def checked_file(root, relative, expected, size=None):
    path = root / relative
    require(path.is_file(), "missing staged file: " + str(relative))
    digest = hashlib.sha256()
    count = 0
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            count += len(block)
            digest.update(block)
    require(digest.hexdigest() == expected, "staged file digest: " + str(relative))
    require(size is None or count == size, "staged file size: " + str(relative))
    return {"path": str(relative), "sha256": expected, "bytes": count}


def load_original_replay_key(root):
    raw = pinned_bytes(root / "tools/verify.py", PINS["protected"]["tools/verify.py"])
    parsed = ast.parse(raw.decode("utf-8"), filename="tools/verify.py")
    matches = [n for n in parsed.body if isinstance(n, ast.FunctionDef)
               and n.name == "replay_key"]
    require(len(matches) == 1, "unique original replay_key")
    fn = matches[0]
    require([a.arg for a in fn.args.args] == ["m"] and not fn.decorator_list,
            "original replay_key signature")
    # Never import or execute the module's top-level statements.
    isolated = ast.Module(body=[fn], type_ignores=[])
    scope = {"hashlib": hashlib, "os": os, "LEAN": str(root / "lean"),
             "TOOLCHAIN": PINS["toolchain"]}
    exec(compile(isolated, "pinned-tools-verify-replay-key-only", "exec"), scope)
    return scope["replay_key"], sha(ast.get_source_segment(raw.decode(), fn).encode())


def select_existing_keys(modules, old_ledger, a6_keys, gate12_keys, key_of):
    """No key is invented: each value must already occur in an original report."""
    rows = []
    imports = {}
    for module in sorted(modules):
        current = key_of(module)
        require(current is not None and HEX64.fullmatch(current), "missing replay bytes")
        if module in a6_keys:
            origin, wanted = "original_A6_report", a6_keys[module]
        else:
            require(module in gate12_keys, "missing original Gate12 acceptance: " + module)
            origin, wanted = "original_Gate12_report", gate12_keys[module]
        require(current == wanted, "original acceptance key mismatch: " + module)
        present = module in old_ledger
        if present:
            require(old_ledger[module] == wanted, "conflicting original ledger key: " + module)
        else:
            require(origin == "original_Gate12_report", "missing original A6 ledger entry")
            imports[module] = wanted
        rows.append({"module": module, "accepted_key": wanted,
                     "origin": origin, "already_in_original_A6_ledger": present})
    return imports, rows


def validate(root, args):
    root = root.resolve()
    require((root / "lean/lean-toolchain").read_text().strip() == PINS["toolchain"],
            "current toolchain")
    require(not (root / "lean/lakefile.lean").exists(), "alternate Lake configuration")
    protected = [checked_file(root, path, digest)
                 for path, digest in PINS["protected"].items()]
    map_raw = pinned_bytes(args.publication_map, PINS["map_sha256"])
    inventory_raw = pinned_bytes(args.inventory, PINS["inventory_sha256"])
    manifest_raw = pinned_bytes(args.a6_manifest, PINS["a6_manifest_sha256"])
    a6_raw = pinned_bytes(args.a6_report, PINS["a6_report_sha256"])
    ledger_path = root / "lean/.lake/kernel-replay-ok.json"
    ledger_raw = pinned_bytes(ledger_path, PINS["a6_ledger_sha256"])
    zip_raw, gate12_raw = pinned_gate12_report(args.gate12_archive)
    publication = strict_json(map_raw)
    inventory = strict_json(inventory_raw)
    manifest = strict_json(manifest_raw)
    a6 = strict_json(a6_raw)
    gate12 = strict_json(gate12_raw)
    old_ledger = strict_json(ledger_raw)
    require(isinstance(old_ledger, dict), "original ledger map")
    a6_keys = validate_report(a6, PINS["a6_source"], 16, 15, 1)
    gate12_keys = validate_report(gate12, PINS["gate12_source"], 81, 81, 0)
    require(all(old_ledger.get(m) == k for m, k in a6_keys.items()), "original A6 ledger binding")

    require(publication["accepted_snapshot"]["commit"] == PINS["a6_source"],
            "publication source provenance")
    additions = publication["additions"]
    reused = publication["identical_main_reuse"]
    expected = {r["module"]: r["source_sha256"] for r in additions + reused}
    require(len(additions) == 85 and len(reused) == 55 and len(expected) == 140,
            "exact publication closure")
    require(len({r["module"] for r in additions}) == 85, "duplicate publication module")
    modules = {r["module"] for r in additions}
    require(all(MODULE.fullmatch(m) for m in expected), "publication module spelling")
    require(manifest["source_commit"] == PINS["a6_source"] and
            str(manifest["run_id"]) == str(PINS["a6_run"]) and
            str(manifest["run_attempt"]) == "1", "original manifest provenance")
    require(manifest["source_closure_complete"] and manifest["object_closure_complete"]
            and manifest["missing_sources"] == [] and manifest["missing_objects"] == [],
            "incomplete original closure")
    require(manifest["module_count"] == 140 and len(manifest["modules"]) == 140,
            "original closure size")
    require({r["module"] for r in manifest["modules"]} == set(expected),
            "original/current closure mismatch")
    bindings = []
    for row in manifest["modules"]:
        module = row["module"]
        require(row["source_sha256"] == expected[module] ==
                a6["source_modules_sha256"][module], "source provenance: " + module)
        stem = "lean/" + module.replace(".", "/")
        files = row["files"]
        required = {stem + ext for ext in (".lean", ".olean", ".trace")}
        require(len(files) == 3 and {x["path"] for x in files} == required,
                "complete original source/object/trace triplet: " + module)
        for item in files:
            relative = item["path"]
            p = PurePosixPath(relative)
            require(not p.is_absolute() and ".." not in p.parts and "\\" not in relative,
                    "unsafe original manifest path")
            current = relative if relative.endswith(".lean") else (
                "lean/.lake/build/lib/lean/" + relative.removeprefix("lean/"))
            bindings.append(checked_file(root, current, item["sha256"], item["bytes"]))
        if module in modules and module not in a6_keys:
            require(gate12["source_modules_sha256"].get(module) == expected[module],
                    "Gate12 source differs: " + module)
    require(len(bindings) == 420, "complete current byte binding")
    require(inventory["status"] == "READ_ONLY_ORIGINAL_NATIVE_LEDGER_INVENTORY" and
            inventory["ledger_sha256"] == PINS["a6_ledger_sha256"] and
            inventory["lean_invocations"] == 0 and
            inventory["ledger_entries_modified"] is False, "inventory provenance")
    entries = inventory["modules"]
    require(len(entries) == 85 and {r["module"] for r in entries} == modules,
            "inventory publication scope")
    require(all(r["source_matches"] and r["object_present"] and r["trace_present"]
                for r in entries), "inventory missing bytes")
    replay_key, fn_sha = load_original_replay_key(root)
    imported, rows = select_existing_keys(modules, old_ledger, a6_keys, gate12_keys, replay_key)
    expected_missing = {r["module"] for r in entries if not r["ledger_key_matches"]}
    require(set(imported) == expected_missing and len(imported) == 68, "exact missing-key set")
    require(sum(r["already_in_original_A6_ledger"] for r in rows) == 17,
            "exact original-key reuse count")
    merged = dict(old_ledger)
    merged.update(imported)
    require(all(merged[m] == k for m, k in old_ledger.items()), "existing ledger mutation")
    merged_raw = encoded(merged)
    head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=root, check=True,
                          text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE).stdout.strip()
    require(re.fullmatch(r"[0-9a-f]{40}", head), "current immutable checkout")
    receipt = {
        "schema": 1, "status": "ORIGINAL_ACCEPTANCE_KEYS_VALIDATED_FOR_IMPORT",
        "current_checkout": head, "toolchain": PINS["toolchain"],
        "original_provenance": PINS, "protected_inputs": protected,
        "source_object_trace_bindings": bindings, "module_acceptance_bindings": rows,
        "original_A6_ledger_bytes": len(ledger_raw),
        "original_A6_ledger_sha256": sha(ledger_raw),
        "working_ledger_after_import_sha256": sha(merged_raw),
        "preexisting_keys_to_import": imported,
        "original_replay_key_function_sha256": fn_sha,
        "counts": {"closure_modules": 140, "bound_files": 420, "publication_modules": 85,
                   "already_matching": 17, "preexisting_Gate12_keys_to_import": 68},
        "working_ledger_written": False, "new_kernel_acceptance_claimed": False,
        "lean_calls": 0, "checker_calls": 0, "protected_verifier_changed": False,
    }
    originals = {
        "Gate12.original.zip": zip_raw, "Gate12.original.json": gate12_raw,
        "A6.original_manifest.json": manifest_raw, "A6.original_report.json": a6_raw,
        "A6.original_kernel_replay_ok.json": ledger_raw,
        "publication_map.original.json": map_raw, "native_inventory.original.json": inventory_raw,
    }
    return receipt, originals, merged_raw, ledger_path


def preserve(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        require(path.is_file() and path.read_bytes() == data, "evidence collision: " + str(path))
    else:
        with path.open("xb") as f:
            f.write(data)
    require(path.read_bytes() == data, "evidence readback: " + str(path))


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--root", type=Path, default=Path.cwd())
    p.add_argument("--mode", choices=("review", "import"), default="review")
    p.add_argument("--gate12-archive", type=Path, required=True)
    p.add_argument("--a6-manifest", type=Path, required=True)
    p.add_argument("--a6-report", type=Path, required=True)
    p.add_argument("--publication-map", type=Path, required=True)
    p.add_argument("--inventory", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--review-receipt", type=Path)
    args = p.parse_args()
    root, out = args.root.resolve(), args.out.resolve()
    require(not out.is_relative_to(root / "lean") and not out.is_relative_to(root / "tools"),
            "evidence output must not modify active/protected inputs")
    require(args.mode == "import" or args.review_receipt is None, "unexpected import receipt")
    receipt, originals, merged_raw, ledger = validate(root, args)
    review_raw = encoded(receipt)
    if args.mode == "import":
        require(args.review_receipt is not None, "import requires the completed review receipt")
        require(args.review_receipt.read_bytes() == review_raw, "review/current inputs changed")
    for name, raw in originals.items():
        preserve(out / name, raw)
    preserve(out / "review.json", review_raw)
    if args.mode == "import":
        require(sha(ledger.read_bytes()) == PINS["a6_ledger_sha256"], "ledger changed before import")
        # Only the derived working cache changes. The exact official original is retained above.
        with tempfile.NamedTemporaryFile(dir=ledger.parent, prefix=".gate12-import-", delete=False) as f:
            temporary = Path(f.name)
            f.write(merged_raw)
            f.flush()
            os.fsync(f.fileno())
        try:
            os.replace(temporary, ledger)
        finally:
            if temporary.exists():
                temporary.unlink()
        require(ledger.read_bytes() == merged_raw, "working ledger import readback")
        done = {"schema": 1, "status": "IMPORTED_PREEXISTING_OFFICIAL_REPORT_KEYS",
                "review_sha256": sha(review_raw), "working_ledger_sha256": sha(merged_raw),
                "imported_keys": 68, "existing_original_entries_preserved": True,
                "new_kernel_acceptance_claimed": False, "lean_calls": 0, "checker_calls": 0}
        preserve(out / "import.json", encoded(done))
    print(json.dumps({"status": receipt["status"] if args.mode == "review" else done["status"],
                      "review_sha256": sha(review_raw), "preexisting_imports": 68,
                      "lean_calls": 0, "checker_calls": 0}, sort_keys=True))


if __name__ == "__main__":
    main()
