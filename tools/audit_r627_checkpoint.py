"""Content-bound audit of the frozen PR527 r627 continuation.

These two exact manifest paths have different relative bases. The original
manifest remains at its original location and has the original Git blob ID;
the continuation copy adds exactly one LF. This validator verifies historical
custody and recorded receipts, not a new Lean run or registry integration.
"""
import base64
import gzip
import hashlib
import json
from pathlib import Path, PurePosixPath
import posixpath
import re

BASE = "research/checkpoints/canonical-alternating-121"
PHYSICAL_BASE = "research/digit-carry/alternating-sums/source-history/mod-121-and-1331"
PACKET = BASE + "/continuation-r627"
NEW = PACKET + "/manifest.json"
PREVIOUS = PACKET + "/previous-manifest.json"
ORIGINAL = BASE + "/evidence/manifest.json"
ORIGINAL_COMMIT = "359319ed25feb4189e13cc0971b3042b20474ba4"
ORIGINAL_BLOB = "a282538dadd6656eaf8ab78ffcf2f76a42daeda1"
COPY_BLOB = "db0d2d66ca4f15d04a95fe1bd4eeed0f5c5f3d0c"
NEW_BLOB = "3e6f7fd0675c60360ec832c859eb2af193c86636"
SUMS_BLOB = "e032b0123c5290933c8ab221639544ce64c4e013"
CANONICAL_NEW_BLOB = "ee919e87739b716c52f2cb3a6a0b45b7d4791163"
CANONICAL_COPY_BLOB = "2feb7a75c5062fb3a86c90d994a3fb524b2f46c0"
CANONICAL_SUMS_BLOB = "49f4a2f40fe2db1dae06b0dabe0f729ff3ae0a40"
SUMS = PACKET + "/SHA256SUMS"
MODULES = {"LowTotals": 4, "LowConstruct": 5, "LowScalar": 4,
           "ScalarObstruction": 10, "LowEight": 3}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = ["-DwarningAsError=true", "-DElab.async=false", "-j1"]


# Exact byte-preserving import moves supplied by the physical layout repair.
# The original logical names remain in every frozen manifest and receipt.
CANONICAL_IMPORT_PATHS = {
    "research/checkpoints/canonical-alternating-121/continuation-r627/imports/P196/Agent2SaturatedProfile/ExteriorCharge.lean.in": "research/digit-carry/alternating-sums/source-history/mod-121-and-1331/continuation-r627/imports/saturated-profiles/ExteriorCharge.lean.in",
    "research/checkpoints/canonical-alternating-121/continuation-r627/imports/P196/Drafts/Agent120NeutralBandCalibration/A120Base.lean.in": "research/digit-carry/alternating-sums/source-history/mod-121-and-1331/continuation-r627/imports/neutral-band-calibration/Base.lean.in",
    "research/checkpoints/canonical-alternating-121/continuation-r627/imports/P196/Drafts/Agent120NeutralBandCalibration/A120Template.lean.in": "research/digit-carry/alternating-sums/source-history/mod-121-and-1331/continuation-r627/imports/neutral-band-calibration/Template.lean.in",
    "research/checkpoints/canonical-alternating-121/continuation-r627/imports/P196/Drafts/D20261015Agent2ComplementarySearchAlternatingCharge/AlternatingCharge.lean.in": "research/digit-carry/alternating-sums/source-history/mod-121-and-1331/continuation-r627/imports/complementary-search/AlternatingCharge.lean.in",
}

# These three reviewed context-prefix additions are not arbitrary translations.
# Both the physical complete body and the recovered complete original must
# match their own independent Git/SHA256/byte identities.
README_CONTEXT_COMMIT = "126967e788dd32598dbf63c6974dee38640b2a04"
README_CONTEXT_BINDINGS = {
    "research/checkpoints/canonical-alternating-121/README.md": {
    "current": ("f2438dfb69e38bc92353a5bcf52101a99dd01e0c", "a86f2cc40cff104912d3e6ecbb7601737e3b531048d655b0f7d196beb7e629f2", 14101),
    "original": ("28a5646b848de111a97956fbab48bc18689d5507", "a753351c515d063a240d01ab8982b62aba2ec7eef469747acece70334fd84355", 13341),
    "prefix_bytes": 760,
},
    "research/checkpoints/canonical-alternating-121/continuation-r627/README.md": {
    "current": ("fa72b7357cc7c3ff7d445386692b8e666274f75b", "907df7bffb17511dbbf246e793baba965276b8e94b63a46b481ee6cfdec33737", 10947),
    "original": ("a8065cdc8ae1f5a871f6435d6da1940d3395509b", "30ed8088f61928df6c1ce2b99c1c8b3d2706904e1ea980d116c472ae13402bcf", 10166),
    "prefix_bytes": 781,
},
    "research/checkpoints/canonical-alternating-121/pending/STATUS.md": {
    "current": ("6fd7fc11fdeba2f454fbe76f707eff98e59bdcc4", "05a1a7fedb24098dde51ac709a833ac3fe265f254da5193609a5e8ff4b8e4bc8", 1259),
    "original": ("7673a535cf41249a72d322ca4a23cebffc2ea20c", "3d695d80240e5a2d8981c46f81be73bb697d66a85f5314f1eb2aaae3d6147ccd", 488),
    "prefix_bytes": 771,
},
}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def safe_path(path):
    return (isinstance(path, str) and bool(path) and path != "."
            and not path.startswith("/") and "\\" not in path and "\0" not in path
            and ".." not in PurePosixPath(path).parts
            and PurePosixPath(path).as_posix() == path)


def original_path(path):
    for original, current in CANONICAL_IMPORT_PATHS.items():
        if path == current:
            return original
    if path == PHYSICAL_BASE or path.startswith(PHYSICAL_BASE + "/"):
        path = BASE + path[len(PHYSICAL_BASE):]
    return path


def locate(root, path):
    """Resolve only the named checkpoint and its four exact import moves."""
    require(safe_path(path), "Unsafe retained path: " + str(path))
    path = original_path(path)
    original = root / path
    candidates = [original]
    if path == BASE or path.startswith(BASE + "/"):
        candidates.append(root / (PHYSICAL_BASE + path[len(BASE):]))
    if path in CANONICAL_IMPORT_PATHS:
        candidates.append(root / CANONICAL_IMPORT_PATHS[path])
    present = [candidate for candidate in candidates
               if candidate.exists() or candidate.is_symlink()]
    require(len(present) <= 1, "Ambiguous original/current r627 payload: " + path)
    if present:
        return present[0]
    # A missing original-context payload remains missing. Never substitute an
    # unlisted location or silently recreate a permanent compatibility path.
    return original if (root / BASE).is_dir() else candidates[-1]


def historical_readme(path, raw, *, digest, size, git_blob):
    binding = README_CONTEXT_BINDINGS.get(path)
    if binding is None:
        return None
    current = (blob(raw), sha(raw), len(raw))
    if current != binding["current"]:
        return None
    expected = binding["original"]
    if (digest != expected[1] or (size is not None and size != expected[2])
            or (git_blob is not None and git_blob != expected[0])):
        return None
    original = raw[binding["prefix_bytes"]:]
    require((blob(original), sha(original), len(original)) == expected,
            "Exact r627 document prefix inverse differs")
    return original, binding


def read(root, manifest, path, rows, *, digest=None, size=None, git_blob=None,
         historical=None, role="frozen-r627-payload"):
    require(safe_path(path), "Unsafe retained path: " + str(path))
    candidate = locate(root, path)
    row = {"manifest": manifest, "declared_path": historical or path,
           "role": role, "resolved_path": candidate.relative_to(root).as_posix()}
    if historical is not None:
        row.update(original_manifest=ORIGINAL, original_commit=ORIGINAL_COMMIT)
    if digest is not None:
        row["expected_sha256"] = digest
    if size is not None:
        row["expected_bytes"] = size
    if git_blob is not None:
        row["expected_git_blob_sha1"] = git_blob
    rows.append(row)
    if (not candidate.is_file() or candidate.is_symlink()
            or not candidate.resolve().is_relative_to(root.resolve())):
        row["status"] = "missing"
        raise ValueError("Missing retained payload: " + path)
    raw = candidate.read_bytes()
    row.update(bytes=len(raw), actual_sha256=sha(raw))
    if git_blob is not None:
        row["actual_git_blob_sha1"] = blob(raw)
    projected = historical_readme(path, raw, digest=digest, size=size, git_blob=git_blob)
    checked = raw
    if projected is not None:
        checked, binding = projected
        row.update(actual_git_blob_sha1=binding["current"][0],
                   snapshot_git_blob_sha1=binding["original"][0],
                   snapshot_sha256=binding["original"][1],
                   snapshot_bytes=binding["original"][2],
                   recorded_source_commit=README_CONTEXT_COMMIT,
                   historical_document_context=True,
                   exact_prefix_bytes=binding["prefix_bytes"],
                   compiler_acceptance_claimed=False, canonical_acceptance_claimed=False,
                   detail="Exact current document and lossless original prefix inverse checked; historical custody only.")
    if ((digest is not None and sha(checked) != digest)
            or (git_blob is not None and blob(checked) != git_blob)):
        row["status"] = "digest-mismatch"
        raise ValueError("Altered retained payload: " + path)
    if size is not None and len(checked) != size:
        row["status"] = "size-mismatch"
        raise ValueError("Wrong retained payload size: " + path)
    row["status"] = "verified-historical-map" if historical is not None else "verified"
    return checked


def canonical_mode(root):
    # PR531 preserved all three originals while creating a current-location
    # inventory. Do not silently fall back if only part of the custody set exists.
    originals = [locate(root, p + ".original").exists()
                 for p in (NEW, PREVIOUS, SUMS)]
    require(all(originals) or not any(originals),
            "Incomplete canonical-original custody set")
    return all(originals)


def prior_manifest(root, name, rows, copy=None, *, canonical=False):
    original = read(root, name, ORIGINAL, rows, git_blob=ORIGINAL_BLOB,
                    role="original-pr527-manifest")
    if copy is None:
        copy = read(root, name, PREVIOUS + (".original" if canonical else ""),
                    rows, git_blob=COPY_BLOB, role="copied-pr527-manifest")
    require(blob(copy) == COPY_BLOB and copy == original + b"\n",
            "Previous manifest is not the exact original plus one LF")
    old = json.loads(original)
    require(len(old["files"]) == 56 and len(old["modules"]) == 12
            and len(old["dependencies"]) == 14, "Prior manifest scope changed")
    return old


def previous(root, name, value, rows):
    canonical = canonical_mode(root)
    old = prior_manifest(root, name, rows, canonical=canonical)
    if canonical:
        live = read(root, name, PREVIOUS, rows, git_blob=CANONICAL_COPY_BLOB,
                    role="canonical-pr527-manifest")
        require(json.loads(live) == value, "Canonical previous JSON differs")
        expected = dict(old)
        expected["files"] = {
            posixpath.relpath(posixpath.normpath(posixpath.join(BASE, "evidence", path)),
                              PACKET): item for path, item in old["files"].items()}
        copy_path = PREVIOUS + ".original"
        copy_raw = read(root, name, copy_path, rows, git_blob=COPY_BLOB,
                        role="canonical-pr527-original-copy")
        expected["files"]["previous-manifest.json.original"] = {
            "bytes": len(copy_raw), "sha256": sha(copy_raw)}
        receipt = value.get("historical_location_receipt", {})
        require(receipt.get("source_manifest") == "../evidence/manifest.json"
                and receipt.get("original_copy") == "previous-manifest.json.original"
                and receipt.get("original_sha256") == sha(copy_raw),
                "Canonical previous location receipt differs")
        require({k: v for k, v in value.items()
                 if k != "historical_location_receipt"} == expected,
                "Canonical previous changed historical metadata or mappings")
    else:
        require(value == old, "Copied manifest JSON differs from original")
    # Resolve relative names against the original evidence directory, NOT
    # continuation-r627. All 56 original targets remain in this exact archive.
    for target, item in old["files"].items():
        path = posixpath.normpath(posixpath.join(BASE, "evidence", target))
        require(path.startswith(BASE + "/") and safe_path(path),
                "Prior manifest path escaped original archive")
        require(re.fullmatch(r"[0-9a-f]{64}", item["sha256"])
                and type(item["bytes"]) is int and item["bytes"] >= 0,
                "Malformed prior file identity")
        read(root, name, path, rows, digest=item["sha256"], size=item["bytes"],
             historical=target, role="historical-r627-relative-base")


def checked_object(raw, expected):
    obj = gzip.decompress(base64.b64decode(b"".join(raw.split()), validate=True))
    require(sha(obj) == expected, "Decoded object identity differs")
    return obj


def stage_command(module, stage, command):
    rel = module.replace(".", "/")
    require(isinstance(command, list) and bool(command)
            and all(isinstance(x, str) for x in command), "Malformed stage command")
    executable = Path(command[0]).name
    expected = {
        "compile": ["lean", *FLAGS, "-o", rel + ".olean", rel + ".lean"],
        "replay": ["lean4checker", module],
        "audit": ["lean", *FLAGS, module + "Audit.lean"],
    }[stage]
    require([executable, *command[1:]] == expected,
            "Wrong historical stage command: " + module + "/" + stage)


def stage_log(raw, command):
    lines = raw.decode().splitlines()
    require(bool(lines) and lines[0].startswith("COMMAND ")
            and json.loads(lines[0][8:]) == command
            and [line for line in lines if line.startswith("EXIT ")] == ["EXIT 0"],
            "Historical command/exit log differs from receipt")


def audit_log(raw, expected):
    actual = {}
    for endpoint, axioms in re.findall(
            r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
            raw.decode(), re.M):
        require(endpoint not in actual, "Duplicate endpoint in imported audit")
        actual[endpoint] = {a.strip() for a in axioms.split(",") if a.strip()}
    require(actual == {e: set(a) for e, a in expected.items()},
            "Imported audit endpoint or axiom correspondence differs")


def continuation(root, name, value, rows):
    canonical = canonical_mode(root)
    raw = read(root, name, NEW + (".original" if canonical else ""), rows,
               git_blob=NEW_BLOB, role="frozen-r627-manifest")
    frozen = json.loads(raw)
    sums = read(root, name, SUMS + (".original" if canonical else ""),
                rows, git_blob=SUMS_BLOB, role="frozen-r627-checksum-inventory")

    def checksum_payloads(inventory, original_view=False):
        payloads = {}
        for line in inventory.decode().splitlines():
            match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
            require(match is not None, "Malformed checksum entry")
            digest, path = match.groups()
            require(safe_path(path) and path not in payloads,
                    "Unsafe or duplicate checksum path")
            mapped = path + (".original" if original_view and path in {
                "manifest.json", "previous-manifest.json"} else "")
            payloads[path] = read(root, name, PACKET + "/" + mapped, rows,
                                  digest=digest)
        return payloads

    payloads = checksum_payloads(sums, original_view=canonical)
    require(len(payloads) == 119, "Frozen checksum scope changed")
    old = prior_manifest(root, name, rows, payloads["previous-manifest.json"],
                         canonical=canonical)
    if canonical:
        live = read(root, name, NEW, rows, git_blob=CANONICAL_NEW_BLOB,
                    role="canonical-r627-manifest")
        require(json.loads(live) == value, "Canonical continuation JSON differs")
        require({k: v for k, v in value.items()
                 if k not in {"files", "canonical_transport_view"}} == frozen,
                "Canonical continuation changed historical metadata")
        transport = value.get("canonical_transport_view", {})
        require(transport.get("original_manifest") == "manifest.json.original"
                and transport.get("original_manifest_sha256") == sha(raw)
                and transport.get("original_SHA256SUMS") == "SHA256SUMS.original"
                and transport.get("original_SHA256SUMS_sha256") == sha(sums),
                "Canonical transport receipt differs")
        live_sums = read(root, name, SUMS, rows, git_blob=CANONICAL_SUMS_BLOB,
                         role="canonical-r627-checksum-inventory")
        live_payloads = checksum_payloads(live_sums)
        require(set(live_payloads) == set(payloads) | {
            "manifest.json.original", "previous-manifest.json.original", "SHA256SUMS.original"},
            "Canonical checksum scope differs")
        expected_files = {p: {"bytes": len(data), "sha256": sha(data)}
                          for p, data in live_payloads.items() if p != "manifest.json"}
        require(value.get("files") == expected_files and len(expected_files) == 121,
                "Canonical continuation inventory differs")
        # Check the independently pinned previous location mapping too.
        previous(root, PREVIOUS, json.loads(live_payloads["previous-manifest.json"]), rows)
    else:
        require(frozen == value, "Continuation manifest JSON differs")
    value = frozen
    require(value["prior_manifest_commit"] == ORIGINAL_COMMIT
            and value["status"] == "LEAN_CHECKED" and value["p196_status"] == "UNDECIDED"
            and value["toolchain"] == old["toolchain"] == "leanprover/lean4:v4.19.0",
            "Historical packet identity/status changed")
    modules, deps = value["new_modules"], value["dependencies"]
    require(set(modules) == set(MODULES) and len(deps) == 22
            and value["new_endpoint_count"] == 26, "New module/dependency scope differs")
    all_endpoints = set()
    fresh = json.loads(payloads["evidence/fresh-reproduction/verification.json"])
    fresh_rows = {(r["module"], r["stage"]): r for r in fresh}
    require(len(fresh) == len(fresh_rows) == 15
            and set(fresh_rows) == {(m, s) for m in MODULES
                                    for s in ("compile", "replay", "audit")},
            "Fresh reproduction stage scope differs")
    require(value["fresh_reproduction"]["receipt"] == "evidence/fresh-reproduction/verification.json"
            and value["fresh_reproduction"]["status"] == "PASSED"
            and value["fresh_reproduction"]["stage_count"] == 15,
            "Fresh reproduction receipt declaration differs")
    for module, item in modules.items():
        source = payloads[module + ".lean.in"]
        audit = payloads[module + "Audit.lean.in"]
        require(sha(source) == item["source_sha256"] and sha(audit) == item["audit_sha256"],
                "Source/audit identity differs: " + module)
        checked_object(payloads["objects/" + module + ".olean.gz.b64"], item["object_sha256"])
        endpoints = item["axioms"]
        require(len(endpoints) == MODULES[module] and not all_endpoints.intersection(endpoints)
                and all(set(a) <= AXIOMS and len(set(a)) == len(a) for a in endpoints.values()),
                "Endpoint/axiom scope differs: " + module)
        all_endpoints.update(endpoints)
        for directive in ("#check", "#print axioms"):
            names = re.findall("^" + re.escape(directive) + r" (\S+)$", audit.decode(), re.M)
            require(len(names) == len(endpoints) and set(names) == set(endpoints),
                    "Audit source endpoint scope differs: " + module)
        prefix = "evidence/" + module + "/"
        compile_receipt = json.loads(payloads[prefix + "compile.json"])
        receipt = json.loads(payloads[prefix + "receipt.json"])
        for r in (compile_receipt, receipt):
            require(r["source_sha256"] == item["source_sha256"]
                    and r["object_sha256"] == item["object_sha256"],
                    "Original receipt source/object mismatch: " + module)
        require(compile_receipt["exit_code"] == 0
                and compile_receipt["raw_log"] == "compile.log"
                and prefix + "compile.log" in payloads,
                "Original compile receipt missing/failed: " + module)
        stage_command(module, "compile", compile_receipt["command"])
        require(len(receipt["stages"]) == 2
                and {r["name"] for r in receipt["stages"]} == {"replay", "audit"},
                "Original replay/audit receipt scope differs")
        for stage in receipt["stages"]:
            kind = stage["name"]
            log = payloads[prefix + kind + ".log"]
            require(stage["exit"] == 0 and sha(log) == stage["log_sha256"],
                    "Original replay/audit receipt log mismatch: " + module)
            stage_command(module, kind, stage["command"])
            stage_log(log, stage["command"])
            if kind == "audit":
                audit_log(log, endpoints)
        for kind in ("compile", "replay", "audit"):
            r = fresh_rows[module, kind]
            filename = module + "." + kind + ".log"
            log = payloads["evidence/fresh-reproduction/logs/" + filename]
            require(r["exit"] == 0 and Path(r["log"]).name == filename,
                    "Fresh reproduction stage missing/failed")
            stage_command(module, kind, r["command"])
            stage_log(log, r["command"])
            if kind == "audit":
                audit_log(log, endpoints)
    require(len(all_endpoints) == 26, "Public endpoint count differs")
    for module, item in deps.items():
        rel = module.replace(".", "/")
        prior = old["dependencies"].get(rel + ".olean", old["modules"].get(module))
        require(prior is not None and prior["source"] == item["source_sha256"]
                and prior["object"] == item["object_sha256"]
                and item["source_path"] == "imports/" + rel + ".lean.in"
                and sha(payloads[item["source_path"]]) == item["source_sha256"],
                "Prior dependency/source identity differs: " + module)
    cache = json.loads(payloads["local-import-reuse.json"])
    cached = set()
    for r in cache:
        module = r["module"].removesuffix(".olean").replace("/", ".")
        require(module not in cached and r["sha256"] == deps[module]["object_sha256"],
                "Prior cache receipt identity differs")
        cached.add(module)
    require(len(cached) == 7, "Prior cache receipt scope differs")
    rebuilt = set()
    for path, data in payloads.items():
        if not path.startswith("evidence/import-restoration/") or not path.endswith(".json"):
            continue
        r = json.loads(data)
        module = r["module"]
        item = deps[module]
        require(module not in rebuilt and path.endswith("/" + module + ".json")
                and r["exit"] == 0 and r["source_sha256"] == item["source_sha256"]
                and r["expected_object_sha256"] == r["object_sha256"] == item["object_sha256"],
                "Rebuilt dependency receipt identity differs")
        stage_command(module, "compile", r["command"])
        stage_log(payloads[path.removesuffix(".json") + ".log"], r["command"])
        rebuilt.add(module)
    require(len(rebuilt) == 11 and not rebuilt.intersection(cached),
            "Rebuilt dependency receipt scope differs")
    recovered = set(deps) - cached - rebuilt
    require(recovered == {"Alternating121", "AdaptiveWidth", "CarryMemory", "EvenHit"},
            "Recovered dependency scope differs")
    recovered_sizes = {}
    for module in sorted(recovered):
        target = module + ".olean.gz.b64"
        item = old["files"][target]
        data = read(root, name, BASE + "/evidence/" + target, rows,
                    digest=item["sha256"], size=item["bytes"],
                    historical=target, role="historical-r627-dependency-object")
        recovered_sizes[module] = len(checked_object(data, deps[module]["object_sha256"]))
    restored = json.loads(payloads["restored-import-objects.json"])
    restored_names = set()
    for r in restored:
        module = r["module"].removesuffix(".olean")
        require(module not in restored_names and module in recovered
                and r["bytes"] == recovered_sizes[module]
                and r["sha256"] == deps[module]["object_sha256"],
                "Recovered dependency receipt identity differs")
        restored_names.add(module)
    require(restored_names == recovered - {"Alternating121"}, "Restored object receipt scope differs")


def inspect(name, value, rows, *, root, validator_role=None):
    """Handle the two PR527 manifests, including exact PR531 custody views."""
    reported_name = name
    name = original_path(validator_role or name)
    if name not in {NEW, PREVIOUS}:
        return None
    schema = ("frozen PR527 continuation source/object/endpoint/dependency receipts"
              if name == NEW else "exact copied PR527 manifest at original relative base")
    try:
        if name == NEW:
            continuation(root, name, value, rows)
        else:
            previous(root, name, value, rows)
    except (OSError, ValueError, KeyError, TypeError, AttributeError, EOFError) as error:
        return {"path": reported_name, "schema": schema, "status": "needs-schema-review",
                "note": str(error)}
    return {"path": reported_name, "schema": schema, "status": "inspected",
            "note": "Historical custody and recorded receipts only; no new Lean execution or proof promotion."}
