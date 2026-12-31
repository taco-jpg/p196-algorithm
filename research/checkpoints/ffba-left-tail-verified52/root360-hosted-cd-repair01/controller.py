#!/usr/bin/env python3
"""One original changed-source C/D repair check; copied providers only."""
import base64
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import signal
import subprocess
import sys
import time
import urllib.error
import urllib.request
import zipfile

REPO = "taco-jpg/p196-algorithm"
PREFIX = "research/checkpoints/ffba-left-tail-verified52/root360-hosted-cd-repair01"
BRANCH = "ci/ffba-root360-cd-repair01"
API = "https://api.github.com/repos/" + REPO
MANIFEST_PATH = Path(__file__).with_name("MANIFEST.json")
M = json.loads(MANIFEST_PATH.read_text())
RUN = os.environ["GITHUB_RUN_ID"]
HEAD = os.environ["GITHUB_SHA"]
TOKEN = os.environ["GITHUB_TOKEN"]
ROOT = Path(os.environ["RUNNER_TEMP"]) / ("ffba-root360-cd-repair01-" + RUN)
EVIDENCE = ROOT / "evidence"
CONTEXT = ROOT / "context"
EVIDENCE.mkdir(parents=True, exist_ok=False)
CONTEXT.mkdir()
SUMMARY = {
    "schema": "FFBA_ROOT360_HOSTED_ORIGINAL_RESULT_V1",
    "run_id": RUN, "head": HEAD, "branch": BRANCH,
    "status": "PREPARING", "targets": [],
    "accepted_provider_compiles": 0, "accepted_provider_replays": 0,
    "original_layer15": "SESSION61097_UNCOLLECTED_UNTOUCHED",
    "original_native61": "NOT_REENTERED",
    "preserved_original_run": "52877249917",
}
PROVIDER_PINS = {}
PUBLICATION_DONE = False

def ident(data):
    return {
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
    }

def checked(data, expected, label):
    actual = ident(data)
    for k in ("bytes", "sha256", "git_blob"):
        if k in expected and actual[k] != expected[k]:
            raise RuntimeError(label + ": identity mismatch " + k)
    return actual

def write_json(name, value):
    path = EVIDENCE / name
    path.parent.mkdir(parents=True, exist_ok=True)
    data = (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()
    path.write_bytes(data)
    return ident(data)

def api(path, method="GET", payload=None):
    body = None if payload is None else json.dumps(payload).encode()
    headers = {
        "Authorization": "Bearer " + TOKEN,
        "Accept": "application/vnd.github+json",
        "User-Agent": "FFBA-Root360-original-check",
        "X-GitHub-Api-Version": "2022-11-28",
    }
    if body is not None:
        headers["Content-Type"] = "application/json"
    req = urllib.request.Request(API + path, data=body, headers=headers, method=method)
    with urllib.request.urlopen(req, timeout=120) as response:
        raw = response.read()
    return json.loads(raw) if raw else None

def blob(sha):
    result = api("/git/blobs/" + sha)
    data = base64.b64decode(result["content"], validate=False)
    checked(data, {"git_blob": sha}, "Git blob")
    return data

def put_blob(data):
    result = api("/git/blobs", "POST", {
        "content": base64.b64encode(data).decode(), "encoding": "base64"
    })
    if result["sha"] != ident(data)["git_blob"]:
        raise RuntimeError("Published Git blob identity mismatch")
    return result["sha"]

def download_public(url, destination, expected=None):
    with urllib.request.urlopen(urllib.request.Request(url, headers={
        "User-Agent": "FFBA-Root360-original-check"
    }), timeout=300) as response, destination.open("xb") as output:
        while True:
            chunk = response.read(1024 * 1024)
            if not chunk:
                break
            output.write(chunk)
    if expected:
        actual_bytes = destination.stat().st_size
        h = hashlib.sha256()
        with destination.open("rb") as inp:
            for chunk in iter(lambda: inp.read(1024 * 1024), b""):
                h.update(chunk)
        if actual_bytes != expected["bytes"] or h.hexdigest() != expected["sha256"]:
            raise RuntimeError("Downloaded immutable artifact identity mismatch")

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def download_donor():
    donor = M["donor"]
    metadata = api("/actions/artifacts/" + str(donor["artifact_id"]))
    if metadata["expired"] or metadata["size_in_bytes"] != donor["bytes"]:
        raise RuntimeError("Original donor unavailable or changed")
    if metadata.get("digest") != "sha256:" + donor["sha256"]:
        raise RuntimeError("Original donor digest mismatch")
    run = metadata["workflow_run"]
    if run["id"] != donor["run"] or run["head_sha"] != donor["head"]:
        raise RuntimeError("Original donor run/head mismatch")
    write_json("donor_metadata.json", metadata)
    req = urllib.request.Request(API + "/actions/artifacts/" + str(donor["artifact_id"]) + "/zip",
        headers={"Authorization": "Bearer " + TOKEN, "User-Agent": "FFBA-Root360-original-check"})
    location = None
    try:
        urllib.request.build_opener(NoRedirect).open(req, timeout=120)
    except urllib.error.HTTPError as e:
        if e.code in (301, 302, 303, 307, 308):
            location = e.headers.get("Location")
        else:
            raise RuntimeError("Donor redirect HTTP " + str(e.code))
    if not location or not location.startswith("https://"):
        raise RuntimeError("Missing secure donor redirect")
    # The signed redirect is used without Authorization and is never logged or persisted.
    destination = ROOT / "original736.zip"
    download_public(location, destination, donor)
    return destination

def module_path(module, suffix):
    if not re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", module):
        raise RuntimeError("Invalid project module path")
    return CONTEXT.joinpath(*module.split(".")).with_suffix(suffix)

def install_provider(module, source, obj, source_expected, object_expected):
    si = checked(source, source_expected, module + " source")
    oi = checked(obj, object_expected, module + " object")
    sp, op = module_path(module, ".lean"), module_path(module, ".olean")
    if sp.exists() or op.exists():
        raise RuntimeError("Duplicate provider destination")
    sp.parent.mkdir(parents=True, exist_ok=True)
    sp.write_bytes(source)
    op.write_bytes(obj)
    PROVIDER_PINS[module] = {"source": si, "object": oi}
    return {"module": module, "source": si, "object": oi}

def hydrate():
    archive = download_donor()
    rows = []
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        if len(names) != len(set(names)):
            raise RuntimeError("Duplicate archive member names")
        for p in M["accepted_pairs"]:
            def unique_member(suffix):
                matches = [n for n in names if n == suffix or n.endswith("/" + suffix)]
                if len(matches) != 1:
                    raise RuntimeError("Expected one immutable donor member")
                return matches[0]
            source_name = unique_member(p["source_member_suffix"])
            object_name = unique_member(p["object_member_suffix"])
            for member, size in ((source_name, p["source_bytes"]), (object_name, p["object_bytes"])):
                info = z.getinfo(member)
                if info.is_dir() or info.file_size != size or (info.external_attr >> 16) & 0o170000 == 0o120000:
                    raise RuntimeError("Donor member metadata mismatch")
            rows.append(install_provider(p["module"], z.read(source_name), z.read(object_name),
                {"bytes": p["source_bytes"], "sha256": p["source_sha256"]},
                {"bytes": p["object_bytes"], "sha256": p["object_sha256"]}))
    for p in M["compiled_proof_providers"]:
        raw = blob(p["receipt_git_blob"])
        receipt = json.loads(raw)
        r = receipt["result"]
        if r["status"] != "PASS_COMPILE_AND_NAMED_AXIOM_AUDIT" or r["exit_code"] != 0:
            raise RuntimeError("Compiled proof provider lacks original successful receipt")
        source = receipt["exact_source_utf8"].encode()
        obj = gzip.decompress(base64.b64decode(receipt["object_gzip_base64"]))
        rows.append(install_provider(p["module"], source, obj, p["source"], p["object"]))
    if len(rows) != 212:
        raise RuntimeError("Wrong exact provider count")
    write_json("provider_hydration.json", {
        "status": "COPIED_HASH_MATCHED_NO_REPLAY", "rows": rows,
        "accepted_basis": M["accepted_basis"],
        "compiled_provider_qualifications": M["compiled_proof_providers"],
    })

def assert_provider_integrity():
    for module, p in PROVIDER_PINS.items():
        checked(module_path(module, ".lean").read_bytes(), p["source"], module)
        checked(module_path(module, ".olean").read_bytes(), p["object"], module)

def limit_child():
    resource.setrlimit(resource.RLIMIT_AS, (M["limits"]["address_space_bytes"],) * 2)
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))

def run_process(label, argv, cwd, env, bounded=True):
    start = time.monotonic()
    intent = {
        "label": label, "argv": [str(x) for x in argv], "cwd": str(cwd),
        "status": "ABOUT_TO_CREATE_PROCESS", "wall_time": time.time(),
        "limits": M["limits"] if bounded else {"seconds": 1200},
    }
    write_json("intents/" + label + ".json", intent)
    outpath, errpath = EVIDENCE / (label + ".stdout.txt"), EVIDENCE / (label + ".stderr.txt")
    timeout = False
    with outpath.open("xb") as out, errpath.open("xb") as err:
        p = subprocess.Popen([str(x) for x in argv], cwd=cwd, env=env, stdout=out, stderr=err,
            start_new_session=True, preexec_fn=limit_child if bounded else None)
        intent.update({"status": "PROCESS_CREATED_RESULT_UNCOLLECTED", "pid": p.pid})
        write_json("intents/" + label + ".json", intent)
        try:
            code = p.wait(timeout=1200)
        except subprocess.TimeoutExpired:
            timeout = True
            os.killpg(p.pid, signal.SIGKILL)
            code = p.wait(timeout=30)
    result = {
        "label": label, "argv": [str(x) for x in argv], "cwd": str(cwd), "pid": p.pid,
        "exit_code": code, "wall_timeout": timeout, "elapsed_seconds": time.monotonic() - start,
        "stdout": outpath.read_text(errors="replace"), "stderr": errpath.read_text(errors="replace"),
        "stdout_identity": ident(outpath.read_bytes()), "stderr_identity": ident(errpath.read_bytes()),
        "status": "COLLECTED", "process_created": True,
    }
    write_json("processes/" + label + ".json", result)
    return result

def required_run(label, argv, cwd, env, bounded=False):
    r = run_process(label, argv, cwd, env, bounded)
    if r["exit_code"] != 0:
        raise RuntimeError(label + " failed; see exact process receipt")
    return r

def setup_runtime():
    archive = ROOT / "lean.tar.zst"
    download_public(M["runtime"]["asset_url"], archive)
    env = dict(os.environ)
    env.pop("GITHUB_TOKEN", None)
    required_run("runtime-extract", ["tar", "--zstd", "-xf", archive, "-C", ROOT], ROOT, env)
    runtime = ROOT / "lean-4.19.0-linux"
    lean = runtime / "bin" / "lean"
    checked(lean.read_bytes(), {"sha256": M["runtime"]["lean_binary_sha256"]}, "Pinned Lean binary")
    env["PATH"] = str(runtime / "bin") + os.pathsep + env.get("PATH", "")
    env["LEAN_PATH"] = str(CONTEXT) + os.pathsep + str(runtime / "lib" / "lean")
    version = required_run("runtime-version", [lean, "--version"], CONTEXT, env)
    if "version 4.19.0" not in version["stdout"]:
        raise RuntimeError("Wrong Lean version")
    checker_dir = ROOT / "lean4checker"
    required_run("checker-clone", ["git", "clone", "--quiet", "--depth", "1", "--branch",
        M["checker"]["tag"], M["checker"]["repository"], checker_dir], ROOT, env)
    pin = required_run("checker-pin", ["git", "rev-parse", "HEAD"], checker_dir, env)
    if pin["stdout"].strip() != M["checker"]["commit"]:
        raise RuntimeError("Wrong official checker commit")
    build_env = dict(env)
    build_env.pop("LEAN_PATH", None)
    required_run("checker-build", ["lake", "build", "lean4checker"], checker_dir, build_env)
    checker = checker_dir / ".lake" / "build" / "bin" / "lean4checker"
    if not checker.is_file():
        raise RuntimeError("Official checker binary absent")
    write_json("runtime_identity.json", {
        "lean": ident(lean.read_bytes()), "version": version["stdout"],
        "checker": ident(checker.read_bytes()), "checker_commit": M["checker"]["commit"],
        "runtime_archive": {"bytes": archive.stat().st_size},
    })
    return lean, checker, env

def literal_strings(value):
    if isinstance(value, str):
        yield value
    elif isinstance(value, dict):
        for v in value.values():
            yield from literal_strings(v)
    elif isinstance(value, list):
        for v in value:
            yield from literal_strings(v)

def preflight():
    if os.environ.get("GITHUB_RUN_ATTEMPT") != "1":
        raise RuntimeError("Only original attempt1 is permitted")
    if os.environ.get("GITHUB_REPOSITORY") != REPO or os.environ.get("GITHUB_REF_NAME") != BRANCH:
        raise RuntimeError("Wrong repository or temporary branch")
    if M["repository"] != REPO or M["temporary_branch"] != BRANCH or M["prefix"] != PREFIX:
        raise RuntimeError("Manifest control mismatch")
    anchor = api("/issues/comments/" + str(M["owner_anchor"]))
    if M["claim_marker"] not in anchor["body"]:
        raise RuntimeError("Live single-owner reservation absent")
    for t in M["targets"]:
        if t["source"]["git_blob"] not in anchor["body"]:
            raise RuntimeError("Reserved source absent from live owner claim")
    write_json("live_reservation.json", anchor)
    snapshots = {}
    for name, sha in M["current_snapshot"].items():
        data = blob(sha)
        values = set(literal_strings(json.loads(data)))
        for t in M["targets"]:
            if t["source"]["git_blob"] in values:
                raise RuntimeError("Selected new source already appears in " + name)
        snapshots[name] = {"identity": ident(data), "new_source_matches": 0}
    write_json("source_admission.json", snapshots)
    available = {p["module"] for p in M["accepted_pairs"] + M["compiled_proof_providers"]}
    if len(available) != 212 or len(M["targets"]) != 2:
        raise RuntimeError("Context cardinality mismatch")
    expected_modules = [
        "P196.UniformCapLeftTailDynamics.RootEightB581U9SevenC15PhaseFortyTwoSourceSeven",
        "P196.UniformCapLeftTailDynamics.RootEightB581DElevenSourceTenNextHeads",
    ]
    if [t["module"] for t in M["targets"]] != expected_modules:
        raise RuntimeError("Only the ordered C/D repair targets are permitted")
    prior = M["preserved_original_run"]
    protected = {
        "203753c6204010da32f3bbbabebee3bb1331d48a",
        "b367dc7abb497885e4d2a93b7d4436ac58d6497b",
        "6357e5230240a134fe38e3ace0f8a4e9e92ada37",
    }
    if prior["run_id"] != "52877249917" or {
        p["source"]["git_blob"] for p in prior["targets"]
    } != protected:
        raise RuntimeError("Original run preservation binding mismatch")
    for p in prior["targets"]:
        ref = api("/git/ref/tags/" + p["claim_tag"])
        if ref["object"]["sha"] != p["claim_commit"]:
            raise RuntimeError("Original source claim changed")
    new_ids = [t["source"]["git_blob"] for t in M["targets"]]
    if len(set(new_ids)) != 2 or any(x in protected for x in new_ids):
        raise RuntimeError("Original source reentry or duplicate repair target")
    for t in M["targets"]:
        try:
            api("/git/ref/tags/evidence/ffba-original-entry-" + t["source"]["git_blob"])
        except urllib.error.HTTPError as e:
            if e.code != 404:
                raise
        else:
            raise RuntimeError("Original source already reserved before this run")
        data = t["source_utf8"].encode()
        checked(data, t["source"], "Selected source")
        imports = re.findall(r"^import\s+(\S+)\s*$", t["source_utf8"], re.M)
        if imports != t["imports"]:
            raise RuntimeError("Target import mismatch")
        if any(x.startswith("P196.") and x not in available for x in imports):
            raise RuntimeError("Unprovided project import")
        # The named private-constant macros only construct syntax; official replay checks every declaration.
        if re.search(r"\b(sorry|admit|native_decide|unsafe|run_cmd|run_elab|implemented_by)\b", t["source_utf8"]):
            raise RuntimeError("Forbidden source construct")
    write_json("input_identity.json", {
        "manifest": ident(MANIFEST_PATH.read_bytes()),
        "controller": ident(Path(__file__).read_bytes()),
        "source_commit": HEAD,
    })

def audit_output(result, expected):
    reports = []
    text = result["stdout"] + "\n" + result["stderr"]
    pattern = r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    for match in re.finditer(pattern, text, re.S):
        axioms = [] if match.group(2) is None else [x.strip() for x in match.group(2).split(",") if x.strip()]
        reports.append({"name": match.group(1), "axioms": axioms})
    passed = (
        result["exit_code"] == 0 and not result["wall_timeout"]
        and [r["name"] for r in reports] == expected
        and all(set(r["axioms"]) <= set(M["allowed_axioms"]) for r in reports)
    )
    return {"passed": passed, "reports": reports, "expected": expected}

def reserve_original(target):
    """Atomic, durable source-specific claim; a later run cannot reenter it."""
    source_id = target["source"]["git_blob"]
    if target["max_original_compiler_entries"] != 1:
        raise RuntimeError("Invalid original-entry limit")
    entry = {
        "schema": "FFBA_ROOT360_ORIGINAL_ENTRY_V1", "module": target["module"],
        "source": target["source"], "run_id": RUN, "attempt": 1, "head": HEAD,
        "manifest": ident(MANIFEST_PATH.read_bytes()),
        "status": "RESERVED_RESULT_UNCOLLECTED",
        "command_kind": "ONE_ORIGINAL_SOURCE_COMPILE_THEN_SAME_OBJECT_CHECK_AND_IMPORTED_AUDIT",
    }
    data = (json.dumps(entry, sort_keys=True, indent=2) + "\n").encode()
    source = api("/git/commits/" + HEAD)
    tree = api("/git/trees", "POST", {
        "base_tree": source["tree"]["sha"],
        "tree": [{"path": PREFIX + "/original_entries/" + source_id + ".json",
                  "mode": "100644", "type": "blob", "sha": put_blob(data)}],
    })
    commit = api("/git/commits", "POST", {
        "message": "Reserve one original FFBA source entry " + source_id,
        "tree": tree["sha"], "parents": [HEAD],
    })
    tag = "evidence/ffba-original-entry-" + source_id
    try:
        created = api("/git/refs", "POST", {"ref": "refs/tags/" + tag, "sha": commit["sha"]})
    except urllib.error.HTTPError as e:
        if e.code in (409, 422):
            raise RuntimeError("Original source entry already reserved; no compiler reentry")
        raise
    if created["object"]["sha"] != commit["sha"]:
        raise RuntimeError("Original source reservation mismatch")
    entry["claim_commit"] = commit["sha"]
    entry["claim_tag"] = tag
    write_json("source_entries/" + source_id + ".json", entry)
    return entry

def check_target(index, target, lean, checker, env):
    name = "target" + str(index)
    sp, op = module_path(target["module"], ".lean"), module_path(target["module"], ".olean")
    if sp.exists() or op.exists():
        raise RuntimeError("Target destination already exists")
    sp.parent.mkdir(parents=True, exist_ok=True)
    sp.write_bytes(target["source_utf8"].encode())
    assert_provider_integrity()
    record = {
        "schema": "FFBA_ROOT360_HOSTED_TARGET_ORIGINAL_V1", "module": target["module"],
        "source": target["source"], "exact_source_utf8": target["source_utf8"],
        "input_manifest": ident(MANIFEST_PATH.read_bytes()), "source_commit": HEAD,
        "status": "UNENTERED", "stages": {}, "invocations": 0,
    }
    SUMMARY["targets"].append({"module": target["module"], "source": target["source"], "status": "ENTERING"})
    write_json("summary.json", SUMMARY)
    write_json(name + ".json", record)
    record["original_entry"] = reserve_original(target)
    write_json(name + ".json", record)
    result = run_process(name + "-compile", [lean, "-j1", "-o", op, sp.relative_to(CONTEXT)], CONTEXT, env)
    record["invocations"] = 1
    record["stages"]["compile"] = result
    record["inline_axiom_audit"] = audit_output(result, target["audits"])
    record["source_after"] = checked(sp.read_bytes(), target["source"], "Source after compiler")
    record["status"] = "COMPILE_REJECTED" if result["exit_code"] != 0 else "INLINE_AXIOM_AUDIT_REJECTED"
    if op.is_file():
        emitted = op.read_bytes()
        record["object"] = ident(emitted)
        record["object_gzip_base64"] = base64.b64encode(gzip.compress(emitted, mtime=0)).decode()
    write_json(name + ".json", record)
    if result["exit_code"] == 0 and op.is_file() and record["inline_axiom_audit"]["passed"]:
        kr = run_process(name + "-official-checker", [checker, "-v", target["module"]], CONTEXT, env)
        record["stages"]["official_checker"] = kr
        checked(op.read_bytes(), record["object"], "SAME object after official checker")
        record["status"] = "OFFICIAL_CHECKER_REJECTED"
        if kr["exit_code"] == 0 and not kr["wall_timeout"] and ("replaying " + target["module"]) in kr["stdout"]:
            audit_text = "import " + target["module"] + "\n\n" + "".join(
                "#print axioms " + n + "\n" for n in target["audits"])
            audit_path = ROOT / ("Audit" + str(index) + ".lean")
            audit_path.write_text(audit_text)
            ar = run_process(name + "-imported-audit", [lean, "-j1", audit_path], CONTEXT, env)
            record["stages"]["imported_axiom_audit"] = ar
            record["imported_audit_source_utf8"] = audit_text
            record["imported_axiom_audit"] = audit_output(ar, target["audits"])
            checked(op.read_bytes(), record["object"], "SAME object after imported audit")
            record["status"] = "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS" if record["imported_axiom_audit"]["passed"] else "IMPORTED_AXIOM_AUDIT_REJECTED"
    assert_provider_integrity()
    record["provider_source_objects_unchanged"] = True
    record["accepted_provider_compiles"] = 0
    record["accepted_provider_replays"] = 0
    identity = write_json(name + ".json", record)
    SUMMARY["targets"][-1] = {"module": target["module"], "source": target["source"],
        "status": record["status"], "receipt": identity, "invocations": record["invocations"]}
    write_json("summary.json", SUMMARY)


def file_identity(path):
    size = path.stat().st_size
    sha256 = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(size).encode() + b"\0")
    with path.open("rb") as inp:
        for chunk in iter(lambda: inp.read(1024 * 1024), b""):
            sha256.update(chunk)
            git.update(chunk)
    return {"bytes": size, "sha256": sha256.hexdigest(), "git_blob": git.hexdigest()}

def preserve_provider_cache():
    """Copy-only optional artifact; original target evidence is already tagged."""
    rows = [{"module": module, **pins} for module, pins in sorted(PROVIDER_PINS.items())]
    extras = M["cache_only_accepted_pairs"]
    modules = [p["module"] for p in rows + extras]
    if len(rows) != 212 or len(extras) != 259 or len(set(modules)) != 471:
        raise RuntimeError("Optional cache scope mismatch")
    directory = ROOT / "provider-cache-artifact"
    directory.mkdir()
    archive = directory / "providers471.zip"
    pairs = []
    candidates = [(p, True) for p in rows] + [(p, False) for p in extras]
    with zipfile.ZipFile(ROOT / "original736.zip") as donor, zipfile.ZipFile(
            archive, "x", compression=zipfile.ZIP_DEFLATED, compresslevel=6) as z:
        names = donor.namelist()
        if len(names) != len(set(names)):
            raise RuntimeError("Duplicate donor member names during cache copy")
        for p, in_context in sorted(candidates, key=lambda item: item[0]["module"]):
            module = p["module"]
            pair = {"module": module,
                    "role": "UNCHANGED_212_COMPILE_CONTEXT" if in_context else "WHOLE_C_CACHE_ONLY_NOT_INSTALLED"}
            for suffix, kind in ((".lean", "source"), (".olean", "object")):
                module_path(module, suffix)
                if in_context:
                    data = module_path(module, suffix).read_bytes()
                    expected = p[kind]
                else:
                    suffix_name = p[kind + "_member_suffix"]
                    matches = [n for n in names if n == suffix_name or n.endswith("/" + suffix_name)]
                    if len(matches) != 1:
                        raise RuntimeError("Expected one optional cache donor member")
                    info = donor.getinfo(matches[0])
                    if info.is_dir() or info.file_size != p[kind + "_bytes"] or (
                            info.external_attr >> 16) & 0o170000 == 0o120000:
                        raise RuntimeError("Optional cache donor member metadata mismatch")
                    data = donor.read(matches[0])
                    expected = {"bytes": p[kind + "_bytes"], "sha256": p[kind + "_sha256"]}
                actual = checked(data, expected, "Optional provider cache " + kind)
                member = module.replace(".", "/") + suffix
                info = zipfile.ZipInfo(member, date_time=(1980, 1, 1, 0, 0, 0))
                info.create_system = 3
                info.external_attr = 0o100644 << 16
                info.compress_type = zipfile.ZIP_DEFLATED
                z.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=6)
                pair[kind] = {"member": member, **actual}
            pairs.append(pair)
    raw_bytes = sum(p[k]["bytes"] for p in pairs for k in ("source", "object"))
    if len(pairs) != 471 or raw_bytes != M["provider_cache_scope"]["uncompressed_bytes"]:
        raise RuntimeError("Optional cache completeness mismatch")
    archive_identity = file_identity(archive)
    cache_index = {
        "schema": "FFBA_COPIED_PROVIDER_ARTIFACT_INDEX_V1",
        "status": "COPY_ONLY_HASH_MATCHED_NO_NEW_ACCEPTANCE",
        "run_id": RUN, "source_commit": HEAD,
        "input_manifest": ident(MANIFEST_PATH.read_bytes()),
        "expected_artifact_name": "ffba-root360-cd-repair01-providers-" + RUN + "-1",
        "artifact_upload_identity": "RECORDED_BY_ACTIONS_AFTER_CONTROLLER_COMPLETES",
        "inner_archive_name": archive.name, "inner_archive_format": "zip-deflate",
        "inner_archive": archive_identity,
        "provider_count": 471, "compile_context_providers": 212,
        "cache_only_accepted_providers": 259, "member_count": 942,
        "uncompressed_bytes": raw_bytes, "pairs": pairs,
        "cache_scope": M["provider_cache_scope"],
        "donor": M["donor"], "accepted_basis": M["accepted_basis"],
        "compiled_provider_qualifications": M["compiled_proof_providers"],
        "accepted_provider_compiles": 0, "accepted_provider_replays": 0,
        "restore": "Verify outer Actions artifact identity, then inner ZIP identity and every exact member before copy-only restoration.",
    }
    index_identity = write_json("provider_cache_index.json", cache_index)
    (directory / "INDEX.json").write_bytes((EVIDENCE / "provider_cache_index.json").read_bytes())
    return index_identity

def publish_provider_cache_index(core_commit, core_tree):
    """Git receives only the compact index; provider payload stays in the artifact."""
    path = EVIDENCE / "provider_cache_index.json"
    data = path.read_bytes()
    tree = api("/git/trees", "POST", {
        "base_tree": core_tree,
        "tree": [{"path": PREFIX + "/results/provider_cache_index.json",
                  "mode": "100644", "type": "blob", "sha": put_blob(data)}],
    })
    commit = api("/git/commits", "POST", {
        "message": "Index copied FFBA471 provider artifact without storing its payload",
        "tree": tree["sha"], "parents": [core_commit],
    })
    tag_name = M["preservation"]["provider_cache_index_tag_prefix"] + RUN
    created = api("/git/refs", "POST", {"ref": "refs/tags/" + tag_name, "sha": commit["sha"]})
    readback = api("/git/ref/tags/" + tag_name)
    if created["object"]["sha"] != commit["sha"] or readback["object"]["sha"] != commit["sha"]:
        raise RuntimeError("Provider cache index tag readback mismatch")
    return {
        "status": "CACHE_INDEX_PUBLISHED_ARTIFACT_UPLOAD_PENDING",
        "core_evidence_commit": core_commit,
        "index_commit": commit["sha"], "index_tree": tree["sha"], "index_tag": tag_name,
        "index": ident(data), "provider_count": 471,
        "payload_git_blobs": 0, "target_results_affected": False,
    }

def preserve_and_retire():
    global PUBLICATION_DONE
    entries = []
    for p in sorted(EVIDENCE.rglob("*")):
        if p.is_file():
            entries.append({"path": PREFIX + "/results/" + p.relative_to(EVIDENCE).as_posix(),
                "mode": "100644", "type": "blob", "sha": put_blob(p.read_bytes())})
    base = api("/git/commits/" + HEAD)
    tree = api("/git/trees", "POST", {"base_tree": base["tree"]["sha"], "tree": entries})
    commit = api("/git/commits", "POST", {
        "message": "Preserve FFBA Root360 changed-source C/D repair01 evidence",
        "tree": tree["sha"], "parents": [HEAD],
    })
    tag_name = M["preservation"]["evidence_tag_prefix"] + RUN
    ref = api("/git/refs", "POST", {"ref": "refs/tags/" + tag_name, "sha": commit["sha"]})
    readback = api("/git/ref/tags/" + tag_name)
    if ref["object"]["sha"] != commit["sha"] or readback["object"]["sha"] != commit["sha"]:
        raise RuntimeError("Evidence retention ref mismatch")
    PUBLICATION_DONE = True
    cache_phase = "GENERATION"
    try:
        if len(PROVIDER_PINS) != 212:
            cache_publication = {
                "status": "CACHE_NOT_ATTEMPTED_INCOMPLETE_PROVIDER_CONTEXT",
                "core_evidence_commit": commit["sha"], "target_results_affected": False,
            }
        else:
            preserve_provider_cache()
            cache_phase = "INDEX_PUBLICATION"
            cache_publication = publish_provider_cache_index(commit["sha"], tree["sha"])
    except Exception as e:
        cache_publication = {
            "status": "CACHE_" + cache_phase + "_INCOMPLETE",
            "exception_type": type(e).__name__,
            "core_evidence_commit": commit["sha"], "target_results_affected": False,
        }
        if isinstance(e, urllib.error.HTTPError):
            cache_publication["http_status"] = e.code
    write_json("provider_cache_publication.json", cache_publication)
    print(json.dumps({"provider_cache_publication": cache_publication}), flush=True)
    retirement = {"evidence_commit": commit["sha"], "evidence_tree": tree["sha"],
        "evidence_tag": tag_name, "files": len(entries), "temporary_branch_retired": False}
    # Git's exact old-SHA lease makes retirement atomic; no history is force-updated.
    askpass = ROOT / "github_askpass.py"
    askpass.write_text(
        "#!/usr/bin/env python3\nimport os,sys\n"
        "prompt = sys.argv[1].lower()\n"
        "if 'github.com' not in prompt: sys.exit(1)\n"
        "print('x-access-token' if 'username' in prompt else os.environ['GITHUB_TOKEN'])\n")
    askpass.chmod(0o700)
    retire_env = dict(os.environ)
    for k in list(retire_env):
        if k.startswith("GIT_TRACE") or k == "GIT_CURL_VERBOSE":
            retire_env.pop(k, None)
    retire_env.update({"GIT_ASKPASS": str(askpass), "GIT_TERMINAL_PROMPT": "0"})
    try:
        rr = run_process("retire-exact-temporary-ref",
            ["git", "-c", "credential.helper=", "push",
             "--force-with-lease=refs/heads/" + BRANCH + ":" + HEAD,
             "https://github.com/" + REPO + ".git", ":refs/heads/" + BRANCH],
            Path(os.environ["GITHUB_WORKSPACE"]), retire_env, bounded=False)
        retirement["temporary_branch_retired"] = rr["exit_code"] == 0
        retirement["retirement_exit_code"] = rr["exit_code"]
    finally:
        askpass.unlink(missing_ok=True)
    write_json("publication.json", retirement)
    print(json.dumps(retirement), flush=True)

def main():
    try:
        preflight()
        hydrate()
        lean, checker, env = setup_runtime()
        SUMMARY["status"] = "RUNNING_NEW_SOURCES"
        for index, target in enumerate(M["targets"], 1):
            check_target(index, target, lean, checker, env)
        SUMMARY["status"] = "PASS" if all(
            t["status"] == "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS" for t in SUMMARY["targets"]
        ) else "MEASURED_FAILURE"
    except Exception as e:
        # Avoid disclosing signed transfer URLs or authentication details.
        SUMMARY["status"] = "INCOMPLETE"
        SUMMARY["exception_type"] = type(e).__name__
        if isinstance(e, RuntimeError):
            SUMMARY["failure"] = str(e)
        elif isinstance(e, urllib.error.HTTPError):
            SUMMARY["http_status"] = e.code
    finally:
        write_json("summary.json", SUMMARY)
        try:
            preserve_and_retire()
        except Exception as e:
            write_json("publication_failure.json", {
                "type": type(e).__name__, "evidence_retained": PUBLICATION_DONE,
                "http_status": e.code if isinstance(e, urllib.error.HTTPError) else None,
            })
            print("Evidence publication incomplete; original artifact preservation remains required.", flush=True)
    print(json.dumps({"status": SUMMARY["status"], "targets": SUMMARY["targets"]}), flush=True)
    return 0 if SUMMARY["status"] == "PASS" and PUBLICATION_DONE else 1

if __name__ == "__main__":
    sys.exit(main())
