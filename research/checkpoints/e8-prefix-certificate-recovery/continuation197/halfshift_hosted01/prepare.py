#!/usr/bin/env python3
"""Authenticate the sparse checkout and copy exact inputs; no Lean/checker invocation."""
from pathlib import Path, PurePosixPath
import argparse, base64, hashlib, importlib.util, json, os, re, subprocess, time
import urllib.parse, urllib.request

REPO = "taco-jpg/p196-algorithm"
BRANCH = "ci/root197-halfshift-native"
PACKET = "research/checkpoints/e8-prefix-certificate-recovery/continuation197/halfshift_hosted01"
WORKFLOW = ".github/workflows/root197-halfshift-native.yml"
PREP_MESSAGE = "research(root197): prepare isolated HalfShift source-environment gate"
ACT_MESSAGE = "ci(root197): verify HalfShift source environment original01"

def need(ok, message):
    if not ok: raise RuntimeError(message)

def unique(items):
    out = {}
    for k, v in items:
        need(k not in out, "Duplicate JSON field")
        out[k] = v
    return out

def parse(raw): return json.loads(raw, object_pairs_hook=unique)

def pin(raw):
    return {"git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
            "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}

def check(raw, expected):
    got = pin(raw)
    need(all(got[k] == expected[k] for k in ("git_blob", "bytes", "sha256")), "Input identity mismatch")
    return got

def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(path.name + ".tmp")
    tmp.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    tmp.replace(path)

def write(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as out: out.write(raw)
    path.chmod(0o444)

def git(*args):
    p = subprocess.run(["git", *args], cwd=WORKSPACE, env={"PATH": "/usr/bin:/bin", "LANG": "C.UTF-8"},
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=60)
    need(p.returncode == 0, "Read-only Git query failed")
    return p.stdout

def sparse_file(name, expected):
    path = PurePosixPath(name)
    need(not path.is_absolute() and ".." not in path.parts and "\\" not in name, "Unsafe source path")
    full = WORKSPACE / name
    need(full.is_file() and not full.is_symlink() and full.resolve().is_relative_to(WORKSPACE.resolve()),
         "Selected sparse input is not an internal regular file")
    raw = full.read_bytes()
    check(raw, expected)
    need(git("ls-tree", "-z", "HEAD", "--", name) ==
         ("100644 blob " + expected["git_blob"] + "\t" + name).encode() + b"\0", "Committed input mode/path mismatch")
    return raw

def api_json(url, token=None, limit=5000000):
    need(url.startswith("https://api.github.com/repos/" + REPO + "/"), "Unexpected API origin")
    headers = {"Accept": "application/vnd.github+json", "User-Agent": "p196-root197-halfshift-original01"}
    if token: headers["Authorization"] = "Bearer " + token
    with urllib.request.urlopen(urllib.request.Request(url, headers=headers), timeout=90) as response:
        raw = response.read(limit + 1)
    need(len(raw) <= limit, "API response exceeds its bound")
    return parse(raw)

def main():
    started = time.monotonic()
    marker = ROOT / "evidence/preentry/PREPARATION_INTENT.json"
    need(not marker.exists(), "Preparation already intended; no automatic retry")
    save(marker, {"status": "PREPARATION_ONLY", "started_monotonic": started})
    need(not (Path(os.environ["RUNNER_TEMP"]) / "p196-2fda-native162").exists(), "Runtime location is not fresh")
    need(os.environ["GITHUB_REPOSITORY"] == REPO and os.environ["GITHUB_REF"] == "refs/heads/" + BRANCH,
         "Wrong repository/ref")
    need(os.environ["GITHUB_EVENT_NAME"] == "push" and os.environ["GITHUB_RUN_ATTEMPT"] == "1", "Wrong event/attempt")
    head = os.environ["GITHUB_SHA"]
    need(re.fullmatch(r"[0-9a-f]{40}", head), "Invalid head SHA")
    event = parse(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    need(event.get("ref") == "refs/heads/" + BRANCH and event.get("after") == head, "Wrong observed event")
    need(event.get("created") is False and event.get("deleted") is False and event.get("forced") is False,
         "Creation, deletion, or forced push is not an activation")
    need(event.get("head_commit", {}).get("message") == ACT_MESSAGE, "Wrong activation message")
    need(git("rev-parse", "HEAD").decode().strip() == head, "Checkout head mismatch")
    parents = git("rev-list", "--parents", "-n", "1", head).decode().split()
    need(len(parents) == 2 and parents[0] == head, "Activation needs exactly one parent")
    prep = parents[1]
    need(event.get("before") == prep, "Preparation is not the observed prior head")
    need(git("log", "-1", "--format=%B", prep).decode().rstrip("\n") == PREP_MESSAGE, "Wrong preparation commit")
    need(git("log", "-1", "--format=%B", head).decode().rstrip("\n") == ACT_MESSAGE, "Wrong exact activation commit")
    activation_path = PACKET + "/ACTIVATION.json"
    need(git("diff-tree", "--no-commit-id", "--name-status", "-r", head).decode() ==
         "A\t" + activation_path + "\n", "Activation must add only ACTIVATION.json")
    activation_raw = (WORKSPACE / activation_path).read_bytes()
    sparse_file(activation_path, pin(activation_raw))
    a = parse(activation_raw)
    need(set(a) == {"schema", "status", "task_id", "nonce", "preparation_commit", "control_git_blob",
                    "workflow_git_blob", "source_inputs_git_blob", "target_git_blob"}, "Unexpected activation fields")
    need(a["schema"] == "p196.root197.halfshift.activation.v1" and
         a["status"] == "AUTHORIZE_NEW_SOURCE_ENVIRONMENT_ORIGINAL01", "Inactive activation")
    need(a["task_id"] == CONTROL["task_id"] and a["preparation_commit"] == prep, "Task/parent mismatch")
    need(re.fullmatch(r"[0-9a-f]{32}", a["nonce"]), "A fixed activation nonce is required")
    control_pin = pin((ROOT / "controls/CONTROL.json").read_bytes())
    need(a["control_git_blob"] == control_pin["git_blob"] and
         a["source_inputs_git_blob"] == CONTROL["files"]["BUILD_INPUTS.json"]["git_blob"] and
         a["target_git_blob"] == "b69c0fa05ab3351c95b4a7d1fd168073bb7e7b94", "Changed selection")
    workflow_raw = (WORKSPACE / WORKFLOW).read_bytes()
    need(pin(workflow_raw)["git_blob"] == a["workflow_git_blob"] and
         git("rev-parse", prep + ":" + WORKFLOW).decode().strip() == a["workflow_git_blob"],
         "Workflow was not fixed in the preparation commit")
    need(git("rev-parse", prep + ":" + PACKET + "/CONTROL.json").decode().strip() == control_pin["git_blob"],
         "Control was not fixed in preparation")
    for name, expected in CONTROL["files"].items():
        need(Path(name).name == name, "Unsafe control filename")
        raw = sparse_file(PACKET + "/" + name, expected)
        check((ROOT / "controls" / name).read_bytes(), expected)
        need(git("rev-parse", prep + ":" + PACKET + "/" + name).decode().strip() == expected["git_blob"],
             "Control changed after preparation")
    # Anonymous, bounded public metadata query. The token below is used only for the Foundation blob.
    history = api_json("https://api.github.com/repos/" + REPO + "/actions/runs?event=push&branch=" +
                       urllib.parse.quote(BRANCH, safe="") + "&per_page=100")
    need(history["total_count"] <= 100, "Run history is not complete in this bounded page")
    run_id = int(os.environ["GITHUB_RUN_ID"])
    current = [r for r in history["workflow_runs"] if r["id"] == run_id]
    need(len(current) == 1 and current[0]["head_sha"] == head and current[0]["run_attempt"] == 1,
         "The original run is not observed")
    need(not [r for r in history["workflow_runs"] if r["path"] == WORKFLOW and r["id"] < run_id],
         "Earlier run exists: no automatic new attempt for an UNKNOWN or failed entry")
    for commit in (prep, head):
        raw = git("cat-file", "commit", commit)
        need(hashlib.sha1(b"commit " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == commit,
             "Original commit body hash mismatch")
        write(ROOT / "evidence/preentry/history" / (commit + ".commit"), raw)
    write(ROOT / "evidence/preentry/ACTIVATION.json", activation_raw)
    write(ROOT / "evidence/preentry/workflow.yml", workflow_raw)

    inputs = parse((ROOT / "controls/BUILD_INPUTS.json").read_bytes())
    need(inputs["schema"] == "p196.rec0.halfshift.cp25.build-input-selection.v1" and
         inputs["committed_ref"] == "1fb9ad6cdece4cba830040f86bd8d29b084c01a6", "Wrong source selection")
    rows = inputs["source_rows"]
    need(len(rows) == 78 and len({r[0] for r in rows}) == 78, "Wrong source count or duplicate module")
    need(inputs["compile_order_rows_one_based"] == [i for i in range(1, 79) if i != 55], "Wrong compile order")
    need(rows[54][0] == "P196.Foundations.LychrelDigitSums" and rows[77][0] == "CompactHalfShift",
         "Wrong special rows")
    spec = importlib.util.spec_from_file_location("pinned_lean_source", ROOT / "controls/lean_source.py")
    scanner = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(scanner)
    sources, raw_count, ignored_count = [], 0, 0
    for number, row in enumerate(rows, start=1):
        module, source_path, oid, size, digest, deps = row
        need(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*", module), "Unsafe module name")
        expected = {"git_blob": oid, "bytes": size, "sha256": digest}
        committed = inputs["committed_path_base"] + source_path
        raw = sparse_file(committed, expected)
        text, expected_imports = raw.decode("utf-8"), []
        code = scanner.strip(text)
        need(not list(scanner.banned_matches(code)) and not list(scanner.meta_matches(code)) and
             not re.search(r"(?<![\w.'])(unsafeCast|skipKernelTC|sorryAx|run_tac)(?![\w'])", code),
             "Source trust check failed: " + module)
        for dep in deps:
            if type(dep) is int:
                need(1 <= dep < number, "Project imports are not topological")
                expected_imports.append(rows[dep - 1][0])
            else:
                need(dep in inputs["official_import_roots"], "Unknown runtime import")
                expected_imports.append(dep)
        need(scanner.imports(text) == expected_imports, "Exact import mismatch: " + module)
        relative = module.replace(".", "/") + ".lean"
        write(ROOT / "sources" / relative, raw)
        count = len(list(scanner.banned_matches(text)))
        raw_count += count
        ignored_count += count
        sources.append({"row": number, "module": module, "relative": relative, "pin": expected,
                        "origin_commit": inputs["committed_ref"], "committed_path": committed,
                        "observed_checkout": head, "imports": expected_imports,
                        "raw_token_hits": count, "code_banned_hits": 0, "code_meta_hits": 0})
    audit = inputs["target"]["full_type_audit"]
    audit_raw = sparse_file(audit["committed_path"], audit)
    need(audit_raw.decode() == audit["complete_text"] and scanner.imports(audit_raw.decode()) == ["CompactHalfShift"],
         "Changed full-type audit")
    need(not list(scanner.banned_matches(scanner.strip(audit_raw.decode()))), "Invalid audit source")
    write(ROOT / "audits/CompactHalfShiftFullTypeAudit01.lean", audit_raw)
    foundation = inputs["accepted_foundation"]
    expected = foundation["object"]
    token = os.environ.get("GH_TOKEN")
    need(token, "Foundation object retrieval requires the read-only job token")
    blob = api_json("https://api.github.com/repos/" + REPO + "/git/blobs/" + expected["git_blob"],
                    token=token, limit=2 * expected["bytes"] + 65536)
    need(blob["sha"] == expected["git_blob"] and blob["encoding"] == "base64" and blob["size"] == expected["bytes"],
         "Wrong Foundation blob metadata")
    raw = base64.b64decode("".join(blob["content"].split()), validate=True)
    check(raw, expected)
    write(ROOT / "objects" / expected["module_relative"], raw)
    save(ROOT / "evidence/preentry/FOUNDATION_RESTORE.json",
         {"status": "EXACT_EXISTING_ACCEPTED_PAIR_RESTORED", "source": foundation["source"],
          "object": expected, "authority": foundation["authority"],
          "compilations": 0, "replays": 0, "module_relabeling": False})
    prepared = {"status": "PREPARED_NO_NATIVE_ENTRY", "started_monotonic": started, "sources": sources,
                "history": {"head": head, "preparation": prep, "run_id": run_id, "run_attempt": 1,
                            "workflow": pin(workflow_raw), "activation": pin(activation_raw),
                            "nonce": a["nonce"], "prior_runs": []},
                "source_count": 78, "new_dependency_builds_selected": 76, "target_builds_selected": 1,
                "foundation_restores": 1, "raw_banned_token_hits": raw_count,
                "comment_or_string_hits_ignored": ignored_count,
                "accepted_CompactCheck_object_recovery_claimed": False}
    save(ROOT / "evidence/preentry/PREPARED.json", prepared)
    print(json.dumps({k: prepared[k] for k in ("status", "source_count", "new_dependency_builds_selected",
                                             "target_builds_selected", "comment_or_string_hits_ignored")}), flush=True)

parser = argparse.ArgumentParser()
parser.add_argument("--root", required=True)
args = parser.parse_args()
ROOT, WORKSPACE = Path(args.root).resolve(), Path(os.environ["GITHUB_WORKSPACE"]).resolve()
CONTROL = parse((ROOT / "controls/CONTROL.json").read_bytes())
need(CONTROL["schema"] == "p196.root197.halfshift.hosted-control.v1", "Wrong control schema")
try:
    main()
except BaseException as error:
    save(ROOT / "evidence/PREPARATION_ERROR.json", {"status": "PREPARATION_FAILED_NO_NATIVE_ENTRY",
         "error_type": type(error).__name__, "message": str(error), "automatic_retry": False})
    print(json.dumps({"status": "PREPARATION_FAILED_NO_NATIVE_ENTRY", "error_type": type(error).__name__,
                      "message": str(error)}), flush=True)
    raise SystemExit(1)
