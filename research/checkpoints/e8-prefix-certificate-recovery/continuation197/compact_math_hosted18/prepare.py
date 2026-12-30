#!/usr/bin/env python3
"""Authenticate the sparse checkout and copy exact inputs; no Lean/checker invocation."""
from pathlib import Path, PurePosixPath
import argparse, base64, hashlib, importlib.util, json, os, re, subprocess, time
import urllib.parse, urllib.request

REPO = "taco-jpg/p196-algorithm"
BRANCH = "ci/root197-compact-math-native18"
PACKET = "research/checkpoints/e8-prefix-certificate-recovery/continuation197/compact_math_hosted18"
WORKFLOW = ".github/workflows/root197-compact-math-native18.yml"
PREP_MESSAGE = "research(root197): prepare Compact mathematics continuation original18"
ACT_MESSAGE = "ci(root197): verify Compact mathematics continuation original18"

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
    headers = {"Accept": "application/vnd.github+json", "User-Agent": "p196-root197-compact-math-original18"}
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
    prep_header = git("cat-file", "commit", prep).split(b"\n\n", 1)[0]
    need(isinstance(CONTROL.get("preparation_parent"), str) and
         re.fullmatch(r"[0-9a-f]{40}", CONTROL["preparation_parent"]), "Invalid bound preparation parent")
    need([line[7:].decode() for line in prep_header.splitlines() if line.startswith(b"parent ")] ==
         [CONTROL["preparation_parent"]], "Wrong terminal-lineage preparation parent")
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
    need(a["schema"] == "p196.root197.compact-math.activation.v1" and
         a["status"] == "AUTHORIZE_COMPACT_MATH_CONTINUATION_ORIGINAL18", "Inactive activation")
    need(a["task_id"] == CONTROL["task_id"] and a["preparation_commit"] == prep, "Task/parent mismatch")
    need(re.fullmatch(r"[0-9a-f]{32}", a["nonce"]), "A fixed activation nonce is required")
    control_pin = pin((ROOT / "controls/CONTROL.json").read_bytes())
    batch_raw = (ROOT / "controls/BATCH.json").read_bytes()
    check(batch_raw, CONTROL["files"]["BATCH.json"])
    batch = parse(batch_raw)
    need(isinstance(batch.get("source_rows"), list) and batch["source_rows"],
         "Missing exact first selected source")
    need(a["control_git_blob"] == control_pin["git_blob"] and
         a["source_inputs_git_blob"] == CONTROL["files"]["BATCH.json"]["git_blob"] and
         a["target_git_blob"] == batch["source_rows"][0]["source"]["pin"]["git_blob"], "Changed selection")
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
    # Anonymous bounded new-run history; authenticated artifact retrieval occurs only before native entry.
    history = api_json("https://api.github.com/repos/" + REPO + "/actions/runs?event=push&branch=" +
                       urllib.parse.quote(BRANCH, safe="") + "&per_page=100")
    need(history["total_count"] <= 100, "Run history is not complete in this bounded page")
    run_id = int(os.environ["GITHUB_RUN_ID"])
    current = [r for r in history["workflow_runs"] if r["id"] == run_id]
    need(len(current) == 1 and current[0]["head_sha"] == head and current[0]["run_attempt"] == 1,
         "The original run is not observed")
    need(not [r for r in history["workflow_runs"] if r["path"] == WORKFLOW and r["id"] < run_id],
         "Earlier run exists: no automatic new attempt for an UNKNOWN or failed entry")
    previous = CONTROL["previous_terminal_attempt"]
    need(previous["head"] == CONTROL["continuation"]["last_native_head"],
         "The previous mathematics head differs from its bound native authority")
    previous_run = api_json("https://api.github.com/repos/" + REPO + "/actions/runs/" +
                            str(previous["run_id"]))
    need(previous_run["id"] == previous["run_id"] and
         previous_run["head_sha"] == previous["head"] and previous_run["run_attempt"] == 1 and
         previous_run["head_branch"] == previous["branch"] and previous_run["event"] == "push" and
         previous_run["status"] == "completed" and previous_run["conclusion"] == "success" and
         previous_run["path"] == previous["workflow_path"] and
         previous_run["repository"]["id"] == CONTROL["repository_id"],
         "The preceding mathematics entry is not the exact terminal success")
    previous_raw = (ROOT / "controls/PREVIOUS_RESULT.json").read_bytes()
    check(previous_raw, previous["result"])
    pr = parse(previous_raw)
    need(pr["schema"] == "p196.root197.compact-math.original-native.v1" and
         pr["status"] == "PASS_FROZEN_COMPACT_MATHEMATICS_BATCH" and pr["automatic_resume"] is False and
         pr["history"]["head"] == previous["head"] and pr["history"]["run_id"] == previous["run_id"] and
         pr["history"]["run_attempt"] == 1 and pr["control"] == previous["control"] and
         pr["source_inputs"] == previous["source_inputs"] and
         pr["actual_stage_intents"] == {"strict-build": 1, "official-same-object-replay": 1,
                                         "imported-full-type-axiom-audit": 1},
         "Previous result is not the bound Math17 full terminal")
    need([m["module"] for m in pr["modules"]] == ["CompactFreeOddRootBridge"] and
         len(previous["accepted_modules"]) == 1 and len(pr["objects_observed"]) == 89 and
         pr["provider_restores"] == 88 and pr["provider_compile_calls"] == 0 and
         pr["provider_replay_calls"] == 0 and previous["new_objects_selected_for_restore"] == 0,
         "Previous acceptance or excluded-object scope changed")
    for accepted, expected in zip(pr["modules"], previous["accepted_modules"]):
        need(all(accepted[k] == expected[k] for k in
                 ("module", "source", "audit", "object", "endpoint_axioms")) and
             accepted["status"] == "STRICT_REPLAY_FULL_TYPES_AXIOMS_PASS" and
             [st["stage"] for st in accepted["stages"]] ==
                 ["strict-build", "official-same-object-replay", "imported-full-type-axiom-audit"] and
             all(st["status"] == "PASS" and st["exit_code"] == 0 and not st["wall_timeout"]
                 for st in accepted["stages"]),
             "Previous accepted module is not exactly bound")
    need(abs(pr["elapsed_from_preparation_seconds"] -
             previous["elapsed_from_preparation_seconds"]) < 0.00000001 and
         pr["cumulative_actual_elapsed_seconds"] is None and
         pr["unmeasured_prior_preparation_runs"] == CONTROL["budget"]["unmeasured_prior_preparation_runs"] and
         abs(pr["cumulative_known_actual_elapsed_seconds"] -
             CONTROL["budget"]["prior_actual_seconds"]) < 0.00000001 and
         pr["cumulative_debited_seconds"] <= CONTROL["budget"]["prior_debit_seconds"],
         "Previous measured subtotal, unknown-time qualification or cumulative debit changed")
    save(ROOT / "evidence/preentry/PREVIOUS_TERMINAL_ATTEMPT.json", previous)
    preentry = CONTROL["previous_preentry_attempt"]
    preentry_raw = (ROOT / "controls/PREVIOUS_PREENTRY_INTAKE.json").read_bytes()
    check(preentry_raw, CONTROL["files"]["PREVIOUS_PREENTRY_INTAKE.json"])
    check(preentry_raw, preentry["root_intake"])
    prior_preentry = parse(preentry_raw)
    need(prior_preentry["status"] == "ORIGINAL13_PREPARATION_FAILED_NO_NATIVE_ENTRY" and
         prior_preentry["original"]["run_id"] == preentry["run_id"] and
         prior_preentry["original"]["head"] == preentry["head"] and
         prior_preentry["original"]["branch"] == preentry["branch"] and
         prior_preentry["original"]["workflow"] == preentry["workflow_path"] and
         prior_preentry["original"]["run_attempt"] == 1 and
         prior_preentry["original_preparation_commit"]["sha"] == preentry["preparation_commit"] and
         prior_preentry["observed_failure"]["message"] == "Wrong terminal-lineage preparation parent" and
         prior_preentry["execution"]["result_json_present"] is False and
         prior_preentry["execution"]["source_native_status"] == "UNENTERED" and
         prior_preentry["execution"]["provider_restore_calls"] == 0 and
         prior_preentry["execution"]["new_strict_builds"] == 0 and
         prior_preentry["execution"]["new_official_replays"] == 0 and
         prior_preentry["execution"]["new_imported_audits"] == 0,
         "The preceding preparation is not the exact known no-native failure")
    prior_error = [r for r in prior_preentry["original_reports"]
                   if r["path"] == "evidence/PREPARATION_ERROR.json"]
    need(len(prior_error) == 1, "Missing original preparation error")
    check(prior_error[0]["text"].encode("utf-8"), preentry["error"])
    need(parse(prior_error[0]["text"]) ==
         {"automatic_retry": False, "error_type": "RuntimeError",
          "message": "Wrong terminal-lineage preparation parent",
          "status": "PREPARATION_FAILED_NO_NATIVE_ENTRY"}, "Changed original preparation error")
    prior_run = api_json("https://api.github.com/repos/" + REPO + "/actions/runs/" +
                        str(preentry["run_id"]))
    need(prior_run["id"] == preentry["run_id"] and prior_run["head_sha"] == preentry["head"] and
         prior_run["run_attempt"] == 1 and prior_run["event"] == "push" and
         prior_run["head_branch"] == preentry["branch"] and
         prior_run["path"] == preentry["workflow_path"] and
         prior_run["status"] == "completed" and prior_run["conclusion"] == "failure" and
         prior_run["repository"]["id"] == CONTROL["repository_id"],
         "The preceding preparation run is not terminal")
    need(CONTROL["budget"]["prior_actual_seconds"] == 1962.7718381159998 and
         CONTROL["budget"]["unmeasured_prior_preparation_runs"] == [preentry["run_id"]] and
         CONTROL["budget"]["prior_preentry_reserved_seconds"] == 20 and
         CONTROL["budget"]["prior_debit_seconds"] == 1992 and
         CONTROL["budget"]["remaining_seconds"] == 17808 and
         prior_preentry["budget"]["preparation_actual_seconds"] is None and
         prior_preentry["budget"]["observed_api_run_envelope_seconds"] == 19 and
         prior_preentry["budget"]["next_debit_seconds"] == 1743,
         "Unmeasured preparation time or conservative budget changed")
    save(ROOT / "evidence/preentry/PREVIOUS_PREENTRY_ATTEMPT.json", preentry)
    for commit in (prep, head):
        raw = git("cat-file", "commit", commit)
        need(hashlib.sha1(b"commit " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == commit,
             "Original commit body hash mismatch")
        write(ROOT / "evidence/preentry/history" / (commit + ".commit"), raw)
    write(ROOT / "evidence/preentry/ACTIVATION.json", activation_raw)
    write(ROOT / "evidence/preentry/workflow.yml", workflow_raw)

    base_inputs = parse((ROOT / "controls/BASE_INPUTS.json").read_bytes())
    need(batch["schema"] == "p196.root197.compact-math-batch.v1" and
         batch["compile_order"] == [1, 2] and batch["budget"] == CONTROL["budget"], "Wrong frozen math batch")
    rows = batch["source_rows"]
    need(len(rows) == 2 and [r["module"] for r in rows] == CONTROL["build_scope"]["batch_order"],
         "Changed two-module predecessor/second-layer order")
    need(base_inputs["schema"] == "p196.rec0.halfshift.cp25.build-input-selection.v1" and
         len(base_inputs["source_rows"]) == 78, "Wrong common source authority")
    common = {r[0] for r in base_inputs["source_rows"][:77]}
    need("CompactHalfShift" not in common, "Original77 must exclude its historical HalfShift row")
    supplement = parse((ROOT / "controls/SUPPLEMENT.json").read_bytes())
    need([r["module"] for r in supplement["modules"]] ==
         ["CompactHalfShift", "CompactCompatibility", "CompactThreeCheck"],
         "Wrong accepted source supplement")
    extra_modules = {r["module"] for r in supplement["modules"]}
    need(not common.intersection(extra_modules), "Overlapping accepted source modules")
    positive = parse((ROOT / "controls/POSITIVE_PROVIDER.json").read_bytes())
    need([r["module"] for r in positive["modules"]] == ["CompactPositiveRows"],
         "Wrong accepted PositiveRows source")
    positive_modules = {r["module"] for r in positive["modules"]}
    need(not (common | extra_modules).intersection(positive_modules),
         "Overlapping PositiveRows provider")
    boundary = parse((ROOT / "controls/BOUNDARY_PROVIDER.json").read_bytes())
    need([r["module"] for r in boundary["modules"]] == ["CompactFiveFlagBoundary"],
         "Wrong accepted Boundary source")
    boundary_modules = {r["module"] for r in boundary["modules"]}
    need(not (common | extra_modules | positive_modules).intersection(boundary_modules),
         "Overlapping Boundary provider")
    windows = parse((ROOT / "controls/WINDOWS_PROVIDER.json").read_bytes())
    need([r["module"] for r in windows["modules"]] == ["CompactExceptionalFlagWindows"],
         "Wrong accepted Windows source")
    windows_modules = {r["module"] for r in windows["modules"]}
    need(not (common | extra_modules | positive_modules | boundary_modules).intersection(windows_modules),
         "Overlapping Windows provider")
    gd = parse((ROOT / "controls/GEOMETRY_DELETING_PROVIDER.json").read_bytes())
    need([r["module"] for r in gd["modules"]] ==
         ["CompactDonorGeometry", "CompactDeletingHeadMatch"], "Wrong accepted geometry/deleting sources")
    gd_modules = {r["module"] for r in gd["modules"]}
    need(not (common | extra_modules | positive_modules | boundary_modules | windows_modules).intersection(gd_modules),
         "Overlapping geometry/deleting providers")
    cut = parse((ROOT / "controls/CUT_ROTATION_PROVIDER.json").read_bytes())
    need([r["module"] for r in cut["modules"]] == ["CompactCutRotation"],
         "Wrong accepted CutRotation source")
    cut_modules = {r["module"] for r in cut["modules"]}
    need(not (common | extra_modules | positive_modules | boundary_modules | windows_modules | gd_modules).intersection(cut_modules),
         "Overlapping CutRotation provider")
    footprint = parse((ROOT / "controls/FOOTPRINT_PROVIDER.json").read_bytes())
    need([r["module"] for r in footprint["modules"]] == ["CompactHeadFootprint"],
         "Wrong accepted Footprint source")
    footprint_modules = {r["module"] for r in footprint["modules"]}
    need(not (common | extra_modules | positive_modules | boundary_modules | windows_modules | gd_modules | cut_modules).intersection(footprint_modules),
         "Overlapping Footprint provider")
    periodic = parse((ROOT / "controls/PERIODIC_PROVIDER.json").read_bytes())
    need([r["module"] for r in periodic["modules"]] == ["CompactPeriodicHeadFootprint"],
         "Wrong accepted Periodic source")
    periodic_modules = {r["module"] for r in periodic["modules"]}
    need(not (common | extra_modules | positive_modules | boundary_modules | windows_modules | gd_modules | cut_modules | footprint_modules).intersection(periodic_modules),
         "Overlapping Periodic provider")
    center = parse((ROOT / "controls/CENTER_PROVIDER.json").read_bytes())
    need([r["module"] for r in center["modules"]] == ["CompactFixedRootCenter"],
         "Wrong accepted Center source")
    center_modules = {r["module"] for r in center["modules"]}
    need(not (common | extra_modules | positive_modules | boundary_modules | windows_modules | gd_modules | cut_modules | footprint_modules | periodic_modules).intersection(center_modules),
         "Overlapping Center provider")
    spec = importlib.util.spec_from_file_location("pinned_lean_source", ROOT / "controls/lean_source.py")
    scanner = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(scanner)
    sources, raw_count, available = [], 0, set(common) | extra_modules | positive_modules | boundary_modules | windows_modules | gd_modules | cut_modules | footprint_modules | periodic_modules | center_modules
    for number, row in enumerate(rows, 1):
        module = row["module"]
        need(row["row"] == number and module not in available and
             re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*", module),
             "Duplicate or unsafe new module")
        relative = module.replace(".", "/") + ".lean"
        need(row["source"]["relative"] == "sources/" + relative, "Wrong canonical source path")
        raw = sparse_file(PACKET + "/" + row["source"]["relative"], row["source"]["pin"])
        text = raw.decode("utf-8")
        code = scanner.strip(text)
        need(not list(scanner.banned_matches(code)) and not list(scanner.meta_matches(code)) and
             not re.search(r"(?<![\w.'])(unsafeCast|skipKernelTC|sorryAx|run_tac)(?![\w'])", code),
             "Source trust check failed: " + module)
        need(scanner.imports(text) == row["imports"] and all(x in available or x == "Lean.PrivateName" for x in row["imports"]),
             "Unrestored or non-topological import")
        write(ROOT / row["source"]["relative"], raw)
        count = len(list(scanner.banned_matches(text)))
        raw_count += count
        sources.append({"row": number, "module": module, "relative": relative,
                        "pin": row["source"]["pin"], "committed_path": PACKET + "/" + row["source"]["relative"],
                        "observed_checkout": head, "imports": row["imports"],
                        "raw_token_hits": count, "code_banned_hits": 0, "code_meta_hits": 0})
        audit = row["audit"]
        need(audit["relative"].startswith("audits/") and Path(audit["relative"]).suffix == ".lean",
             "Wrong audit path")
        audit_raw = sparse_file(PACKET + "/" + audit["relative"], audit["pin"])
        audit_text = audit_raw.decode("utf-8")
        audit_code = scanner.strip(audit_text)
        need(scanner.imports(audit_text) == [module] and not list(scanner.banned_matches(audit_code)) and
             not list(scanner.meta_matches(audit_code)), "Changed or unsafe imported audit")
        need(re.findall(r"^#print axioms ([A-Za-z0-9_.']+)$", audit_code, re.MULTILINE) == row["endpoints"] and
             len(row["endpoints"]) > 0, "Wrong endpoint/axiom audit list")
        write(ROOT / audit["relative"], audit_raw)
        available.add(module)
    token = os.environ.get("GH_TOKEN")
    need(token, "Exact original artifact retrieval requires the read-only job token")
    restore_spec = importlib.util.spec_from_file_location("pinned_common_restore", ROOT / "controls/restore_common.py")
    restore_module = importlib.util.module_from_spec(restore_spec)
    restore_spec.loader.exec_module(restore_module)
    restored = restore_module.restore(ROOT, CONTROL, base_inputs, token)
    extra_spec = importlib.util.spec_from_file_location("pinned_supplement_restore",
                                                       ROOT / "controls/restore_supplement.py")
    extra_module = importlib.util.module_from_spec(extra_spec)
    extra_spec.loader.exec_module(extra_module)
    extra = extra_module.restore(ROOT, CONTROL, token, restore_module)
    positive_spec = importlib.util.spec_from_file_location("pinned_positive_restore",
                                                          ROOT / "controls/restore_positive.py")
    positive_module = importlib.util.module_from_spec(positive_spec)
    positive_spec.loader.exec_module(positive_module)
    pos = positive_module.restore(ROOT, CONTROL, token, restore_module)
    boundary_spec = importlib.util.spec_from_file_location("pinned_boundary_restore",
                                                          ROOT / "controls/restore_boundary.py")
    boundary_module = importlib.util.module_from_spec(boundary_spec)
    boundary_spec.loader.exec_module(boundary_module)
    bound = boundary_module.restore(ROOT, CONTROL, token, restore_module)
    windows_spec = importlib.util.spec_from_file_location("pinned_windows_restore",
                                                         ROOT / "controls/restore_windows.py")
    windows_module = importlib.util.module_from_spec(windows_spec)
    windows_spec.loader.exec_module(windows_module)
    win = windows_module.restore(ROOT, CONTROL, token, restore_module)
    gd_spec = importlib.util.spec_from_file_location("pinned_geometry_deleting_restore",
                                                    ROOT / "controls/restore_geometry_deleting.py")
    gd_module = importlib.util.module_from_spec(gd_spec)
    gd_spec.loader.exec_module(gd_module)
    geo = gd_module.restore(ROOT, CONTROL, token, restore_module)
    cut_spec = importlib.util.spec_from_file_location("pinned_cut_rotation_restore",
                                                     ROOT / "controls/restore_cut_rotation.py")
    cut_module = importlib.util.module_from_spec(cut_spec)
    cut_spec.loader.exec_module(cut_module)
    rotation = cut_module.restore(ROOT, CONTROL, token, restore_module)
    footprint_spec = importlib.util.spec_from_file_location("pinned_footprint_restore",
                                                           ROOT / "controls/restore_footprint.py")
    footprint_module = importlib.util.module_from_spec(footprint_spec)
    footprint_spec.loader.exec_module(footprint_module)
    foot = footprint_module.restore(ROOT, CONTROL, token, restore_module)
    periodic_spec = importlib.util.spec_from_file_location("pinned_periodic_restore",
                                                          ROOT / "controls/restore_periodic.py")
    periodic_module = importlib.util.module_from_spec(periodic_spec)
    periodic_spec.loader.exec_module(periodic_module)
    period = periodic_module.restore(ROOT, CONTROL, token, restore_module)
    center_spec = importlib.util.spec_from_file_location("pinned_center_restore",
                                                        ROOT / "controls/restore_center.py")
    center_module = importlib.util.module_from_spec(center_spec)
    center_spec.loader.exec_module(center_module)
    cent = center_module.restore(ROOT, CONTROL, token, restore_module)
    prepared = {"status": "PREPARED_NO_NATIVE_ENTRY", "started_monotonic": started,
                "sources": restored["sources"] + extra["sources"] + pos["sources"] + bound["sources"] + win["sources"] + geo["sources"] + rotation["sources"] + foot["sources"] + period["sources"] + cent["sources"] + sources,
                "history": {"head": head, "preparation": prep, "run_id": run_id, "run_attempt": 1,
                            "workflow": pin(workflow_raw), "activation": pin(activation_raw),
                            "nonce": a["nonce"], "prior_runs": [],
                            "previous_terminal_attempt": previous,
                            "previous_preentry_attempt": preentry},
                "source_count": 91, "new_module_builds_selected": 2, "full_type_audits_selected": 2,
                "provider_restores": 89, "provider_compile_calls": 0, "provider_replay_calls": 0,
                "provider_restore": pin((ROOT / "evidence/preentry/PROVIDER_RESTORE.json").read_bytes()),
                "supplement_restore": pin((ROOT / "evidence/preentry/SUPPLEMENT_RESTORE.json").read_bytes()),
                "positive_restore": pin((ROOT / "evidence/preentry/POSITIVE_RESTORE.json").read_bytes()),
                "boundary_restore": pin((ROOT / "evidence/preentry/BOUNDARY_RESTORE.json").read_bytes()),
                "windows_restore": pin((ROOT / "evidence/preentry/WINDOWS_RESTORE.json").read_bytes()),
                "geometry_deleting_restore": pin((ROOT / "evidence/preentry/GEOMETRY_DELETING_RESTORE.json").read_bytes()),
                "cut_rotation_restore": pin((ROOT / "evidence/preentry/CUT_ROTATION_RESTORE.json").read_bytes()),
                "footprint_restore": pin((ROOT / "evidence/preentry/FOOTPRINT_RESTORE.json").read_bytes()),
                "periodic_restore": pin((ROOT / "evidence/preentry/PERIODIC_RESTORE.json").read_bytes()),
                "center_restore": pin((ROOT / "evidence/preentry/CENTER_RESTORE.json").read_bytes()),
                "prior_budget_debit_seconds": 1992, "raw_banned_token_hits": raw_count,
                "comment_or_string_hits_ignored": raw_count}
    save(ROOT / "evidence/preentry/PREPARED.json", prepared)
    print(json.dumps({k: prepared[k] for k in ("status", "source_count", "new_module_builds_selected",
                                             "full_type_audits_selected", "provider_restores")}), flush=True)

parser = argparse.ArgumentParser()
parser.add_argument("--root", required=True)
args = parser.parse_args()
ROOT, WORKSPACE = Path(args.root).resolve(), Path(os.environ["GITHUB_WORKSPACE"]).resolve()
CONTROL = parse((ROOT / "controls/CONTROL.json").read_bytes())
need(CONTROL["schema"] == "p196.root197.compact-math.hosted-control.v1", "Wrong control schema")
try:
    main()
except BaseException as error:
    save(ROOT / "evidence/PREPARATION_ERROR.json", {"status": "PREPARATION_FAILED_NO_NATIVE_ENTRY",
         "error_type": type(error).__name__, "message": str(error), "automatic_retry": False})
    print(json.dumps({"status": "PREPARATION_FAILED_NO_NATIVE_ENTRY", "error_type": type(error).__name__,
                      "message": str(error)}), flush=True)
    raise SystemExit(1)
