"""Complete only the reviewed metadata suffix of the original Fresh4 run.

Original native provenance remains source98e0/run51861046382. No cache install,
Lean invocation, fixture, bounded source parser, artifact download, container
pass, or object-key computation is performed by this controller.
"""
from __future__ import annotations
import base64
import hashlib
import gzip
import json
import os
from pathlib import Path, PurePosixPath
import re
import resource
import signal
import stat
import subprocess
import sys
import tempfile
import time
import traceback

REPOSITORY = "taco-jpg/p196-algorithm"
BRANCH = "ci/494839-w23-terminal16-leaf4-catalog-completion"
WORKFLOW = ".github/workflows/ci-w20-terminal16-leaf4-catalog-completion.yml"
ROOT = "research/checkpoints/494839-w20-terminal16-leaf4-catalog-completion"
EVIDENCE = "w20-terminal16-leaf4-catalog-completion"
ORIGINAL_SOURCE = "98e0cc372921ecd086ac16cf4de76d34309f6b77"
ORIGINAL_RUN = 51861046382
ORIGINAL_JOB = 160335898132
MEMORY = 6442450944
COMMAND_SECONDS = 600
TOTAL_SECONDS = 4200
MAX_TEXT = 8 * 1024 * 1024
MAX_COMMAND_LOGS = 16 * 1024 * 1024
METADATA_GIT_POLICY = {
    "core.packedGitWindowSize": "1m", "core.packedGitLimit": "32m",
    "pack.windowMemory": "32m"}
OUTPUT_REPORT = "reports/research/W20Terminal16Leaf4"
COMPLETION_REPORT = OUTPUT_REPORT + "/catalog-completion-source.json"
CATALOG_OUTPUTS = (
    "docs/catalog/files.csv", "docs/catalog/sources.json",
    "docs/catalog/projects.json", "docs/catalog/archives.csv.gz",
    "docs/catalog/duplicates.json", "docs/catalog/summary.json",
    "docs/catalog/audits.json", "docs/catalog/endpoints.csv",
    "docs/RESEARCH_INDEX.md", "docs/DRAFT_INDEX.md", "docs/FORMALIZATION_BACKLOG.md",
    "docs/FILE_INDEX.md", "docs/ARCHIVE_CONTENTS.md", "docs/COMPUTATION_INDEX.md")
AUDIT_OUTPUTS = ("docs/audit/checkpoint_audit.json", "docs/audit/frozen_source_map.tsv")
REPORT_NAMES = (
    "artifact-source.json", "artifact.json", "cache-binding.json",
    "cache-files.json", "cohorts.json", "prebuild-verification.json",
    "resource-monitor.json", "source_manifest.json", "verification.json")
COMMANDS = (
    ("python3", "tools/audit_checkpoints.py", "--write"),
    ("python3", "tools/research_catalog.py", "--write"),
    ("python3", "tools/research_catalog.py", "--check"),
    ("python3", "tools/check_references.py", "--check"),
    ("python3", "tools/audit_checkpoints.py", "--check"),
    ("python3", "tools/audit_preservation.py", "--check"))
FIXTURES = {
    "w20-foundation43-fixtures": 31, "w20-foundation157-fixtures": 16,
    "w20-foundation191-fixtures": 16, "w20-prebuild-fixtures": 18,
    "w20-partial-retry-fixtures": 16}
CURRENT_CHILD = None


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def pin(raw):
    return {"bytes": len(raw), "sha256": digest(raw),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def pin3(value):
    require(isinstance(value, dict) and type(value.get("bytes")) is int
            and 0 <= value["bytes"] <= MAX_TEXT
            and re.fullmatch(r"[0-9a-f]{64}", str(value.get("sha256", "")))
            and re.fullmatch(r"[0-9a-f]{40}", str(value.get("git_blob", ""))),
            "Invalid bounded immutable text pin")
    return {key: value[key] for key in ("bytes", "sha256", "git_blob")}


def checked(raw, expected):
    require(pin(raw) == pin3(expected), "Exact retained byte identity differs")
    return raw


def relative(name):
    require(isinstance(name, str) and name and not name.startswith("/")
            and "\\" not in name and all(ord(x) >= 32 for x in name)
            and all(x not in ("", ".", "..") for x in name.split("/"))
            and PurePosixPath(name).as_posix() == name, "Unsafe repository path")
    return name


def regular(name, missing=False, limit=MAX_TEXT):
    name = relative(name)
    parts = Path(name).parts
    for i in range(1, len(parts) + 1):
        path = Path(*parts[:i])
        try:
            mode = path.lstat().st_mode
        except FileNotFoundError:
            if missing:
                return None
            raise
        require(not stat.S_ISLNK(mode), "Symlink in a confined repository path")
        require(stat.S_ISREG(mode) if i == len(parts) else stat.S_ISDIR(mode),
                "Repository path is not a regular file")
    require(Path(name).stat().st_size <= limit, "Repository text exceeds bound")
    return Path(name).read_bytes()


def replace_exact(name, raw, expected_old):
    name = relative(name)
    require(isinstance(raw, bytes) and len(raw) <= MAX_TEXT, "Invalid text write")
    require(regular(name, missing=True) == expected_old, "Write preimage changed")
    parent = Path(name).parent
    current = Path(".")
    for part in parent.parts:
        if part == ".":
            continue
        current = current / part
        if not current.exists():
            current.mkdir()
        require(current.is_dir() and not current.is_symlink(), "Unsafe output parent")
    fd, temporary = tempfile.mkstemp(prefix=".catalog-completion-", dir=parent)
    try:
        with os.fdopen(fd, "wb") as stream:
            stream.write(raw)
        os.chmod(temporary, 0o644)
        require(regular(name, missing=True) == expected_old, "Atomic preimage changed")
        os.replace(temporary, name)
    finally:
        if os.path.exists(temporary):
            os.unlink(temporary)
    require(regular(name) == raw, "Written report bytes differ")


def json_bytes(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()


def record(directory, name, value):
    require("/" not in name and name not in ("", ".", ".."), "Invalid receipt basename")
    raw = json_bytes(value)
    with (directory / name).open("xb") as stream:
        stream.write(raw)
    return pin(raw)


def git(*args, ok=True):
    result = subprocess.run(
        ["git", "-c", "core.packedGitWindowSize=1m", "-c", "core.packedGitLimit=32m",
         "-c", "pack.windowMemory=32m", *args],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=120, check=False)
    if ok:
        require(result.returncode == 0,
                "Git operation failed rc=" + str(result.returncode) + ": "
                + result.stderr.decode("utf-8", "replace"))
    return result


def leaf(commit, name):
    require(re.fullmatch(r"[0-9a-f]{40}", commit), "Invalid immutable commit")
    name = relative(name)
    rows = [r for r in git("ls-tree", "-z", "--full-tree", commit, "--", name).stdout.split(b"\0") if r]
    if not rows:
        return None
    require(len(rows) == 1, "Ambiguous committed path")
    header, found = rows[0].split(b"\t", 1)
    mode, kind, blob = header.decode().split()
    require(found.decode() == name and mode in ("100644", "100755") and kind == "blob",
            "Committed path is not a regular blob")
    return {"mode": mode, "git_blob": blob}


def committed(commit, name, expected):
    p = pin3(expected)
    item = leaf(commit, name)
    require(item is not None and item["git_blob"] == p["git_blob"],
            "Committed immutable file pin differs")
    require(int(git("cat-file", "-s", p["git_blob"]).stdout) == p["bytes"],
            "Committed byte count differs")
    return checked(git("cat-file", "blob", p["git_blob"]).stdout, p)


def environment():
    require(os.environ["GITHUB_REPOSITORY"] == REPOSITORY
            and os.environ["GITHUB_REF_NAME"] == BRANCH
            and os.environ["GITHUB_REF"] == "refs/heads/" + BRANCH
            and os.environ["GITHUB_RUN_ATTEMPT"] == "1",
            "Wrong repository/branch or duplicate run attempt")
    require(os.environ["GITHUB_WORKFLOW_REF"].split("@", 1)[0]
            == REPOSITORY + "/" + WORKFLOW, "Wrong completion workflow")
    source = os.environ["GITHUB_SHA"]
    require(re.fullmatch(r"[0-9a-f]{40}", source)
            and git("rev-parse", "HEAD").stdout.decode().strip() == source,
            "Current source differs from the real workflow identity")
    require(resource.getrlimit(resource.RLIMIT_AS) == (MEMORY, MEMORY),
            "Completion requires the inherited 6GiB address-space bound")
    require(git("remote", "get-url", "origin").stdout.decode().strip()
            in ("https://github.com/" + REPOSITORY, "https://github.com/" + REPOSITORY + ".git"),
            "Unexpected publication remote")
    require(not git("status", "--porcelain", "--untracked-files=all").stdout,
            "Completion checkout must begin clean")
    require(not Path("lean/.lake").exists() and not Path("lean/.lake").is_symlink(),
            "Catalog completion must start without a live native cache")
    raw = regular(ROOT + "/INPUTS.json")
    require(digest(raw) == os.environ["COMPLETION_INPUTS_SHA256"], "Completion INPUTS differs")
    cfg = json.loads(raw)
    require(cfg["ready"] is True and cfg["schema"] == "p196-fresh4-catalog-only-completion-v1",
            "Completion configuration is not activated")
    require((cfg["repository"], cfg["branch"], cfg["workflow"], cfg["root"])
            == (REPOSITORY, BRANCH, WORKFLOW, ROOT), "Completion identity contract differs")
    require(committed(source, ROOT + "/INPUTS.json", pin(raw)) == raw,
            "Completion INPUTS is not the committed source")
    require(set(cfg["support"]) == {"controller.py", "ORIGINAL_INPUTS.json", "PLACEMENT.json"},
            "Completion support set differs")
    for name, expected in cfg["support"].items():
        data = checked(regular(ROOT + "/" + name), expected)
        require(committed(source, ROOT + "/" + name, expected) == data,
                "Completion support is not committed")
    workflow = regular(WORKFLOW)
    require(committed(source, WORKFLOW, pin(workflow)) == workflow, "Workflow source differs")
    normalized, replacements = re.subn(
        rb'COMPLETION_INPUTS_SHA256: "[0-9a-f]{64}"',
        b'COMPLETION_INPUTS_SHA256: "UNBOUND_COMPLETION_INPUTS_SHA256"', workflow)
    require(replacements == 1 and digest(normalized) == cfg["normalized_workflow_sha256"],
            "Reviewed completion workflow shape differs")
    require(cfg.get("metadata_git_policy") == METADATA_GIT_POLICY,
            "Exact metadata-child Git pack policy differs")
    require(cfg["commands"] == [list(x) for x in COMMANDS]
            and cfg["limits"] == {"command_wall_seconds": COMMAND_SECONDS,
                "total_wall_seconds": TOTAL_SECONDS, "virtual_memory_bytes": MEMORY},
            "Metadata command order or limits differ")
    stage = cfg["source_stage"]
    require(re.fullmatch(r"[0-9a-f]{40}", stage["commit"])
            and re.fullmatch(r"[0-9a-f]{40}", stage["tree"])
            and git("rev-parse", stage["commit"] + "^{tree}").stdout.decode().strip() == stage["tree"],
            "Final source stage is missing or differs")
    git("merge-base", "--is-ancestor", stage["commit"], source)
    changed = git("diff", "--name-only", stage["commit"], source).stdout.decode().splitlines()
    require(all(p == WORKFLOW or p.startswith(ROOT + "/") for p in changed),
            "Activation changed paths outside its owned controller/configuration")
    original_raw = regular(ROOT + "/ORIGINAL_INPUTS.json")
    original = json.loads(original_raw)
    require(pin(original_raw) == cfg["original_inputs"]
            and committed(ORIGINAL_SOURCE,
                "research/checkpoints/494839-w20-terminal16-leaf4-gate/INPUTS.json",
                cfg["original_inputs"]) == original_raw,
            "Original native INPUTS binding differs")
    require(original["output_report"] == OUTPUT_REPORT and len(original["projects"]) == 4,
            "Original report interface differs")
    for name in original["protected_tools"]:
        require(leaf(ORIGINAL_SOURCE, name) == leaf(source, name),
                "An original protected tool/configuration changed")
    require(set(cfg["metadata_tools"]) == {x[1] for x in COMMANDS},
            "Metadata tool set differs")
    for name, expected in cfg["metadata_tools"].items():
        checked(regular(name), expected)
        require(leaf(source, name) == leaf(ORIGINAL_SOURCE, name),
                "Metadata tool is not the original unchanged source")
    for name, expected in {**original["source_files"], **original["registry_files"],
                           **original["reports"]}.items():
        checked(regular(name), expected)
        require(committed(ORIGINAL_SOURCE, name, expected) == regular(name),
                "Original canonical preimage differs")
    placement = json.loads(regular(ROOT + "/PLACEMENT.json"))
    require(len(placement["entries"]) == 14 and placement["base"]["commit"] == ORIGINAL_SOURCE
            and placement["counts"]["canonical_paths_untouched"] == 12,
            "Frozen fourteen-operation placement differs")
    for entry in placement["entries"]:
        item = leaf(source, entry["path"])
        require(item is None if entry["sha"] is None else item == {
            "mode": entry["mode"], "git_blob": entry["sha"]},
            "Reviewed archival placement is not present")
    require(regular(COMPLETION_REPORT, missing=True) is None,
            "This completion already has a current receipt")
    return cfg, original, source


def custody(cfg, source):
    c = cfg["custody"]
    require(re.fullmatch(r"[0-9a-f]{40}", c["commit"])
            and c["root"] == "research/checkpoints/494839-w20-terminal16-leaf4-gate/accepted/51861046382"
            and c["manifest"]["git_blob"] == "cb8c772157939f4334aed1e97606c29ad0343cee"
            and c["fully_read_back_and_reviewed"] is True,
            "Final custody binding is incomplete")
    pin3(c["transport_guard"])
    pin3(c["root_review"])
    require(c["transport_guard"]["git_blob"] == "868dec70f13912c1d1a4f20b8329c52ef2bab51f",
            "Final custody transport review differs")
    git("merge-base", "--is-ancestor", c["commit"], cfg["source_stage"]["commit"])
    raw = committed(c["commit"], c["root"] + "/RETENTION.json", c["manifest"])
    manifest = json.loads(raw)
    require(manifest["original_source_commit"] == ORIGINAL_SOURCE
            and manifest["original_run_id"] == ORIGINAL_RUN
            and manifest["original_job_id"] == ORIGINAL_JOB
            and manifest["whole_original_workflow_conclusion"] == "failure"
            and manifest["catalog_completion_pending"] is True
            and manifest["status"] == "PERMANENT_NATIVE4_EVIDENCE_CATALOG_COMPLETION_PENDING"
            and len(manifest["files"]) == 208,
            "Original custody origin/count/status differs")
    observed = {}
    prefix = c["root"] + "/"
    for row in git("ls-tree", "-r", "-z", "--full-tree", c["commit"], "--", c["root"]).stdout.split(b"\0"):
        if not row:
            continue
        header, name = row.split(b"\t", 1)
        mode, kind, sha = header.decode().split()
        name = name.decode()
        require(name.startswith(prefix) and mode == "100644" and kind == "blob",
                "Custody leaf mode/path differs")
        observed[name[len(prefix):]] = sha
    expected = {name: p["git_blob"] for name, p in manifest["files"].items()}
    expected["RETENTION.json"] = c["manifest"]["git_blob"]
    require(observed == expected and len(observed) == 209,
            "Permanent custody tree does not match its exact manifest")
    for name in manifest["files"]:
        relative(name)
    allowed = cfg["retained_metadata"]
    require(len(allowed) == 19 and set(allowed) == {
        "authentication", "resources", "current_resources", "parser", "prebuild_fixture_execution",
        *FIXTURES, *("report/" + x for x in REPORT_NAMES)},
        "Retained metadata-only read plan differs")
    values, raw_values = {}, {}
    for label, descriptor in allowed.items():
        name = relative(descriptor["path"])
        require(name in manifest["files"]
                and pin3(descriptor) == pin3(manifest["files"][name])
                and name not in ("actual-ledger.json",)
                and (name.endswith(".json") or name.endswith(".json.bin")),
                "Read plan is not an exact metadata member")
        data = committed(c["commit"], prefix + name, descriptor)
        raw_values[label] = data
        values[label] = json.loads(data)
    return manifest, values, raw_values


def authenticate(cfg, original, manifest, values):
    auth = values["authentication"]
    require(pin3(cfg["retained_metadata"]["authentication"])
            == {"git_blob": "59a73cfdf16de7ca04127c1f8749ede1cad9a79b",
                "bytes": 35515, "sha256": "cb10c64a8d65c87a74f1632b70018a569304104fb4e9c58605d45b44ae7da615"},
            "Wrong original compact authentication")
    require(auth["source_commit"] == ORIGINAL_SOURCE and auth["run_id"] == ORIGINAL_RUN
            and auth["job_id"] == ORIGINAL_JOB and auth["run_attempt"] == 1
            and auth["whole_original_workflow_conclusion"] == "failure"
            and auth["status"] == "PASS_NATIVE4_BYTES_LEDGER_AND_INHERITED191_METADATA_CATALOG_PENDING"
            and auth["canonical_status"] == auth["four_first_official_replays"]
                == auth["four_exact_endpoint_audits"] == "passed"
            and auth["actual_hosted_fixture_count"] == 97
            and auth["actual_final_ledger_entries"] == 6643
            and auth["new_canonical_ledger_entry_count"] == 4
            and auth["all_original6639_entries_preserved"] is True
            and auth["counts"]["new_ledger_entries"] == 6643,
            "Original native scope or truthful failure boundary differs")
    require(auth["counts"]["foundation_objects"] == 191
            and auth["counts"]["object_union"] == 195
            and auth["counts"]["output_union"] == 1365
            and auth["counts"]["new_selected_outputs"] == 28
            and auth["catalog_completion_pending"] is True
            and auth["catalog_success_claimed"] is False
            and auth["publication_success_claimed"] is False,
            "Native custody counts or pending catalog boundary differs")
    require(auth["prior191_object_and_resource_records_preserved_exactly"] is True
            and auth["prior3_original_cost_records_preserved_exactly"] is True
            and auth["historical_failed_source_costs_kept_separate"] is True
            and type(auth["foundation_object_keys_recomputed"]) is int
            and auth["foundation_object_keys_recomputed"] == 0
            and type(auth["diagnostic_objects_adopted"]) is int
            and auth["diagnostic_objects_adopted"] == 0,
            "Original foundation/cost provenance differs")
    require(pin3(auth["actual_saved_ledger"]) ==
            {"git_blob": "2f46118f1365a8dc8927f7f7a6b55d887f9a2413", "bytes": 740755,
             "sha256": "8e2860b37cef64b82f9273b0da9bf8cea39047029d95328bf1dc750e943069f4"},
            "Actual saved ledger metadata differs")
    selected = {m for p in original["projects"].values() for m in p["modules"]}
    require(len(selected) == 4 and set(auth["actual_selected_keys"]) == selected,
            "Exact original selected union differs")
    verification = values["report/verification.json"]
    require(verification["source_commit"] == ORIGINAL_SOURCE
            and verification["base"] == original["comparison_base_commit"]
            and verification["status"] == "passed" and verification["errors"] == []
            and set(verification["requested_build_modules"]) == selected
            and set(verification["requested_audit_projects"]) == set(original["projects"]),
            "Original verifier receipt identity differs")
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        require(verification["phases"][phase]["status"] == "passed"
                and not verification["phases"][phase].get("errors", []),
                "Original canonical phase did not pass")
    replay = verification["phases"]["kernel_replay"]
    require(replay["module_count"] == replay["requested_replay_count"] == 4
            and replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
            and replay["accepted_module_keys"] == auth["actual_selected_keys"],
            "Original first-replay coverage differs")
    require(verification["phases"]["build"]["selected_module_count"] == 4
            and verification["phases"]["build"]["returncode"] == 0
            and verification["phases"]["axioms"]["endpoint_entries_checked"] == 4,
            "Original build or endpoint coverage differs")
    require(set(verification["endpoint_audits"]) == set(original["projects"]),
            "Original endpoint project union differs")
    endpoints = []
    for project, spec in original["projects"].items():
        audit = verification["endpoint_audits"][project]
        require(set(audit["requested"]) == set(audit["observed_axioms"]) == set(spec["endpoints"])
                and all(set(x) <= set(original["allowed_axioms"])
                        for x in audit["observed_axioms"].values()),
                "Original exact endpoint/axiom receipt differs")
        endpoints.extend(audit["requested"])
    require(len(endpoints) == len(set(endpoints)) == 4, "Four exact endpoints are required")
    source_hashes = {name.removeprefix("lean/").removesuffix(".lean").replace("/", "."): p["sha256"]
                     for name, p in original["source_files"].items()}
    require({m: verification["source_modules_sha256"][m] for m in selected} == source_hashes,
            "Original selected source hashes differ")
    parser = values["parser"]
    require(parser["source_commit"] == ORIGINAL_SOURCE and parser["status"] == "passed"
            and parser["returncode"] == 0 and parser["selected_sources_parsed"] == 4
            and parser["registry_records_checked"] == parser["endpoint_count"] == 4
            and parser["required_closure_count"] == 54
            and parser["prior191_sources_reparsed"] == 0
            and parser["selected_source_sha256"] == source_hashes,
            "Retained original current-source parser receipt differs")
    require(pin3(cfg["retained_metadata"]["parser"]) == pin3(auth["hosted_checks"]["parser"]),
            "Original parser byte binding differs")
    for name, count in FIXTURES.items():
        item = values[name]
        require(item["status"] == "passed" and item["tests_run"] == count
                and item["errors"] == 0 and item["failures"] == 0,
                "Original fixture group did not pass its exact count")
        require(pin3(cfg["retained_metadata"][name]) == pin3(auth["hosted_checks"]["fixtures"][name]),
                "Original fixture byte identity differs")
        if name != "w20-prebuild-fixtures":
            require(item["source_commit"] == ORIGINAL_SOURCE
                    and item["inputs_sha256"] == cfg["original_inputs"]["sha256"]
                    and item["returncode"] == 0,
                    "Original fixture source/configuration differs")
    execution = values["prebuild_fixture_execution"]
    require(execution["source_commit"] == ORIGINAL_SOURCE
            and execution["inputs_sha256"] == cfg["original_inputs"]["sha256"]
            and execution["status"] == "passed" and execution["returncode"] == 0
            and execution["timed_out"] is False
            and execution["receipt_sha256"] == cfg["retained_metadata"]["w20-prebuild-fixtures"]["sha256"],
            "Original eighteen-fixture execution binding differs")
    resource_receipt = values["report/resource-monitor.json"]
    require(resource_receipt["source_commit"] == ORIGINAL_SOURCE
            and resource_receipt["status"] == "passed"
            and resource_receipt["canonical_returncode"] == 0
            and resource_receipt["violations"] == [],
            "Original resource receipt differs")
    prebuild = values["report/prebuild-verification.json"]
    require(prebuild["source_commit"] == ORIGINAL_SOURCE
            and prebuild["inputs_sha256"] == cfg["original_inputs"]["sha256"]
            and prebuild["status"] == "CANONICAL_RETURNED_ZERO"
            and prebuild["canonical_returncode"] == 0 and prebuild["errors"] == [],
            "Original prebuild/canonical receipt differs")
    require(values["report/source_manifest.json"]["source_commit"] == ORIGINAL_SOURCE
            and values["report/source_manifest.json"]["source_files"] == original["source_files"],
            "Original source manifest differs")
    artifact = values["report/artifact.json"]
    require(artifact["source_commit"] == ORIGINAL_SOURCE
            and artifact["run_id"] == ORIGINAL_RUN and artifact["run_attempt"] == 1,
            "Original accepted artifact provenance differs")
    current, all_costs = values["current_resources"], values["resources"]
    require(set(current) == selected and len(all_costs) == 195
            and set(all_costs) == selected | set(original["expected_existing191_sha256"]),
            "Original cost dictionary scope differs")
    for module in selected:
        require(all_costs[module] == current[module]
                and current[module]["actual_object_key"] == auth["actual_selected_keys"][module]
                and all(current[module][k] == v for k, v in auth["current_selected_resource_records"][module].items())
                and current[module]["canonical_replayed"] is True
                and current[module]["failed_source_costs_included"] is False
                and current[module]["no_historical_cost_reset"] is True,
                "Original complete same-object cost record differs")
    for name in REPORT_NAMES:
        key = "evidence/raw/p196-algorithm/p196-algorithm/" + OUTPUT_REPORT + "/" + name
        require(pin3(cfg["retained_metadata"]["report/" + name]) == pin3(auth["raw_receipt_pins"][key]),
                "Report JSON is not the exact original retained byte file")
    return verification


def render_one(text, receipt):
    """New deterministic Markdown rendering; no original post-report bytes are claimed."""
    out = Path(OUTPUT_REPORT)
    start,end="<!-- w20-terminal16-leaf4:start -->","<!-- w20-terminal16-leaf4:end -->"
    report_prefix=out.relative_to("reports").as_posix()
    require(len(re.findall(r"^(?:Status:|UNCOMPILED:)",text,flags=re.M))==1,
            "Report must retain one canonical status line")
    text=re.sub(r"^(?:Status:|UNCOMPILED:).*$",
        "Status: LEAN-VERIFIED for the registered endpoints and their stated hypotheses.",
        text,count=1,flags=re.M)
    text=re.sub(r"^# Source-only:\s*","# ",text,count=1,flags=re.I)
    require(start not in text and end not in text,"Unexpected earlier fixed4 report block")
    block=(start+"\n\n## Changed-only canonical verification\n\nVerification: source "
        +receipt["source_commit"]+" against the original accepted34 publication "+receipt["base"]
        +" passed the unchanged verifier for4 new modules,4 groups and4 endpoints. "
        "All4 received first official replay after one dependency-ordered prebuild with complete compiler output and preservation of three authenticated unreplayed objects. "
         "All191 genuine foundation objects and154 prior selected keys remained unchanged, "
        "with zero new foundation compiler/checker invocations. "
         "The original6,639-entry saved ledger was preserved and4 official keys were added. "
        "The seven documented peer ledger absences retain their original receipt-authenticated object provenance. "
        "The three reused objects retain their exact original3.3937175419999903,4.477362075999963 and62.65686593600003 compile seconds in their separate same-object cumulative budgets. The completed2.2889518339999313 TwoFive failure and earlier1200.150590535 HighTail timeout remain separate failed-source histories without transfer to the repaired source or its retained peers. Historical object-bound costs and unknown earlier-cost qualifications remain explicit. "
        "The original4 source packet and its one reviewed TwoFive proof-only successor remain explicit. The current bounded lexical runner checked the exact4 current source versions; the authenticated191 import graph was reused without reparsing it. "
        "The new modules satisfy the unchanged6GiB/1200-second resource contract. "
        "No cap witness or P196 resolution is asserted.\n\n"
        "[Canonical receipt]("+report_prefix+"/verification.json) | "
        "[Source manifest]("+report_prefix+"/source_manifest.json) | "
        "[Object and resource binding]("+report_prefix+"/cache-binding.json)\n\n"+end+"\n")
    return (text.rstrip()+"\n\n"+block).encode("utf-8")

def restore_and_render(original, verification, raw_values):
    output = Path(OUTPUT_REPORT)
    if output.exists():
        require(output.is_dir() and not output.is_symlink(), "Unsafe existing report directory")
        require({p.name for p in output.iterdir()} <= set(REPORT_NAMES),
                "Unexpected current output-report member")
    restored, rendered = {}, {}
    for name in REPORT_NAMES:
        destination = OUTPUT_REPORT + "/" + name
        data = raw_values["report/" + name]
        before = regular(destination, missing=True)
        require(before is None or before == data, "Existing report JSON is not the retained original")
        replace_exact(destination, data, before)
        restored[destination] = pin(data)
    for destination, expected in original["reports"].items():
        before = checked(regular(destination), expected)
        text = before.decode("utf-8")
        require("\r" not in text, "Unexpected Markdown newline encoding")
        after = render_one(text, verification)
        replace_exact(destination, after, before)
        rendered[destination] = {
            "input": pin(before), "output": pin(after),
            "kind": "NEW_DETERMINISTIC_CATALOG_COMPLETION_RENDER",
            "original_post_report_bytes_retained": False}
    return restored, rendered


def publication_allowlist(original):
    return set(AUDIT_OUTPUTS) | set(CATALOG_OUTPUTS) | set(original["reports"]) | {
        OUTPUT_REPORT + "/" + name for name in REPORT_NAMES} | {COMPLETION_REPORT}


def boundary(original, source, restored, rendered, allowed):
    require(git("rev-parse", "HEAD").stdout.decode().strip() == source,
            "Current source changed before scoped publication")
    for name in original["protected_tools"]:
        require(leaf(source, name) == leaf(ORIGINAL_SOURCE, name),
                "Protected committed tool changed")
        expected = leaf(source, name)
        actual = regular(name, missing=True)
        require((actual is None and expected is None) or
                (actual is not None and expected is not None
                 and pin(actual)["git_blob"] == expected["git_blob"]),
                "Protected tool working bytes changed")
    for name, expected in {**original["source_files"], **original["registry_files"]}.items():
        checked(regular(name), expected)
    for name, expected in restored.items():
        checked(regular(name), expected)
    for name, expected in rendered.items():
        checked(regular(name), expected["output"])
    changed = set(git("diff", "--name-only", "HEAD").stdout.decode().splitlines())
    untracked = set(git("ls-files", "--others", "--exclude-standard").stdout.decode().splitlines())
    require(changed | untracked <= allowed, "Unexpected metadata-completion working path")
    require(not Path("lean/.lake").exists() and not Path("lean/.lake").is_symlink(),
            "A forbidden live native cache appeared")


def interrupted(signum, frame):
    raise InterruptedError("Completion interrupted by signal " + str(signum))


def stop_child(process):
    if process.poll() is None:
        try:
            os.killpg(process.pid, signal.SIGTERM)
        except ProcessLookupError:
            pass
        try:
            process.wait(timeout=10)
        except subprocess.TimeoutExpired:
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            process.wait()


def metadata_command(number, argv, directory, overall_started):
    global CURRENT_CHILD
    remaining = TOTAL_SECONDS - (time.monotonic() - overall_started)
    require(remaining > 0, "Total completion wall bound exhausted")
    stdout = directory / ("command-%02d.stdout.log" % number)
    stderr = directory / ("command-%02d.stderr.log" % number)
    began = time.monotonic()
    # These overrides apply only to the original metadata command and its Git
    # children. They preserve the exact argv, source, limits and every check.
    child_environment = dict(os.environ)
    require(not any(key == "GIT_CONFIG_COUNT" or key == "GIT_CONFIG_PARAMETERS"
                    or key.startswith("GIT_CONFIG_KEY_")
                    or key.startswith("GIT_CONFIG_VALUE_")
                    for key in child_environment),
            "Unexpected inherited command-scoped Git configuration")
    child_environment["GIT_CONFIG_COUNT"] = str(len(METADATA_GIT_POLICY))
    for index, (key, value) in enumerate(METADATA_GIT_POLICY.items()):
        child_environment["GIT_CONFIG_KEY_%d" % index] = key
        child_environment["GIT_CONFIG_VALUE_%d" % index] = value
    trace = directory / ("command-%02d.git-trace2.jsonl" % number)
    with trace.open("xb"):
        pass
    child_environment["GIT_TRACE2_EVENT"] = str(trace)
    timed_out, was_interrupted, interruption = False, False, None
    process, code = None, None
    with stdout.open("xb") as out, stderr.open("xb") as err:
        try:
            process = subprocess.Popen(list(argv), stdout=out, stderr=err,
                                       start_new_session=True, env=child_environment)
            CURRENT_CHILD = process
            code = process.wait(timeout=min(COMMAND_SECONDS, remaining))
        except subprocess.TimeoutExpired:
            timed_out = True
            stop_child(process)
            code = process.returncode
        except BaseException as error:
            was_interrupted, interruption = True, repr(error)
            if process is not None:
                stop_child(process)
                code = process.returncode
        finally:
            CURRENT_CHILD = None
    result = {"index": number, "argv": list(argv), "returncode": code,
              "timed_out": timed_out, "interrupted": was_interrupted,
              "interruption": interruption, "elapsed_seconds": time.monotonic() - began,
              "wall_limit_seconds": min(COMMAND_SECONDS, remaining),
              "memory_limit_bytes": MEMORY, "full_capture": True,
              "process_local_git_policy": dict(METADATA_GIT_POLICY),
              "repository_git_configuration_modified": False,
              "git_trace2": dict(pin(trace.read_bytes()), path=trace.name),
              "stdout": dict(pin(stdout.read_bytes()), path=stdout.name),
              "stderr": dict(pin(stderr.read_bytes()), path=stderr.name)}
    record(directory, "command-%02d.json" % number, result)
    print("METADATA_COMMAND", number, "returncode", code, "timeout", timed_out, flush=True)
    return result


def backup_outputs(directory, allowed):
    backup = directory / "outputs"
    backup.mkdir()
    rows, total = {}, 0
    for name in sorted(allowed):
        data = regular(name, missing=True, limit=64 * 1024 * 1024)
        if data is None:
            continue
        total += len(data)
        require(total <= 512 * 1024 * 1024, "Confined generated-output backup exceeds bound")
        destination = backup / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        with destination.open("xb") as stream:
            stream.write(data)
        rows[name] = pin(data)
    return {"files": rows, "bytes": total, "only_publication_allowlist": True}


def lease(source):
    remote = git("ls-remote", "origin", "refs/heads/" + BRANCH).stdout.decode().split()
    require(remote == [source, "refs/heads/" + BRANCH],
            "Owned completion ref advanced; publication is stopped")


def publish(source, allowed, directory, publication, message, expected_outputs):
    lease(source)
    publication.update(source_lease=source, branch=BRANCH, status="PREPARING_SCOPED_COMMIT")
    record(directory, "publication-started.json", publication)
    operations = [
        ("config", "user.name", "github-actions[bot]"),
        ("config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com"),
        ("add", "--", *sorted(allowed))]
    for number, args in enumerate(operations, 1):
        result = git(*args, ok=False)
        record(directory, "publication-operation-%02d.json" % number,
               {"argv": ["git", *args], "returncode": result.returncode,
                "stdout_base64": base64.b64encode(result.stdout).decode(),
                "stderr_base64": base64.b64encode(result.stderr).decode()})
        require(result.returncode == 0, "Publication preparation failed")
    staged = set(git("diff", "--cached", "--name-only").stdout.decode().splitlines())
    require(COMPLETION_REPORT in staged and staged <= allowed, "Unexpected publication staging")
    publication["staged_paths"] = sorted(staged)
    for name, expected in expected_outputs.items():
        require(pin(regular(name, limit=64 * 1024 * 1024)) == expected,
                "A checked publication output changed after catalog verification")
    lease(source)
    commit = git("commit", "--file", str(message), ok=False)
    record(directory, "publication-commit.json",
           {"returncode": commit.returncode,
            "stdout_base64": base64.b64encode(commit.stdout).decode(),
            "stderr_base64": base64.b64encode(commit.stderr).decode()})
    require(commit.returncode == 0, "Scoped publication commit failed")
    head = git("rev-parse", "HEAD").stdout.decode().strip()
    require(git("rev-parse", "HEAD^").stdout.decode().strip() == source,
            "Publication commit has an unexpected parent")
    delta = set(git("diff", "--name-only", source, head).stdout.decode().splitlines())
    require(COMPLETION_REPORT in delta and delta <= allowed,
            "Committed publication escaped its allowlist")
    for name, expected in expected_outputs.items():
        require(leaf(head, name)["git_blob"] == expected["git_blob"],
                "Committed checked output identity differs")
    message_raw = message.read_bytes()
    require(git("show", "-s", "--format=%B", head).stdout.rstrip(b"\n")
            == message_raw.rstrip(b"\n"),
            "Permanent commit-message receipt bytes differ")
    lease(source)
    publication.update(commit=head, status="PUSH_ATTEMPT_PENDING_READBACK")
    record(directory, "publication-push-started.json", publication)
    pushed = git("push", "origin", "HEAD:refs/heads/" + BRANCH, ok=False)
    record(directory, "publication-push.json",
           {"returncode": pushed.returncode,
            "stdout_base64": base64.b64encode(pushed.stdout).decode(),
            "stderr_base64": base64.b64encode(pushed.stderr).decode()})
    require(pushed.returncode == 0, "Ordinary fast-forward publication failed")
    readback = git("ls-remote", "origin", "refs/heads/" + BRANCH).stdout.decode().split()
    require(readback == [head, "refs/heads/" + BRANCH], "Publication ref readback differs")
    publication.update(status="SCOPED_PUBLICATION_PUSHED_REF_READBACK_EXACT",
                       ref_readback=head, ordinary_fast_forward=True,
                       original_source_identity_rewritten=False)
    record(directory, "PUBLICATION.json", publication)


def completion_plan(cfg, source, restored, rendered):
    return {
        "schema": "p196-fresh4-catalog-completion-source-plan-v1",
        "status": "AUTHENTICATED_ORIGINAL_NATIVE4_METADATA_COMPLETION_PENDING",
        "completion_source_commit": source,
        "completion_run_id": int(os.environ["GITHUB_RUN_ID"]),
        "completion_run_attempt": 1,
        "completion_workflow": WORKFLOW,
        "original_source_commit": ORIGINAL_SOURCE,
        "original_run_id": ORIGINAL_RUN, "original_job_id": ORIGINAL_JOB,
        "whole_original_workflow_conclusion": "failure",
        "original_failed_stage": "Regenerate current catalogs and audit exact retained evidence",
        "original_canonical_status": "passed",
        "original_first_official_replays": 4, "original_exact_endpoint_audits": 4,
        "original_hosted_fixture_cases": 97,
        "original_object_count": 195, "original_output_metadata_count": 1365,
        "original_final_ledger_entries": 6643,
        "custody": cfg["custody"], "source_stage": cfg["source_stage"],
        "original_inputs": cfg["original_inputs"],
        "placement": cfg["support"]["PLACEMENT.json"],
        "restored_original_report_jsons": dict(restored),
        "new_deterministic_canonical_markdown": rendered,
        "original_post_report_markdown_bytes_retained": False,
        "metadata_commands": [list(x) for x in COMMANDS],
        "metadata_child_git_policy": dict(METADATA_GIT_POLICY),
        "prior_completion_failure": cfg["prior_completion_failure"],
        "original_discarded_git_errors_reconstructed": False,
        "actual_completion_results": "Exact JSON plus full logs are retained in RUNNER_TEMP and the publication commit message.",
        "plan_is_written_before_all_six_metadata_commands": True,
        "catalog_completion_claimed_by_this_plan": False,
        "native_compiles": 0, "native_replays": 0, "endpoint_audits": 0,
        "fixtures_executed": 0, "original_bounded_source_parser_reexecuted": 0,
        "catalog_internal_source_inventory_behavior_unchanged": True,
        "artifact_acquisitions": 0, "original_container_passes": 0,
        "object_keys_recomputed": 0, "cache_installations": 0,
        "live_ledger_changes": 0, "diagnostic_objects_adopted": 0}


def permanent_message(directory, receipt):
    raw = json_bytes(receipt)
    require(len(raw) <= 32 * 1024 * 1024, "Completion receipt exceeds bounded publication size")
    with (directory / "COMPLETION.json").open("xb") as stream:
        stream.write(raw)
    compressed = gzip.compress(raw, compresslevel=9, mtime=0)
    require(gzip.decompress(compressed) == raw, "Compressed receipt round trip differs")
    with (directory / "COMPLETION.json.gz").open("xb") as stream:
        stream.write(compressed)
    description = {
        "encoding": "gzip-base64", "json": pin(raw), "compressed": pin(compressed),
        "full_six_command_stdout_stderr_included": True,
        "publication_is_proven_by_this_commit_and_its_ref_readback": True}
    encoded = base64.b64encode(compressed).decode("ascii")
    message = (
        "Complete original Fresh4 catalogs without repeating native verification [skip ci]\n\n"
        + "P196-CATALOG-COMPLETION-RECEIPT " + json.dumps(description, sort_keys=True) + "\n"
        + "BEGIN-P196-COMPLETION-GZIP-BASE64\n"
        + "\n".join(encoded[i:i+120] for i in range(0, len(encoded), 120))
        + "\nEND-P196-COMPLETION-GZIP-BASE64\n")
    path = directory / "COMMIT_MESSAGE.txt"
    with path.open("xb") as stream:
        stream.write(message.encode("utf-8"))
    return path, description


def main():
    temporary = Path(os.environ["RUNNER_TEMP"])
    require(temporary.is_absolute() and not temporary.is_symlink()
            and temporary.resolve() == temporary
            and not temporary.is_relative_to(Path.cwd().resolve()),
            "Completion evidence must use the original confined RUNNER_TEMP")
    directory = temporary / EVIDENCE
    directory.mkdir()
    began = time.monotonic()
    results, publication, backup, description = [], {}, None, None
    state = {"schema": "p196-fresh4-catalog-only-execution-v1",
             "status": "STARTED", "real_source_commit": os.environ.get("GITHUB_SHA"),
             "real_run_id": os.environ.get("GITHUB_RUN_ID"),
             "original_source_commit": ORIGINAL_SOURCE, "original_run_id": ORIGINAL_RUN,
             "original_job_id": ORIGINAL_JOB, "whole_original_workflow_conclusion": "failure",
             "metadata_commands_expected": 6, "metadata_commands_completed": 0,
             "native_compiles": 0, "native_replays": 0, "endpoint_audits": 0,
             "fixtures_executed": 0, "original_bounded_source_parser_reexecuted": 0,
             "artifact_acquisitions": 0, "original_container_passes": 0,
             "object_keys_recomputed": 0, "cache_installations": 0,
             "live_ledger_changes": 0, "diagnostic_objects_adopted": 0}
    record(directory, "STARTED.json", state)
    for signum in (signal.SIGTERM, signal.SIGINT):
        signal.signal(signum, interrupted)
    code = 1
    allowed = None
    try:
        cfg, original, source = environment()
        state["phase"] = "AUTHENTICATING_RETAINED_NATIVE_METADATA"
        manifest, values, raw_values = custody(cfg, source)
        verification = authenticate(cfg, original, manifest, values)
        record(directory, "AUTHENTICATED_ORIGINAL.json", {
            "status": "ORIGINAL_NATIVE4_METADATA_AUTHENTICATED",
            "original_authentication": cfg["retained_metadata"]["authentication"],
            "custody": cfg["custody"], "original_source_commit": ORIGINAL_SOURCE,
            "original_run_id": ORIGINAL_RUN, "selected_object_costs": values["current_resources"],
            "original195_resource_dictionary": cfg["retained_metadata"]["resources"],
            "original97_fixtures_and_current4_parser_authenticated": True,
            "no_native_stage_reexecuted": True})
        allowed = publication_allowlist(original)
        restored, rendered = restore_and_render(original, verification, raw_values)
        plan = completion_plan(cfg, source, restored, rendered)
        plan_raw = json_bytes(plan)
        replace_exact(COMPLETION_REPORT, plan_raw, None)
        restored[COMPLETION_REPORT] = pin(plan_raw)
        record(directory, "COMPLETION_SOURCE_PLAN.json", plan)
        state["phase"] = "RUNNING_UNCHANGED_SIX_METADATA_COMMANDS"
        for number, argv in enumerate(COMMANDS, 1):
            result = metadata_command(number, argv, directory, began)
            results.append(result)
            state["metadata_commands_completed"] = len(results)
            require(result["returncode"] == 0 and not result["timed_out"]
                    and not result["interrupted"], "Original metadata suffix command failed")
        boundary(original, source, restored, rendered, allowed)
        require(time.monotonic() - began < TOTAL_SECONDS,
                "Completion exceeded its whole-process wall contract")
        backup = backup_outputs(directory, allowed)
        require(set(backup["files"]) == allowed, "A required checked publication output is absent")
        logs, log_bytes = {}, 0
        for result in results:
            for stream in ("stdout", "stderr", "git_trace2"):
                descriptor = result[stream]
                raw = (directory / descriptor["path"]).read_bytes()
                require(pin(raw) == {k: descriptor[k] for k in ("bytes", "sha256", "git_blob")},
                        "Complete command capture identity changed")
                log_bytes += len(raw)
                require(log_bytes <= MAX_COMMAND_LOGS, "Full metadata logs exceed publication bound")
                logs[descriptor["path"]] = {
                    **pin(raw), "encoding": "base64", "content": base64.b64encode(raw).decode("ascii")}
        receipt = {
            "schema": "p196-fresh4-catalog-completion-results-v1",
            "status": "SIX_UNCHANGED_METADATA_COMMANDS_PASSED_PUBLICATION_PENDING",
            "source_plan": dict(pin(plan_raw), path=COMPLETION_REPORT),
            "completion_source_commit": source,
            "completion_run_id": int(os.environ["GITHUB_RUN_ID"]),
            "completion_run_attempt": 1,
            "original_source_commit": ORIGINAL_SOURCE, "original_run_id": ORIGINAL_RUN,
            "original_job_id": ORIGINAL_JOB, "whole_original_workflow_conclusion": "failure",
            "original_native_status": "passed", "original_hosted_fixtures": 97,
            "custody": cfg["custody"], "metadata_commands": results,
            "metadata_child_git_policy": dict(METADATA_GIT_POLICY),
            "prior_completion_failure": cfg["prior_completion_failure"],
            "original_discarded_git_errors_reconstructed": False,
            "complete_command_logs": logs, "full_command_log_bytes": log_bytes,
            "outputs": backup, "original_selected_object_costs": values["current_resources"],
            "original195_resource_dictionary": cfg["retained_metadata"]["resources"],
            "original_failed_source_cost_histories_remain_immutable": True,
            "new_canonical_markdown_is_a_deterministic_render": True,
            "original_post_report_markdown_bytes_retained": False,
            "metadata_output_allowlist": sorted(allowed),
            "catalog_internal_source_inventory_behavior_unchanged": True,
            "duplicate_work": {k: 0 for k in ("native_compiles", "native_replays", "endpoint_audits",
                "fixtures_executed", "original_bounded_source_parser_reexecuted",
                "artifact_acquisitions", "original_container_passes", "object_keys_recomputed",
                "cache_installations", "live_ledger_changes", "diagnostic_objects_adopted")},
            "elapsed_before_publication_seconds": time.monotonic() - began,
            "limits": cfg["limits"]}
        message, description = permanent_message(directory, receipt)
        state["phase"] = "SCOPED_PUBLICATION"
        publish(source, allowed, directory, publication, message, backup["files"])
        state.update(status="CATALOG_COMPLETION_PASSED_AND_SCOPED_PUBLICATION_READ_BACK",
                     metadata_commands_completed=6, original_native_provenance_preserved=True)
        code = 0
    except BaseException as error:
        state.update(status="CATALOG_COMPLETION_FAILED", error=repr(error))
        with (directory / "failure.traceback.log").open("xb") as stream:
            stream.write(traceback.format_exc().encode("utf-8"))
        if allowed is not None and backup is None:
            try:
                backup = backup_outputs(directory, allowed)
            except BaseException as backup_error:
                state["backup_error"] = repr(backup_error)
    finally:
        if CURRENT_CHILD is not None:
            stop_child(CURRENT_CHILD)
        state.update(returncode=code, elapsed_seconds=time.monotonic() - began,
                     metadata_command_results=results, publication=publication,
                     complete_output_backup=backup, permanent_receipt=description)
        raw = json_bytes(state)
        with (directory / "RESULT.json").open("xb") as stream:
            stream.write(raw)
        print("P196_CATALOG_COMPLETION_RESULT " + json.dumps(pin(raw), sort_keys=True), flush=True)
        print("P196_CATALOG_COMPLETION_RESULT_BASE64 " + base64.b64encode(raw).decode("ascii"), flush=True)
    return code


if __name__ == "__main__":
    raise SystemExit(main())

