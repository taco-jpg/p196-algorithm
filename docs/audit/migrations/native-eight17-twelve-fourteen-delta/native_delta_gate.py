#!/usr/bin/env python3
"""Check exact source correspondence and the genuine changed-module native report."""
import argparse, datetime, hashlib, json, os, re, stat, subprocess, sys
from pathlib import Path

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def identity(raw):
    return {"bytes":len(raw), "sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}

def regular(path):
    path=Path(path)
    for part in (path, *path.parents):
        need(not part.is_symlink(), "Redirected source or runtime path")
    info=path.stat()
    need(stat.S_ISREG(info.st_mode), "Regular file required")
    raw=path.read_bytes()
    need((info.st_ino,info.st_size,info.st_mtime_ns)==
         (path.stat().st_ino,path.stat().st_size,path.stat().st_mtime_ns),
         "Source changed during read")
    return raw, "100755" if info.st_mode & stat.S_IXUSR else "100644"

def git(repo,*args):
    return subprocess.run(["git","-C",str(repo),*args],check=True,
                          stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=180).stdout

def native(name):
    return (name.startswith("lean/") and name!="lean/README.md") or name in {
        "tools/verify.py","tools/lean_source.py","tools/registry_fragments.py"}

def census(repo,commit):
    entries={}
    for row in git(repo,"ls-tree","-r","-z",commit).split(b"\0"):
        if not row: continue
        meta,name=row.split(b"\t",1)
        mode,kind,oid=meta.decode().split()
        name=name.decode()
        if native(name):
            need(kind=="blob" and mode in ("100644","100755"),"Unsupported native entry")
            entries[name]={"mode":mode,"git_blob":oid}
    return entries


BASE_COMMIT = "1008964c6e29da23072429ff23b61a15c5dabeba"
BASE_TREE = "54452feee4fa6fb25aaa94d833c6bd83c5d5982a"
REPOSITORY = "taco-jpg/p196-algorithm"
BRANCH = "maintenance/subject-migration-eight17-twelve-fourteen-delta301"
ACTION = "VERIFY_EXACT_FRESH46_NATIVE_DELTA"
TASK = "p196-final-physical-migration-union-assembly-20261225"
OWNER = {"agent": 301, "task_id": TASK, "fence": 15}
FIRST_COMPONENT = {"bytes": 182970, "sha256": "7c491142bca0a659ec8ae342ac85770be7936c9aacba6f08628edcc879295139", "git_blob": "1e03bed0e959064f9c7ca8411f4b78c428981370"}
TOOLS = {
    "tools/verify.py": {"bytes": 26855, "sha256": "9df271b5403ae2cfe380c41c0556b66d90bc178ce8d15de30c782ce199748ffa", "git_blob": "2febf68e0aa1ccde5729ab4adf01dc56aeb13ef4"},
    "tools/lean_source.py": {"bytes": 2359, "sha256": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764", "git_blob": "e5be91155c1263d12742047dee17bfc1a831b411"},
    "tools/registry_fragments.py": {"bytes": 3107, "sha256": "16f39660d35ed46cf2e6c6fa07bb6038696cf017b7e1e02ef88195987bee6790", "git_blob": "cd0b524a26a276719bf060535b98af0982169029"}
}
RUNTIME_CONTROLS = {
    "prepare_runtime.py": {"bytes": 17593, "sha256": "b5391c06594fe39a38b56d2db21eff0c832265cbc6b8dbd0c2b3866ac1a5008f", "git_blob": "a4016ccc054c2af560b0297f9b0ddb2f45c47c26"},
    "run_phase.py": {"bytes": 15646, "sha256": "f15a65ac32846a44d4f92473b71b5e45df252990376da00ab9462e08ffebe429", "git_blob": "97178672b32b88ac5ccc8b5c1aa600fdd5b7b4a4"}
}
WORKFLOW_PATH = ".github/workflows/subject-migration-eight17-twelve-fourteen-delta.yml"
PRESERVED44_PLAN = {"bytes":86289,"sha256":"3694a60d1cd0f5e968f8910f02ee6ac7b350e820ad3d6a9f0ef6bc0eceaeffd9","git_blob":"8a2cb5311bf129454a69003a96f93e26f9f984c4"}
INTAKE_COMPONENT = {"bytes":31168,"sha256":"52635e3a0d835a10719e74b025193c8d17942d20caaf6074d0b4a6738121aa57","git_blob":"9dba8e2fdb809951978321c2676937e0589ed0bc"}
ADDITIONAL_INPUTS = [{"path":"lean/P196/Orbit196/NongrowthWindows/OuterEleven/EightSeventeen/TwelveSupport.lean","mode":"100644","bytes":50434,"sha256":"feae21a5c190eb43bf476ac48ed09d1e2f5f38fd6072f890c0e1f08ddfcfedf9","git_blob":"a88031b773355e569e987fefc6e47b440b77b698"},{"path":"lean/P196/Orbit196/NongrowthWindows/OuterEleven/EightSeventeen/FourteenSupport.lean","mode":"100644","bytes":44973,"sha256":"81507eefc8dc52a9512fb024e8e11a71296264add0add363b7ddcfcad3947651","git_blob":"dedbebd523aeb760537e7ac125427ee92fde2873"},{"path":"lean/registry.d/orbit196/nongrowth-windows/outer-eleven/eight-seventeen/TwelveSupport.json","mode":"100644","bytes":1337,"sha256":"841cbd7f47387a659f24a2bea34534fd3555564fe03ff5f049d179f883793ca8","git_blob":"bd294e49bac734df19a1983f7c7b7a9f7c5ce83f"},{"path":"lean/registry.d/orbit196/nongrowth-windows/outer-eleven/eight-seventeen/FourteenSupport.json","mode":"100644","bytes":1371,"sha256":"782a12da4deb6d88ff9f2dc8023c92caaa8c04ea8ffad2c195bbcc3dd7e14c46","git_blob":"63808ad57bf57115a42fa6eb3b7f4284fbbc2ff6"}]
EXPECTED_ADDITIONAL_AUDITS = json.loads(r'''[{"path":"reproduction/orbit196/nongrowth-windows/outer-eleven/eight-seventeen/twelve-support/ImportedAudit.lean","mode":"100644","identity":{"bytes":4591,"sha256":"baca84416ef6a73d3382066f153ca093c0489bee664d57aa659604ccc8c4322d","git_blob":"7f942f39c0383fc3292b2deb15013e042dbde59f"},"module":"P196.Orbit196.NongrowthWindows.OuterEleven.EightSeventeen.TwelveSupport","endpoint":"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenTwelveSupport.actual196_0001000_ten_eight_seventeen_twelve_support","command":["lake","env","lean","-j1","-s65536","-DElab.async=false","-DwarningAsError=true","-DautoImplicit=false","$ROOT/reproduction/orbit196/nongrowth-windows/outer-eleven/eight-seventeen/twelve-support/ImportedAudit.lean"],"cwd":"$ROOT/lean","phase":"twelve-full-type-audit","timeout_seconds":270,"step_minutes":5,"anonymous_full_type_check_required":true,"standard_axiom_audit_required":true,"original_flags_preserved":true},{"path":"reproduction/orbit196/nongrowth-windows/outer-eleven/eight-seventeen/fourteen-support/ImportedAudit.lean","mode":"100644","identity":{"bytes":5883,"sha256":"d1ab25e998c6de014aa346b32ab44900d201a9e5f87e8cc4cc4e578311d05b6b","git_blob":"0c1d77b0fddc7e5aef7ae2f4cfe0578688962c68"},"module":"P196.Orbit196.NongrowthWindows.OuterEleven.EightSeventeen.FourteenSupport","endpoint":"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenPlateauSupport.actual196_0001000_ten_eight_seventeen_fourteen_plateau","command":["lake","env","lean","-j1","-s65536","-DElab.async=false","-DwarningAsError=true","-DautoImplicit=false","$ROOT/reproduction/orbit196/nongrowth-windows/outer-eleven/eight-seventeen/fourteen-support/ImportedAudit.lean"],"cwd":"$ROOT/lean","phase":"fourteen-full-type-audit","timeout_seconds":270,"step_minutes":5,"anonymous_full_type_check_required":true,"standard_axiom_audit_required":true,"original_flags_preserved":true}]''')



def parse(raw):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            need(key not in result, "Duplicate JSON field")
            result[key] = value
        return result
    def nonfinite(value):
        raise RuntimeError("Non-finite JSON number")
    return json.loads(raw, object_pairs_hook=unique, parse_constant=nonfinite)


def bound(control, name, pin):
    need(isinstance(pin, dict) and set(pin) == {"bytes", "sha256", "git_blob"},
         "Complete original identity is unbound: " + name)
    raw, _ = regular(control / name)
    need(identity(raw) == pin, "Bound original differs: " + name)
    return raw


def timestamp(value):
    need(isinstance(value, str) and value.endswith("Z"), "UTC authorization time required")
    return datetime.datetime.fromisoformat(value[:-1] + "+00:00")


def write_original(path, value):
    with path.open("x", encoding="utf-8") as stream:
        json.dump(value, stream, sort_keys=True, indent=2)
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())


def validate_plan(plan, preserved44):
    need(plan["schema"] == "p196.eight17-native.plan.v1" and plan["action"] == ACTION
         and plan["repository"] == REPOSITORY and plan["owner"] == OWNER,
         "Wrong exact source plan")
    need(plan["comparison_base"]["commit"] == BASE_COMMIT
         and plan["comparison_base"]["tree"] == BASE_TREE
         and plan["workflow_path"] == WORKFLOW_PATH
         and plan["controller_branch"] == BRANCH, "Comparison or workflow scope differs")
    need(plan["source_components"][0]["identity"] == FIRST_COMPONENT
         and len(plan["source_components"]) == 4, "Exact first component is missing")
    need(plan["base_counts"] == {"modules": 7203, "mathematical_inputs": 7855,
         "projects": 648, "endpoints": 13109}, "Frozen base counts differ")
    need(plan["budgets"] == {"job_minutes": 220, "elan_seconds": 90,
         "runtime_seconds": 1140, "source_before_seconds": 270,
         "canonical_seconds": 8400, "source_after_seconds": 270,
         "step_canonical_minutes": 145, "artifact_minutes": 5,
         "full_type_audit_seconds": 270, "step_full_type_audit_minutes": 5}, "Native budgets differ")
    need(plan["canonical_command"] == ["python", "-B", "tools/verify.py", "--changed",
         BASE_COMMIT, "--report-json", "$EVIDENCE/delta-verification.json"],
         "Canonical command differs")
    need(plan["runtime"] == {"toolchain": "leanprover/lean4:v4.19.0",
         "lean_commit": "6caaee842e9495688c1567e78c0e68dbb96942aa",
         "checker_commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f",
         "threads": 1, "replay_jobs": 1, "replay_batch_size": 1,
         "replay_chunk_size": 1, "restored_cache": False,
         "restored_replay_ledger": False}, "Fresh official runtime policy differs")
    need(plan["allowed_axioms"] == ["Classical.choice", "Quot.sound", "propext"],
         "Standard axiom policy differs")
    changes = plan["changes"]
    names = [row["path"] for row in changes]
    need(len(changes) == 50 and len(set(names)) == len(names),
         "Exact bounded new input population required")
    for row in changes:
        name = row["path"]
        need(isinstance(name, str) and name and not name.startswith("/")
             and all(part not in ("", ".", "..") for part in name.split("/"))
             and "\\" not in name and "\0" not in name, "Unsafe input path")
        need(row["mode"] == "100644" and isinstance(row["bytes"], int)
             and 0 < row["bytes"] <= 1000000
             and re.fullmatch(r"[0-9a-f]{40}", row["git_blob"])
             and re.fullmatch(r"[0-9a-f]{64}", row["sha256"]), "Invalid new input identity")
        need((name.startswith("lean/P196/") and name.endswith(".lean"))
             or (name.startswith("lean/registry.d/") and name.endswith(".json")),
             "New input is outside the approved mathematical families")
    modules = sorted(name[len("lean/"):-5].replace("/", ".")
                     for name in names if name.endswith(".lean"))
    need(modules == plan["modules"] and len(modules) == 46,
         "Exact new module population differs")
    projects = plan["projects"]
    need(len(projects) == 4 and set(names) - {
         "lean/" + module.replace(".", "/") + ".lean" for module in modules}
         == {row["path"] for row in projects.values()}, "Exact new registry scope differs")
    endpoint_count = 0
    registered = []
    for project, row in projects.items():
        entry = row["contract"]
        need(isinstance(project, str) and project and isinstance(entry, dict),
             "Invalid project contract")
        need(set(entry["modules"]) <= set(modules)
             and set(entry["roots"]) <= set(entry["modules"])
             and entry["modules"], "Project module scope differs")
        need(isinstance(entry["endpoints"], list) and entry["endpoints"]
             and len(set(entry["endpoints"])) == len(entry["endpoints"])
             and all(isinstance(x, str) and x for x in entry["endpoints"]),
             "Explicit distinct endpoint list required")
        need(set(entry["endpoint_modules"]) == set(entry["endpoints"])
             and set(entry["endpoint_modules"].values()) <= set(entry["modules"]),
             "Explicit endpoint module coverage differs")
        endpoint_count += len(entry["endpoints"])
        registered.extend(entry["modules"])
    need(len(registered) == len(set(registered)) and set(registered) == set(modules)
         and endpoint_count == 143, "New module ownership or endpoint population differs")
    delta = {"modules": len(modules), "mathematical_inputs": len(changes),
             "projects": len(projects), "endpoints": endpoint_count}
    need(plan["delta_counts"] == delta and plan["source_counts"] == {
         key: plan["base_counts"][key] + delta[key] for key in delta},
         "Source count arithmetic differs")
    need(len(plan["suppliers"]) == 5 and
         len({row["module"] for row in plan["suppliers"]}) == 5,
         "The five unchanged suppliers are required")
    need({row["path"]: {key: row[key] for key in ("bytes", "sha256", "git_blob")}
          for row in plan["protected_tools"]} == TOOLS, "Canonical verification source differs")
    graph = plan["dependency_graph"]
    need(set(graph["imports"]) == set(modules) | {row["module"] for row in plan["suppliers"]}
         and graph["missing_imports"] == [] and graph["cycles"] == [],
         "Closed source import graph required")
    need(set(graph["topological_order"]) == set(graph["imports"])
         and len(graph["topological_order"]) == len(graph["imports"]),
         "Exact source topology required")
    position = {module: index for index, module in enumerate(graph["topological_order"])}
    for module, dependencies in graph["imports"].items():
        for dependency in dependencies:
            need(dependency == "Std" or (dependency in position
                 and position[dependency] < position[module]), "Import closure or order differs")
    need(len(plan["source_components"]) == 4 and plan["source_components"][1]["identity"] ==
         {"bytes": 323605, "sha256": "ce12485a99bfc707ef60c548fdc5055118652b2812b24e011afab63548e827da",
          "git_blob": "eed553f99f15ffa467f1d64a0602e95b06e994f0"},
         "Separately reviewed local component is required")
    local_audit = plan["full_type_audit"]
    audit_path = "reproduction/digit-carry/carry-profiles/mirrored-seventeen-nine-incoming/ImportedAudit.lean"
    need(local_audit["path"] == audit_path and local_audit["mode"] == "100644"
         and local_audit["identity"] == {"bytes": 3622,
             "sha256": "b3516acc29bb14aeea14c2566af2eab19f26fbc7e3037502f30a335aa644b798",
             "git_blob": "4788923898e26d131e631844cb5717aeb750710a"}
         and local_audit["endpoint"] ==
             "P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming.physical_mirrored_seventeen_nine_incoming"
         and local_audit["command"] == ["lake", "env", "lean", "$ROOT/" + audit_path]
         and local_audit["cwd"] == "$ROOT/lean"
         and local_audit["phase"] == "local-full-type-audit"
         and local_audit["timeout_seconds"] == 270 and local_audit["step_minutes"] == 5
         and local_audit["anonymous_full_type_check_required"] is True
         and local_audit["standard_axiom_audit_required"] is True,
         "Exact local full-type reproduction audit differs")
    need(len(plan["non_native_evidence"]) == 11
         and len({row["path"] for row in plan["non_native_evidence"]}) == 11
         and audit_path in {row["path"] for row in plan["non_native_evidence"]},
         "Complete bound nonnative companion set required")
    for row in plan["non_native_evidence"]:
        name = row["path"]
        need(isinstance(name, str) and not name.startswith("/") and "\\" not in name
             and all(part not in ("", ".", "..") for part in name.split("/"))
             and row["mode"] == "100644" and 0 < row["bytes"] <= 1000000,
             "Unsafe bound companion source")
    need(plan["preserved_44_plan"] == PRESERVED44_PLAN
         and preserved44["action"] == "VERIFY_EXACT_NEW_NATIVE_DELTA"
         and preserved44["delta_counts"] == {"modules": 44, "mathematical_inputs": 46,
             "projects": 2, "endpoints": 141}, "Original44 plan is not the exact preserved subject")
    need(plan["source_components"][:3] == preserved44["source_components"]
         and plan["source_components"][3]["identity"] == INTAKE_COMPONENT,
         "Original44 source subjects or new intake subject differ")
    need(changes[:46] == preserved44["changes"] and changes[46:] == ADDITIONAL_INPUTS,
         "Original44 input tuples changed or the two-module intake differs")
    need(all(projects.get(name) == row for name, row in preserved44["projects"].items())
         and plan["suppliers"] == preserved44["suppliers"]
         and plan["protected_tools"] == preserved44["protected_tools"]
         and local_audit == preserved44["full_type_audit"],
         "Original44 projects, suppliers, tools or local audit changed")
    need(plan["additional_full_type_audits"] == EXPECTED_ADDITIONAL_AUDITS,
         "Exact two additional full-type audits differ")
    additional_rows = [{"path": item["path"], "mode": item["mode"], **item["identity"]}
                       for item in EXPECTED_ADDITIONAL_AUDITS]
    need(plan["non_native_evidence"][:9] == preserved44["non_native_evidence"]
         and plan["non_native_evidence"][9:] == additional_rows,
         "Preserved companions or additional literal audit bodies differ")
    old_graph = preserved44["dependency_graph"]
    need(all(graph["imports"].get(name) == deps for name, deps in old_graph["imports"].items())
         and graph["topological_order"][:len(old_graph["topological_order"])] ==
             old_graph["topological_order"]
         and graph["imports"]["P196.Orbit196.NongrowthWindows.OuterEleven.EightSeventeen.TwelveSupport"] ==
             ["P196.Orbit196.NongrowthWindows.OuterEleven.EightSeventeen.QOneTwoSupport"]
         and graph["imports"]["P196.Orbit196.NongrowthWindows.OuterEleven.EightSeventeen.FourteenSupport"] ==
             ["P196.Orbit196.NongrowthWindows.OuterEleven.EightSeventeen.TwelveSupport"],
         "Original44 dependency graph or the exact Twelve-to-Fourteen chain differs")
    need(plan["composition"]["first_extension"] == preserved44["composition"]["first_extension"]
         and plan["composition"]["baseline"]["source_commit"] ==
             "0103aef8bfa7f5d153a4650076caad8e4dd0421c"
         and plan["composition"]["baseline"]["source_tree"] ==
             "1f39516095db96fee495babb636c531a8635f6f2"
         and plan["composition"]["baseline"]["expected_modules"] == 7202
         and all(plan["composition"]["baseline"][key] is None
                 for key in ("run_id", "acceptance", "report", "archive")),
         "Historical first delta or unbound successful full-base requirement differs")
    return plan


def admission(control, binding, binding_raw):
    need(binding["schema"] == "p196.eight17-native.binding.v1"
         and binding["action"] == ACTION and binding["owner"] == OWNER,
         "Native INPUT is unbound or outside the authorized task")
    need(binding["base"] == {"commit": BASE_COMMIT, "tree": BASE_TREE},
         "Ordered composition base differs")
    candidate = binding["candidate"]
    need(isinstance(candidate, dict) and set(candidate) == {"commit", "tree"}
         and all(isinstance(candidate[key], str) and
                 re.fullmatch(r"[0-9a-f]{40}", candidate[key]) for key in candidate),
         "Actual candidate remains unbound")
    need(binding["controller"] == {"repository": REPOSITORY, "branch": BRANCH}
         and os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
         and os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH
         and os.environ.get("GITHUB_RUN_ATTEMPT") == "1"
         and re.fullmatch(r"[0-9a-f]{40}", os.environ.get("GITHUB_SHA", "")),
         "Actual provider execution identity differs")
    need(isinstance(binding["execution_slot"], str) and
         re.fullmatch(r"[A-Za-z0-9_.-]{1,96}", binding["execution_slot"]),
         "Fresh execution slot remains unbound")
    controls = binding["control_files"]
    need(set(controls) == {"prepare_runtime.py", "run_phase.py", "plan.json",
         "workflow.template.yml", "source-correspondence.json",
         "accepted44-plan.original.json"}, "Control universe differs")
    need(all(controls[name] == pin for name, pin in RUNTIME_CONTROLS.items()),
         "Reviewed runtime primitives differ")
    for name, pin in controls.items():
        bound(control, name, pin)
    need(identity(regular(__file__)[0]) == binding["guard"], "Guard source differs")
    need(controls["accepted44-plan.original.json"] == PRESERVED44_PLAN,
         "Preserved original44 plan identity differs")
    preserved44 = parse(bound(control, "accepted44-plan.original.json", PRESERVED44_PLAN))
    plan = validate_plan(parse(bound(control, "plan.json", controls["plan.json"])), preserved44)
    need(candidate == plan["candidate_source"], "Actual source candidate differs from reviewed plan")
    need(controls["source-correspondence.json"] == plan["source_correspondence"],
         "Base-source correspondence differs")
    components = binding["component_source_reviews"]
    need(isinstance(components, list) and len(components) == len(plan["source_components"]),
         "Independent component source review remains unbound")
    for index, (component, selected) in enumerate(zip(plan["source_components"], components)):
        need(selected["source_component"] == component["identity"],
             "Component review subject differs")
        review_raw = bound(control, "component-review-%02d.json" % index, selected["review"])
        need(isinstance(parse(review_raw), dict), "Complete original component review required")
    subject = {"guard": binding["guard"], "control_files": controls,
               "source_components": [x["identity"] for x in plan["source_components"]],
               "component_source_reviews": components, "action": ACTION}
    source_review = parse(bound(control, "source-review.json", binding["source_review"]))
    need(source_review["schema"] == "p196.eight17-native.source-review.v1"
         and source_review["status"] == "APPROVED_SOURCE_ONLY"
         and source_review["reviewer_agent"] == 301
         and source_review["subject"] == subject, "Independent Root source review differs")
    authority = parse(bound(control, "authority.json", binding["authority"]))
    lease_raw = bound(control, "lease-proof.json", binding["lease_proof"])
    need(isinstance(parse(lease_raw), dict), "Complete genuine lease proof required")
    need(authority["schema"] == "p196.eight17-native.execution-authorization.v1"
         and authority["executor"] == OWNER and authority["repository"] == REPOSITORY
         and authority["action"] == ACTION and authority["candidate"] == candidate
         and authority["guard"] == binding["guard"]
         and authority["plan"] == controls["plan.json"]
         and authority["lease_proof"] == binding["lease_proof"]
         and authority["execution_slot"] == binding["execution_slot"],
         "Genuine finite execution authorization differs")
    issued = timestamp(authority["issued_at"])
    expires = timestamp(authority["execution_expires_at"])
    now = datetime.datetime.now(datetime.timezone.utc)
    need(issued <= now < expires and 0 < (expires - issued).total_seconds() <= 14400,
         "Finite execution authorization is absent or expired")
    input_subject = {key: binding[key] for key in (
         "action", "owner", "candidate", "base", "controller", "execution_slot",
         "guard", "control_files", "source_review", "component_source_reviews",
         "authority", "lease_proof")}
    input_review = parse(bound(control, "input-review.json", binding["input_review"]))
    need(input_review["schema"] == "p196.eight17-native.input-review.v1"
         and input_review["status"] == "APPROVED_EXACT_NATIVE_DELTA_INPUT"
         and input_review["reviewer_agent"] == 301
         and input_review["subject"] == input_subject, "Independent exact INPUT review differs")
    template = bound(control, "workflow.template.yml", controls["workflow.template.yml"]).decode("utf-8")
    replacements = {
         "P196_CANDIDATE_COMMIT: null": "P196_CANDIDATE_COMMIT: " + candidate["commit"],
         "P196_CANDIDATE_TREE: null": "P196_CANDIDATE_TREE: " + candidate["tree"],
         "P196_BINDING_SHA256: null": "P196_BINDING_SHA256: " + identity(binding_raw)["sha256"]}
    for old, new in replacements.items():
        need(template.count(old) == 1, "Workflow rendering selector differs")
        template = template.replace(old, new)
    actual_workflow, _ = regular(control.parents[3] / WORKFLOW_PATH)
    need(actual_workflow == template.encode("utf-8"), "Actual workflow differs from reviewed rendering")
    return plan, {"source_review": binding["source_review"],
         "input_review": binding["input_review"], "authority": binding["authority"],
         "lease_proof": binding["lease_proof"], "component_source_reviews": components,
         "execution_slot": binding["execution_slot"],
         "execution_expires_at": authority["execution_expires_at"],
         "lease_expiry_is_not_execution_expiry": True}


def source_check(repo,binding,plan):
    need(git(repo,"rev-parse","HEAD").decode().strip()==binding["candidate"]["commit"],"Wrong candidate commit")
    need(git(repo,"rev-parse","HEAD^{tree}").decode().strip()==binding["candidate"]["tree"],"Wrong candidate tree")
    need(git(repo,"rev-parse",binding["base"]["commit"]+"^{tree}").decode().strip()==binding["base"]["tree"],"Wrong base tree")
    need(not git(repo,"diff","--name-only","HEAD","--").strip(),"Tracked working source differs")
    need(not git(repo,"diff","--cached","--name-only","--").strip(),"Index differs")
    untracked=git(repo,"ls-files","--others","--exclude-standard","-z").decode().split("\0")
    need(not any(name and native(name) for name in untracked),"Untracked native input")
    before=census(repo,binding["base"]["commit"])
    after=census(repo,binding["candidate"]["commit"])
    expected={x["path"]:{"mode":x["mode"],"git_blob":x["git_blob"]} for x in plan["changes"]}
    need(not set(expected)&set(before),"Delta paths already present in base")
    need(after==dict(before,**expected),"Native source delta differs")
    lexical_raw,lexical_mode=regular(repo/"tools/lean_source.py")
    need(identity(lexical_raw)==TOOLS["tools/lean_source.py"] and lexical_mode=="100644",
         "Canonical lexical helper differs")
    lexical={}
    exec(compile(lexical_raw,"verified-lean-source","exec"),lexical)
    bodies={}
    modules={}
    imports={}
    for name,want in after.items():
        raw,mode=regular(repo/name)
        got=identity(raw)
        need(mode==want["mode"] and got["git_blob"]==want["git_blob"],"Native body differs: "+name)
        bodies[name]={"mode":mode,**got}
        if name.startswith("lean/P196/") and name.endswith(".lean"):
            module=name[len("lean/"):-5].replace("/",".")
            modules[module]=got["sha256"]
            imports[module]=lexical["imports"](raw.decode("utf-8"))
    for name,want in TOOLS.items():
        need({key:bodies[name][key] for key in want}==want,
             "Canonical verifier/support source differs: "+name)
    for row in plan["changes"] + plan["suppliers"]:
        need(bodies[row["path"]]=={key:row[key] for key in ("mode","bytes","sha256","git_blob")},
             "Planned body or unchanged supplier differs: "+row["path"])
    need(len(modules)==plan["source_counts"]["modules"],"Module census differs")
    input_map={name:got["git_blob"] for name,got in bodies.items()
               if name.startswith("lean/") and
               (name.endswith((".lean",".json",".toml")) or name.endswith("/lean-toolchain"))}
    base_input_map={name:got["git_blob"] for name,got in before.items()
                    if name.startswith("lean/") and
                    (name.endswith((".lean",".json",".toml")) or name.endswith("/lean-toolchain"))}
    observed_inputs=set()
    for directory,dirs,names in os.walk(repo/"lean",followlinks=False):
        dirs[:]=[name for name in dirs if name!=".lake"]
        need(all(not (Path(directory)/name).is_symlink() for name in dirs),
             "Redirected mathematical input directory")
        for name in names:
            if name.endswith((".lean",".json",".toml")) or name=="lean-toolchain":
                path=Path(directory)/name
                need(not path.is_symlink() and path.is_file(),"Unsafe mathematical input")
                observed_inputs.add(path.relative_to(repo).as_posix())
    need(observed_inputs==set(input_map),"Ignored, missing or extra mathematical input")
    need(len(input_map)==plan["source_counts"]["mathematical_inputs"]
         and len(base_input_map)==plan["base_counts"]["mathematical_inputs"]
         and all(input_map[name]==oid for name,oid in base_input_map.items()),
         "Complete mathematical input map differs")
    need(len([name for name in before if name.startswith("lean/P196/")
              and name.endswith(".lean")])==plan["base_counts"]["modules"],
         "Frozen module population differs")

    for module,expected_imports in plan["dependency_graph"]["imports"].items():
        need(imports[module]==expected_imports,"Exact import correspondence differs: "+module)
    need(all(not dep.startswith("P196.") or dep in modules for deps in imports.values() for dep in deps),
         "Unresolved active project import")
    reverse={}
    for module,deps in imports.items():
        for dependency in deps:
            reverse.setdefault(dependency,set()).add(module)
    affected=set()
    pending=list(plan["modules"])
    while pending:
        module=pending.pop()
        if module in affected:
            continue
        affected.add(module)
        pending.extend(reverse.get(module,()))
    need(affected==set(plan["modules"]),"Additional changed importers require a different reviewed scope")

    registry_helpers={}
    exec(compile(regular(repo/"tools/registry_fragments.py")[0],"verified-registry-fragments","exec"),
         registry_helpers)
    registry=registry_helpers["decode_registry"](
         regular(repo/"lean/registry.json")[0].decode("utf-8"),"lean/registry.json")
    need(set(registry["allowed_axioms"])==set(plan["allowed_axioms"]),"Registry policy differs")
    fragment_rows={}
    for path in registry_helpers["fragment_paths"](repo/"lean/registry.d"):
        name,entry=registry_helpers["parse_fragment"](
             regular(path)[0].decode("utf-8"),str(path))
        need(name not in registry["projects"] and name not in fragment_rows,
             "Duplicate current registry project")
        fragment_rows[name]=entry
    registry["projects"].update(fragment_rows)
    need(len(registry["projects"])==plan["source_counts"]["projects"]
         and sum(len(row["endpoints"]) for row in registry["projects"].values())
             ==plan["source_counts"]["endpoints"],"Current full registry population differs")
    for project,row in plan["projects"].items():
        raw,mode=regular(repo/row["path"])
        need(identity(raw)==row["identity"] and mode=="100644"
             and registry["projects"].get(project)==row["contract"],
             "Exact new registry contract differs")
    owned={module for row in registry["projects"].values() for module in row["modules"]}
    need(owned==set(modules),"Complete registry module coverage differs")
    selected={name for name,row in registry["projects"].items()
              if set(row["modules"]) & affected}
    need(selected==set(plan["projects"]),"Canonical audit project selection differs")
    registry_digest=hashlib.sha256(json.dumps(registry,sort_keys=True).encode()).hexdigest()
    toolchain=regular(repo/"lean/lean-toolchain")[0].decode("utf-8").strip()
    source_tree_digest=hashlib.sha256(json.dumps({
         "modules":dict(sorted(modules.items())),"registry":registry_digest,
         "toolchain":toolchain},sort_keys=True).encode()).hexdigest()

    extra_bodies={}
    for row in plan["non_native_evidence"]:
        raw,mode=regular(repo/row["path"])
        need({**identity(raw),"mode":mode} ==
             {key:row[key] for key in ("bytes","sha256","git_blob","mode")},
             "Bound nonnative evidence source differs")
        actual=git(repo,"ls-tree","HEAD","--",row["path"]).decode().strip()
        need(actual==row["mode"]+" blob "+row["git_blob"]+"\t"+row["path"],
             "Bound nonnative evidence is not the exact tracked source")
        extra_bodies[row["path"]]={"mode":mode,**identity(raw)}
    audit=plan["full_type_audit"]
    audit_raw,_=regular(repo/audit["path"])
    audit_text=audit_raw.decode("utf-8")
    need(identity(audit_raw)==audit["identity"]
         and lexical["imports"](audit_text)==["P196.DigitCarry.CarryProfiles.MirroredSeventeenNineIncoming"],
         "Exact full-type audit import differs")
    cleaned=lexical["strip"](audit_text)
    need(not list(lexical["banned_matches"](cleaned))
         and not list(lexical["meta_matches"](cleaned)), "Forbidden full-type audit source")
    for additional in plan["additional_full_type_audits"]:
        additional_raw, additional_mode = regular(repo/additional["path"])
        additional_text = additional_raw.decode("utf-8")
        need(identity(additional_raw) == additional["identity"] and additional_mode == "100644"
             and lexical["imports"](additional_text) == [additional["module"]],
             "Exact additional full-type audit source or import differs")
        additional_cleaned = lexical["strip"](additional_text)
        need(not list(lexical["banned_matches"](additional_cleaned))
             and not list(lexical["meta_matches"](additional_cleaned)),
             "Forbidden additional full-type audit source")
    return {"native_files":bodies,"source_modules_sha256":dict(sorted(modules.items())),
            "input_git_blob_sha1":dict(sorted(input_map.items())),
            "input_fingerprint_sha256":hashlib.sha256(json.dumps(
                 input_map,sort_keys=True,separators=(",",":")).encode()).hexdigest(),
            "base_native_entries":len(before),"new_native_entries":expected,
            "requested_build_modules":sorted(affected),
            "requested_audit_projects":sorted(selected),"registry_sha256":registry_digest,
            "source_tree_sha256":source_tree_digest,"non_native_evidence":extra_bodies,
            "exact_dependency_imports":{module:imports[module]
                 for module in plan["dependency_graph"]["imports"]}}


def completed_phase(evidence,phase,argv,cwd,timeout):
    raw,_=regular(evidence/(phase+".json"))
    value=parse(raw)
    need(value["schema_version"]==1 and value["phase"]==phase
         and value["status"]=="passed" and value["returncode"]==0
         and value["runner_exit_code"]==0 and value["argv_exact"] is True
         and value["argv"]==argv and value["cwd"]==str(cwd)
         and value["timeout_seconds"]==timeout
         and value["interruption_signal"] is None
         and not value.get("terminated_remaining_descendants")
         and not value.get("evidence_finalization_errors"),
         "Original phase did not complete successfully: "+phase)
    log,_=regular(evidence/(phase+".log"))
    need(value["log"]["path"]==phase+".log" and value["log"]["bytes"]==len(log)
         and value["log"]["sha256"]==identity(log)["sha256"],
         "Original full phase log differs")
    return {"receipt":identity(raw),"log":identity(log),"original":value},log


def runtime_check(repo,evidence):
    raw,_=regular(evidence/"runtime/runtime-preparation.json")
    runtime=json.loads(raw)
    need(runtime.get("status")=="tools-prepared","Official runtime was not prepared")
    need(runtime.get("toolchain")=="leanprover/lean4:v4.19.0" and
         runtime.get("lean_commit")=="6caaee842e9495688c1567e78c0e68dbb96942aa" and
         runtime.get("checker_commit")=="e11f65c651edd58d68ba260015d2bfde5102cd7f",
         "Official runtime identity differs")
    for item in (runtime["lean"]["native"],runtime["lean"]["wrapper"],
                 runtime["checker_native"],runtime["checker_wrapper"]):
        body,mode=regular(item["path"])
        need(identity(body)["sha256"]==item["sha256"] and len(body)==item["bytes"] and mode=="100755",
             "Runtime executable differs")
    need(runtime["checker_source"]["clean_before_and_after_build"] is True,"Checker source not clean")
    for name,value in runtime["exports"].items():
        need(os.environ.get(name)==value,"Runtime environment differs: "+name)
    for name in ("LAKE_OVERRIDE_LEAN","LEAN_SYSROOT","LEAN","LEAN_PATH","LEAN_SRC_PATH",
                 "PYTHONPATH","PYTHONHOME","PYTHONINSPECT","PYTHONSTARTUP","KERNEL_REPLAY_BUDGET_MIN"):
        need(name not in os.environ,"Unreviewed runtime override: "+name)
    return {"receipt":identity(raw),"native":runtime["lean"]["native"],
            "checker":runtime["checker_native"],"exports":runtime["exports"]}

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("action",choices=("admit","before","after"))
    p.add_argument("--binding",type=Path,required=True)
    p.add_argument("--binding-sha256",required=True)
    p.add_argument("--repo",type=Path,required=True)
    p.add_argument("--evidence",type=Path,required=True)
    a=p.parse_args()
    raw,_=regular(a.binding)
    need(identity(raw)["sha256"]==a.binding_sha256,"Binding changed")
    b=parse(raw)
    control=Path(__file__).resolve().parent
    plan,approval=admission(control,b,raw)
    repo=a.repo.resolve()
    evidence=a.evidence.resolve()
    need(not evidence.is_relative_to(repo) and not repo.is_relative_to(evidence),
         "Evidence must be disjoint from the isolated candidate")
    need(not evidence.is_symlink(),"Redirected evidence directory")
    evidence.mkdir(parents=True,exist_ok=True)
    if a.action=="admit":
        write_original(evidence/"delta-admission.json",{
             "schema":"p196.eight17-native.admission.v1",
             "status":"ADMITTED_FOR_EXACT_SOURCE_CHECKS_ONLY","binding":identity(raw),
             "plan":b["control_files"]["plan.json"],"approval":approval,
             "candidate":b["candidate"],"base":b["base"],
             "native_acceptance":None,"main_updated":False})
        print("Exact Root SOURCE and INPUT are bound; native checks have not run.")
        return
    admitted=parse(regular(evidence/"delta-admission.json")[0])
    need(admitted["status"]=="ADMITTED_FOR_EXACT_SOURCE_CHECKS_ONLY"
         and admitted["binding"]==identity(raw)
         and admitted["approval"]==approval,"Original admission differs")
    source=source_check(repo,b,plan)
    runtime=runtime_check(repo,evidence)
    receipt={"schema":"p196.migrated-native-delta.check.v1","action":a.action,
             "candidate":b["candidate"],"base":b["base"],"binding":identity(raw),
             "plan":b["control_files"]["plan.json"],"approval":approval,
             "source":source,"runtime":runtime,"main_updated":False,
             "run":{k:os.environ.get(k) for k in ("GITHUB_SHA","GITHUB_RUN_ID","GITHUB_RUN_ATTEMPT","GITHUB_JOB")},
             "status":"source-and-runtime-passed","full_union_acceptance":False,
             "expected_selection":{"modules":plan["modules"],
                 "projects":sorted(plan["projects"]),"delta_counts":plan["delta_counts"],
                 "current_counts":plan["source_counts"]},
             "source_component_reviews":b["component_source_reviews"]}
    if a.action=="before":
        ledger=repo/"lean/.lake/kernel-replay-ok.json"
        need(not ledger.exists(),"This delta requires fresh official replay, without a restored ledger")
        receipt["native_acceptance"]="not-run"
    else:
        start=parse(regular(evidence/"delta-source-before.json")[0])
        need(start["action"]=="before" and start["status"]=="source-and-runtime-passed"
             and start["binding"]==identity(raw) and start["source"]==source
             and start["runtime"]==runtime,"Native source or runtime changed during execution")
        canonical,_=completed_phase(evidence,"canonical-verification",[
             str(Path(sys.executable).resolve()),"-B","tools/verify.py","--changed",BASE_COMMIT,
             "--report-json",str(evidence/"delta-verification.json")],repo,8400)
        need(canonical["original"]["source"].get("commit")==b["candidate"]["commit"]
             and canonical["original"]["source"].get("tree")==b["candidate"]["tree"],
             "Canonical phase source differs")
        original,_=regular(evidence/"delta-verification.json")
        report=parse(original)
        need(report["schema"]==1 and report["status"]=="passed"
             and report["mode"]=="changed" and report["base"]==b["base"]["commit"],
             "Changed native report did not pass")
        need(report["source_commit"]==b["candidate"]["commit"]
             and report["source_modules_sha256"]==source["source_modules_sha256"]
             and report["verification_script_sha256"]==TOOLS["tools/verify.py"]["sha256"]
             and report["verification_support_sha256"]=={
                 name.split("/")[-1]:pin["sha256"] for name,pin in TOOLS.items()
                 if name!="tools/verify.py"}
             and report["registry_sha256"]==source["registry_sha256"]
             and report["source_tree_sha256"]==source["source_tree_sha256"],
             "Report source, registry or verification support differs")
        need(report["requested_build_modules"]==plan["modules"]
             and report["requested_audit_projects"]==sorted(plan["projects"]),
             "Changed selection differs")
        need(report["registered_projects"]==plan["source_counts"]["projects"]
             and report["registered_endpoint_entries"]==plan["source_counts"]["endpoints"],
             "Registry counts differ")
        need(not report["errors"] and all(report["phases"][x]["status"]=="passed"
             for x in ("rules","build","kernel_replay","axioms")),"A native phase did not pass")
        count=plan["delta_counts"]["modules"]
        need(report["phases"]["build"]["returncode"]==0
             and report["phases"]["build"]["selected_module_count"]==count,
             "Exact selected build is incomplete")
        replay=report["phases"]["kernel_replay"]
        need(replay["module_count"]==count and replay["requested_replay_count"]==count
             and replay["accepted_unchanged_count"]==0 and replay["incomplete_count"]==0
             and replay["batch_size"]==1 and set(replay["accepted_module_keys"])==set(plan["modules"])
             and all(isinstance(key,str) and re.fullmatch(r"[0-9a-f]{64}",key)
                     for key in replay["accepted_module_keys"].values()),
             "Fresh official replay is incomplete")
        audit=report["endpoint_audits"]
        need(set(audit)==set(plan["projects"])
             and report["phases"]["axioms"]["endpoint_entries_checked"]==
                 plan["delta_counts"]["endpoints"],"Endpoint population differs")
        allowed={"propext","Classical.choice","Quot.sound"}
        need(set(report["allowed_axioms"])==allowed,"Axiom policy differs")
        for project,row in plan["projects"].items():
            endpoints=row["contract"]["endpoints"]
            observed=audit[project]["observed_axioms"]
            need(audit[project]["requested"]==endpoints and set(observed)==set(endpoints),
                 "Exact endpoint coverage differs: "+project)
            need(all(isinstance(value,list) and all(isinstance(x,str) and x for x in value)
                     and set(value)<=allowed for value in observed.values()),
                 "Standard endpoint axiom audit differs: "+project)
        full_type=plan["full_type_audit"]
        type_phase,type_log=completed_phase(evidence,full_type["phase"],
             ["lake","env","lean",str(repo/full_type["path"])],repo/"lean",270)
        need(type_phase["original"]["source"].get("commit")==b["candidate"]["commit"]
             and type_phase["original"]["source"].get("tree")==b["candidate"]["tree"],
             "Full-type phase source differs")
        type_text=type_log.decode("utf-8").replace("\n "," ")
        matches=list(re.finditer(r"^'"+re.escape(full_type["endpoint"])+
             r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
             type_text,re.M))
        need(len(matches)==1 and "declaration uses 'sorry'" not in type_text,
             "Exact full-type endpoint audit is missing or inadmissible")
        type_axioms=[x.strip() for x in (matches[0].group(1) or "").split(",") if x.strip()]
        need(set(type_axioms)<=allowed,"Full-type audit uses an unapproved axiom")
        additional_types = []
        for additional in plan["additional_full_type_audits"]:
            additional_argv = [argument.replace("$ROOT/", str(repo)+"/")
                               for argument in additional["command"]]
            additional_phase, additional_log = completed_phase(
                 evidence, additional["phase"], additional_argv, repo/"lean", 270)
            need(additional_phase["original"]["source"].get("commit") == b["candidate"]["commit"]
                 and additional_phase["original"]["source"].get("tree") == b["candidate"]["tree"],
                 "Additional full-type phase source differs")
            additional_text = additional_log.decode("utf-8").replace("\n ", " ")
            additional_matches = list(re.finditer(
                 r"^'" + re.escape(additional["endpoint"]) +
                 r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                 additional_text, re.M))
            need(len(additional_matches) == 1 and "declaration uses 'sorry'" not in additional_text,
                 "Exact additional full-type endpoint audit is missing or inadmissible")
            additional_axioms = [x.strip() for x in
                 (additional_matches[0].group(1) or "").split(",") if x.strip()]
            need(set(additional_axioms) <= allowed,
                 "Additional full-type audit uses an unapproved axiom")
            additional_types.append({"source": additional, "phase": additional_phase,
                                     "observed_axioms": additional_axioms})
        receipt.update(status="changed-native-passed",
             native_acceptance="exact selected new-module delta only; independent acceptance pending",
             report=identity(original),phases=report["phases"],
             completed_canonical_phase=canonical,
             full_type_audit={"source":full_type,"phase":type_phase,"observed_axioms":type_axioms},
             additional_full_type_audits=additional_types,
             preserved44_plan=PRESERVED44_PLAN,
             independent_full_base_run=None,
             required_full_base_source="0103aef8bfa7f5d153a4650076caad8e4dd0421c",
             successful_full_base_acceptance=None,
             unchanged_prior_delta_report=plan["composition"]["first_extension"]["report"],
             base_modules_accepted_by_this_run=0,
             composition_required=True,independent_native_acceptance=None)
    admission(control,b,raw)
    write_original(evidence/("delta-source-"+a.action+".json"),receipt)
    print(json.dumps({"status":receipt["status"],"action":a.action,
                      "modules":plan["delta_counts"]["modules"],
                      "full_union_acceptance":False,"main_updated":False},sort_keys=True))

if __name__=="__main__":
    main()
