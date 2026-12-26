#!/usr/bin/env python3
"""Bind the exact three OneLow additions to fresh explicit-j1 native verification."""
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


BASE_COMMIT = "b1e3256cd05f573762fefa5334cecea0c20a0251"
BASE_TREE = "b1699d43d2900b2fa13f8a2cc5aea71da4fae7a6"
REPOSITORY = "taco-jpg/p196-algorithm"
BRANCH = "maintenance/subject-migration-one-low-three-j1-delta301-env-r2"
ACTION = "VERIFY_EXACT_FRESH_J1_THREE_NATIVE_DELTA"
TASK = "p196-final-physical-migration-union-assembly-20261225"
OWNER = {"agent": 301, "task_id": TASK, "fence": 16}
WORKFLOW_PATH = ".github/workflows/subject-migration-one-low-three-j1-delta.yml"
SOURCE_COMPONENT = json.loads(r'''{"bytes":1063244,"sha256":"444a4b7258414092c07e5d3f9a75717b96579796795e14909afd7403c3b79782","git_blob":"f487ca42ca0977f4d23933937caf9150a05d3e77"}''')
SOURCE_COMPONENT_REVIEW = json.loads(r'''{"bytes":30436,"sha256":"07a8ae98f665d2343666d8425a60b55d084a8b5b9507a283613703e328415496","git_blob":"a6875b2bc059df1ce6ea266ea3940511dd0afba1"}''')
SOURCE_SELECTION = json.loads(r'''{"bytes":18463,"sha256":"fc2c5c2309a184dd0106600b2f00ff7bc03c0a16256ddf60173b579f97039015","git_blob":"95886b448170aa7f33695249331b4f181bdaff05"}''')
TOOLS = json.loads(r'''{"tools/verify.py":{"bytes":26855,"sha256":"9df271b5403ae2cfe380c41c0556b66d90bc178ce8d15de30c782ce199748ffa","git_blob":"2febf68e0aa1ccde5729ab4adf01dc56aeb13ef4"},"tools/lean_source.py":{"bytes":2359,"sha256":"95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764","git_blob":"e5be91155c1263d12742047dee17bfc1a831b411"},"tools/registry_fragments.py":{"bytes":3107,"sha256":"16f39660d35ed46cf2e6c6fa07bb6038696cf017b7e1e02ef88195987bee6790","git_blob":"cd0b524a26a276719bf060535b98af0982169029"}}''')
RUNTIME_CONTROLS = json.loads(r'''{"prepare_runtime.py":{"bytes":22094,"sha256":"9f222bf375eba60a203dafec1dcf8ae27b117c89d60783e952eaa5303b9c2087","git_blob":"2e73a5e2d6cdee3783c27d627eae41cb9ade67d7"},"run_phase.py":{"bytes":15646,"sha256":"f15a65ac32846a44d4f92473b71b5e45df252990376da00ab9462e08ffebe429","git_blob":"97178672b32b88ac5ccc8b5c1aa600fdd5b7b4a4"},"compiler_policy_primitives.py":{"bytes":20854,"sha256":"276cc27cc9b9a6ac1658827b9f0235194fe49ef69eff1f5a1e23198e4bfb236b","git_blob":"17c246162abe503c7ddb49f159ff515c532f46b1"},"compiler_policy_transition.py":{"bytes":2729,"sha256":"fcad4a3a9fed76c04a5ce331a8ca30661d3991376697ccd115cb659a27a941c4","git_blob":"46379980815935e76acb80694fac8c8c3d93aa0c"}}''')
RUNTIME_CONTRACT = json.loads(r'''{"checker_commit":"e11f65c651edd58d68ba260015d2bfde5102cd7f","cpu_seconds_per_file":1200,"lean_commit":"6caaee842e9495688c1567e78c0e68dbb96942aa","stack_kib":65536,"toolchain":"leanprover/lean4:v4.19.0","virtual_memory_kib":8388608,"wall_seconds_per_file":1200,"compiler_policy":{"schema_version":1,"policy_id":"lean419-compiler-explicit-j1-v1","compiler_argv_prefix":["-j1"],"checker_argv_prefix":[],"competing_thread_options":"rejected-before-native","runtime_preparer_sha256":"9f222bf375eba60a203dafec1dcf8ae27b117c89d60783e952eaa5303b9c2087","wrapper_template_sha256":"318e6a103bbbd71907e7fd4078fc8c719248b119312f6a020b82d7e4570a4554"}}''')
POLICY_EXECUTION = json.loads(r'''{"schema":"p196.compiler-policy.fresh-delta-execution.v1","mode":"fresh-project-cache","baseline_source":{"commit":"b1e3256cd05f573762fefa5334cecea0c20a0251","tree":"b1699d43d2900b2fa13f8a2cc5aea71da4fae7a6"},"selection":{"bytes":18463,"sha256":"fc2c5c2309a184dd0106600b2f00ff7bc03c0a16256ddf60173b579f97039015","git_blob":"95886b448170aa7f33695249331b4f181bdaff05"},"cache_restore_allowed":false,"cache_fallback_allowed":false,"inherited_replay_acceptance":false,"selected_modules":["P196.DigitCarry.CarryProfiles.OneLowTwoBackEightDeparture","P196.DigitCarry.CarryProfiles.OneLowTwoBackNineCorridor","P196.DigitCarry.CarryProfiles.OneLowTwoBackOddDeparture"],"fresh_official_replays_required":3,"accepted_unchanged_count_required":0,"base_modules_accepted_by_this_run":0,"prior_probe_success_required":false,"native_acceptance":false}''')
BUDGETS = json.loads(r'''{"job_minutes":220,"elan_seconds":90,"source_cache_preflight_seconds":270,"runtime_seconds":1140,"source_before_seconds":270,"canonical_seconds":8400,"source_after_seconds":270,"step_canonical_minutes":145,"artifact_minutes":5,"full_type_audit_seconds":270,"step_full_type_audit_minutes":5}''')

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


def validate_plan(plan, selected):
    need(plan["schema"] == "p196.one-low-three-native.plan.v1"
         and plan["action"] == ACTION and plan["repository"] == REPOSITORY
         and plan["owner"] == OWNER, "Wrong exact source plan")
    need(plan["comparison_base"] == {"commit": BASE_COMMIT, "tree": BASE_TREE}
         and plan["workflow_path"] == WORKFLOW_PATH
         and plan["controller_branch"] == BRANCH
         and plan["selection"] == SOURCE_SELECTION, "Comparison or source selection differs")
    need(selected["schema"] == "p196.one-low-three.native-selection.v1"
         and selected["source_packet"] == SOURCE_COMPONENT
         and selected["comparison_base"] == plan["comparison_base"],
         "Complete pinned three-module selection differs")
    for name in ("changes", "modules", "projects", "suppliers", "dependency_graph",
                 "full_type_audits", "non_native_evidence", "base_counts",
                 "delta_counts", "source_counts", "allowed_axioms"):
        need(plan[name] == selected[name], "Exact selected DATA differs: " + name)
    need(len(plan["source_components"]) == 1
         and plan["source_components"][0]["identity"] == SOURCE_COMPONENT,
         "Exact original canonical source component is required")
    need(plan["base_counts"] == {"modules": 7250, "mathematical_inputs": 7907,
         "projects": 653, "endpoints": 13258}
         and plan["delta_counts"] == {"modules": 3, "mathematical_inputs": 6,
         "projects": 3, "endpoints": 9}
         and plan["source_counts"] == {name: plan["base_counts"][name] +
         plan["delta_counts"][name] for name in plan["base_counts"]},
         "Exact base and extension populations differ")
    need(plan["budgets"] == BUDGETS and plan["runtime_contract"] == RUNTIME_CONTRACT
         and plan["runtime"] == {"threads": 1, "replay_jobs": 1, "replay_batch_size": 1,
         "replay_chunk_size": 1, "restored_cache": False, "restored_replay_ledger": False},
         "Fresh compiler/checker policy or bounded budgets differ")
    need(plan["canonical_command"] == ["python", "-B", "tools/verify.py",
         "--changed", BASE_COMMIT, "--report-json", "$EVIDENCE/delta-verification.json"],
         "Unchanged canonical command differs")
    need({row["path"]: {key: row[key] for key in ("bytes", "sha256", "git_blob")}
          for row in plan["protected_tools"]} == TOOLS,
         "Canonical verification source differs")
    changes = plan["changes"]
    need(len(changes) == 6 and len({row["path"] for row in changes}) == 6
         and len(plan["modules"]) == 3 and len(plan["projects"]) == 3
         and len(plan["suppliers"]) == 2 and len(plan["full_type_audits"]) == 3,
         "Exact six-input and five-module dependency scope differs")
    for row in changes + plan["suppliers"] + plan["non_native_evidence"]:
        name = row["path"]
        need(isinstance(name, str) and name and not name.startswith("/")
             and all(part not in ("", ".", "..") for part in name.split("/"))
             and not any(c in name for c in "\\\0\r\n")
             and row["mode"] == "100644" and type(row["bytes"]) is int
             and 0 < row["bytes"] <= 1000000
             and re.fullmatch(r"[0-9a-f]{40}", row["git_blob"])
             and re.fullmatch(r"[0-9a-f]{64}", row["sha256"]), "Invalid selected source tuple")
    graph = plan["dependency_graph"]
    position = {module: index for index, module in enumerate(graph["topological_order"])}
    need(set(position) == set(plan["modules"]) | {row["module"] for row in plan["suppliers"]}
         and set(position) == set(graph["imports"])
         and len(position) == len(graph["topological_order"]) == 5
         and graph["missing_imports"] == [] and graph["cycles"] == []
         and graph["first_departure_included"] is False, "Exact acyclic closure differs")
    for module, dependencies in graph["imports"].items():
        for dependency in dependencies:
            need(dependency == "Std" or (dependency in position and
                 position[dependency] < position[module]), "Dependency order differs")
    need(sum(len(row["contract"]["endpoints"]) for row in plan["projects"].values()) == 9
         and sum(row["full_argument_count"] for row in plan["full_type_audits"]) == 213
         and all(row["literal_examples"] == 3 and row["timeout_seconds"] == 270
                 and row["command"] == ["lake", "env", "lean", "$ROOT/" + row["path"]]
                 for row in plan["full_type_audits"]), "Literal public type scope differs")
    baseline = plan["composition"]["baseline"]
    need(baseline["source_commit"] == BASE_COMMIT and baseline["source_tree"] == BASE_TREE
         and baseline["expected_modules"] == 7250
         and baseline["compiler_policy"] == RUNTIME_CONTRACT["compiler_policy"]
         and all(baseline[key] is None for key in ("successful_run", "acceptance", "report", "archive")),
         "A future full-baseline result cannot be fabricated in this producer plan")
    need(plan["composition"]["extension"] == {
         "base": BASE_COMMIT, "selected_modules": plan["modules"],
         "fresh_official_replays_required": 3, "accepted_unchanged_count_required": 0,
         "base_modules_accepted_by_this_run": 0, "raw_report_must_remain_unchanged": True},
         "Extension-only verification claim differs")
    return plan

def admission(control, binding, binding_raw, *, minimum_remaining_seconds=0):
    need(binding["schema"] == "p196.one-low-three-native.binding.v1"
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
         and os.environ.get("GITHUB_ACTIONS") == "true"
         and os.environ.get("GITHUB_EVENT_NAME") == "push"
         and re.fullmatch(r"[1-9][0-9]*", os.environ.get("GITHUB_RUN_ID", ""))
         and re.fullmatch(r"[0-9a-f]{40}", os.environ.get("GITHUB_SHA", "")),
         "Actual provider execution identity differs")
    need(isinstance(binding["execution_slot"], str) and
         re.fullmatch(r"[A-Za-z0-9_.-]{1,96}", binding["execution_slot"]),
         "Fresh execution slot remains unbound")
    controls = binding["control_files"]
    need(set(controls) == {"prepare_runtime.py", "run_phase.py", "plan.json",
         "workflow.template.yml", "source-correspondence.json", "selection.json",
         "compiler_policy_transition.py", "compiler_policy_primitives.py",
         "test_delta_policy.py"}, "Control universe differs")
    need(all(controls[name] == pin for name, pin in RUNTIME_CONTROLS.items()),
         "Reviewed runtime primitives differ")
    for name, pin in controls.items():
        bound(control, name, pin)
    need(identity(regular(__file__)[0]) == binding["guard"], "Guard source differs")
    need(controls["selection.json"] == SOURCE_SELECTION, "Pinned selection differs")
    selected = parse(bound(control, "selection.json", SOURCE_SELECTION))
    plan = validate_plan(parse(bound(control, "plan.json", controls["plan.json"])), selected)
    need(binding["runtime_contract"] == RUNTIME_CONTRACT
         and binding["compiler_policy_execution"] == POLICY_EXECUTION,
         "Changed-mode compiler policy admission differs")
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
        value = parse(review_raw)
        need(selected["review"] == SOURCE_COMPONENT_REVIEW
             and value["schema"] == "p196-three-carry-profile-modules-root-independent-source-review-v1"
             and value["status"] == "PASS_CANONICAL_NATIVE_SOURCE_ONLY"
             and value["reviewer"] == "/root"
             and value["source"] == SOURCE_COMPONENT,
             "Actual independent canonical source review differs")
    for name, pin in (("candidate-review.json", binding["candidate_source_review"]),
                      ("candidate-adoption.json", binding["candidate_adoption"])):
        need(isinstance(parse(bound(control, name, pin)), dict),
             "Complete actual candidate custody remains unbound")
    subject = {"guard": binding["guard"], "control_files": controls,
               "source_components": [x["identity"] for x in plan["source_components"]],
               "component_source_reviews": components, "action": ACTION,
               "runtime_contract": RUNTIME_CONTRACT, "compiler_policy_execution": POLICY_EXECUTION}
    source_review = parse(bound(control, "source-review.json", binding["source_review"]))
    need(source_review["schema"] == "p196.one-low-three-native.source-review.v1"
         and source_review["status"] == "APPROVED_SOURCE_ONLY"
         and source_review["reviewer_agent"] == 301
         and source_review["subject"] == subject, "Independent Root source review differs")
    authority = parse(bound(control, "authority.json", binding["authority"]))
    lease_raw = bound(control, "lease-proof.json", binding["lease_proof"])
    need(isinstance(parse(lease_raw), dict), "Complete genuine lease proof required")
    need(authority["schema"] == "p196.one-low-three-native.execution-authorization.v1"
         and authority["executor"] == OWNER and authority["repository"] == REPOSITORY
         and authority["action"] == ACTION and authority["candidate"] == candidate
         and authority["guard"] == binding["guard"]
         and authority["plan"] == controls["plan.json"]
         and authority["lease_proof"] == binding["lease_proof"]
         and authority["execution_slot"] == binding["execution_slot"]
         and authority["runtime_contract"] == RUNTIME_CONTRACT
         and authority["compiler_policy_execution"] == POLICY_EXECUTION
         and authority["single_run"] is True and authority["attempt"] == 1
         and authority["cache_restore_allowed"] is False
         and authority["native_acceptance"] is False
         and authority["lease_receipts_are_separate"] is True,
         "Genuine finite execution authorization differs")
    issued = timestamp(authority["issued_at"])
    expires = timestamp(authority["execution_expires_at"])
    now = datetime.datetime.now(datetime.timezone.utc)
    need(issued <= now < expires and 0 < (expires - issued).total_seconds() <= 14400,
         "Finite execution authorization is absent or expired")
    need((expires - now).total_seconds() >= minimum_remaining_seconds,
         "Finite execution authorization cannot cover the bounded job")
    input_subject = {key: binding[key] for key in (
         "action", "owner", "candidate", "base", "controller", "execution_slot",
         "guard", "control_files", "source_review", "component_source_reviews",
         "authority", "lease_proof", "runtime_contract", "compiler_policy_execution",
         "candidate_source_review", "candidate_adoption")}
    input_review = parse(bound(control, "input-review.json", binding["input_review"]))
    need(input_review["schema"] == "p196.one-low-three-native.input-review.v1"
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
    for audit in plan["full_type_audits"]:
        audit_raw, audit_mode = regular(repo / audit["path"])
        audit_text = audit_raw.decode("utf-8")
        need(identity(audit_raw) == audit["identity"] and audit_mode == "100644"
             and lexical["imports"](audit_text) == [audit["module"]],
             "Exact complete literal audit source or import differs")
        cleaned = lexical["strip"](audit_text)
        need(not list(lexical["banned_matches"](cleaned))
             and not list(lexical["meta_matches"](cleaned)),
             "Forbidden literal full-type audit source")
        need(len(re.findall(r"^example\b", cleaned, re.M)) == audit["literal_examples"]
             and len(re.findall(r"^#print\s+axioms\s+", cleaned, re.M)) == 3,
             "Complete original literal examples or queries differ")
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
         and value["log"]["sha256"]==identity(log)["sha256"]
         and value["log"].get("file_fsync_succeeded") is True
         and value["log"].get("finalization") == "completed"
         and value["log"].get("stream_bytes") == len(log)
         and value["log"].get("stream_sha256") == identity(log)["sha256"],
         "Original full phase log differs")
    return {"receipt":identity(raw),"log":identity(log),"original":value},log


def runtime_setup_argv(repo, evidence):
    original_env = os.environ.get("P196_RUNTIME_SETUP_GITHUB_ENV")
    need(isinstance(original_env, str) and original_env
         and Path(original_env).is_absolute()
         and not any(c in original_env for c in "\0\r\n"),
         "Original runtime-step environment path is not bound")
    return [str(Path(sys.executable).resolve()), "-B",
         str(Path(__file__).resolve().parent / "prepare_runtime.py"),
         "--repo", str(repo), "--evidence-dir", str(evidence / "runtime"),
         "--github-env", original_env,
         "--binding", str(Path(__file__).resolve().parent / "binding.json")]


def runtime_check(repo, evidence, binding):
    from prepare_runtime import compiler_policy, compiler_wrapper_bytes, wrapper_bytes
    from compiler_policy_primitives import read_file
    raw, _ = regular(evidence / "runtime/runtime-preparation.json")
    runtime = parse(raw)
    need(runtime.get("status") == "tools-prepared"
         and runtime.get("toolchain") == RUNTIME_CONTRACT["toolchain"]
         and runtime.get("lean_commit") == RUNTIME_CONTRACT["lean_commit"]
         and runtime.get("checker_commit") == RUNTIME_CONTRACT["checker_commit"]
         and runtime["lean"]["githash"] == RUNTIME_CONTRACT["lean_commit"]
         and runtime["checker_source"]["commit"] == RUNTIME_CONTRACT["checker_commit"]
         and runtime["checker_source"]["clean_before_and_after_build"] is True,
         "Official prepared runtime identity differs")
    policy = compiler_policy()
    need(policy == RUNTIME_CONTRACT["compiler_policy"]
         and binding["runtime_contract"] == RUNTIME_CONTRACT
         and runtime.get("compiler_policy") == policy
         and runtime["lean"].get("compiler_policy") == policy,
         "Actual compiler policy differs from the frozen full baseline policy")
    for name, item in (("compiler", runtime["lean"]["native"]),
                       ("compiler_wrapper", runtime["lean"]["wrapper"]),
                       ("checker", runtime["checker_native"]),
                       ("checker_wrapper", runtime["checker_wrapper"])):
        body, mode = regular(item["path"])
        need(identity(body)["sha256"] == item["sha256"] and len(body) == item["bytes"]
             and mode == "100755"
             and oct(stat.S_IMODE(Path(item["path"]).stat().st_mode)) == item["mode"]
             and os.access(item["path"], os.X_OK), "Runtime executable differs: " + name)
    need(regular(runtime["lean"]["wrapper"]["path"])[0] ==
         compiler_wrapper_bytes(Path(runtime["lean"]["native"]["path"]))
         and regular(runtime["checker_wrapper"]["path"])[0] ==
         wrapper_bytes(Path(runtime["checker_native"]["path"])),
         "Actual compiler or checker wrapper recipe differs")
    for name, value in {"wall_seconds": 1200, "cpu_seconds": 1200,
                        "virtual_memory_kib": 8388608, "stack_kib": 65536}.items():
        need(runtime.get(name) == value and runtime["lean"].get(name) == value,
             "Original runtime resource bounds differ: " + name)
    expected_exports = {"LEAN4CHECKER": runtime["checker_wrapper"]["path"],
         "LEAN_NUM_THREADS": "1", "ELAN_TOOLCHAIN": RUNTIME_CONTRACT["toolchain"],
         "KERNEL_REPLAY_JOBS": "1", "KERNEL_REPLAY_BATCH_SIZE": "1",
         "KERNEL_REPLAY_CHUNK_SIZE": "1"}
    need(runtime["exports"] == expected_exports
         and all(os.environ.get(name) == value for name, value in expected_exports.items()),
         "Actual runtime export domain differs")
    for name in ("LAKE_OVERRIDE_LEAN", "LEAN_SYSROOT", "LEAN", "LEAN_PATH", "LEAN_SRC_PATH",
                 "PYTHONPATH", "PYTHONHOME", "PYTHONINSPECT", "PYTHONSTARTUP",
                 "KERNEL_REPLAY_BUDGET_MIN"):
        need(name not in os.environ, "Unreviewed runtime override: " + name)
    need(os.environ.get("PYTHONOPTIMIZE", "0") in ("", "0"),
         "Python optimization must remain disabled")
    preflight_raw, _ = regular(evidence / "cache-source-check.json")
    binding_raw, _ = regular(Path(__file__).resolve().parent / "binding.json")
    transition = {"status": "AUTHORIZED_FRESH_COMPILER_POLICY_RUNTIME_SETUP",
         "binding": identity(binding_raw), "preflight": identity(preflight_raw),
         "root_authorization": binding["authority"], "compiler_policy": policy,
         "inherited_replay_acceptance": False, "native_acceptance": False}
    need(runtime["compiler_policy_transition"] == transition,
         "Actual changed-mode policy preflight binding differs")
    expected_replay_binding = {"schema_version": 2, "compiler_policy": policy,
         "toolchain": RUNTIME_CONTRACT["toolchain"], "lean_commit": RUNTIME_CONTRACT["lean_commit"],
         "lean_native_sha256": runtime["lean"]["native"]["sha256"],
         "checker_commit": RUNTIME_CONTRACT["checker_commit"],
         "checker_native_sha256": runtime["checker_native"]["sha256"],
         "verifier_sha256": TOOLS["tools/verify.py"]["sha256"],
         "replay_key_contract": "sha256(toolchain + olean + optional Lake trace)"}
    replay_pin, replay_raw = read_file(repo / "lean/.lake/p196-runtime-binding.json",
                                      1024 * 1024, True)
    need(parse(replay_raw) == expected_replay_binding
         and runtime["replay_cache"]["expected"] == expected_replay_binding,
         "Actual policy-aware replay binding differs")
    preparation, _ = completed_phase(evidence, "runtime-setup",
         runtime_setup_argv(repo, evidence), repo, 1140)
    need(preparation["original"]["source"].get("commit") == binding["candidate"]["commit"]
         and preparation["original"]["source"].get("tree") == binding["candidate"]["tree"],
         "Runtime preparation source differs")
    return {"receipt": identity(raw), "native": runtime["lean"]["native"],
         "checker": runtime["checker_native"], "compiler_wrapper": runtime["lean"]["wrapper"],
         "checker_wrapper": runtime["checker_wrapper"], "exports": runtime["exports"],
         "compiler_version": runtime["lean"]["version"], "compiler_policy": policy,
         "compiler_policy_transition": transition,
         "policy_runtime_binding": {"identity": replay_pin, "original": expected_replay_binding},
         "resource_bounds": {name: runtime[name] for name in (
             "wall_seconds", "cpu_seconds", "virtual_memory_kib", "stack_kib")},
         "completed_preparation_phase": preparation}

def source_summary(source):
    return {"native_fingerprint_sha256": hashlib.sha256(json.dumps(
         source["native_files"], sort_keys=True, separators=(",", ":"),
         allow_nan=False).encode()).hexdigest(),
         "input_fingerprint_sha256": source["input_fingerprint_sha256"],
         "source_tree_sha256": source["source_tree_sha256"],
         "registry_sha256": source["registry_sha256"],
         "requested_build_modules": source["requested_build_modules"],
         "requested_audit_projects": source["requested_audit_projects"]}

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("action", choices=("admit", "preflight", "before", "after"))
    p.add_argument("--binding", type=Path, required=True)
    p.add_argument("--binding-sha256", required=True)
    p.add_argument("--repo", type=Path, required=True)
    p.add_argument("--evidence", type=Path, required=True)
    a = p.parse_args()
    raw, _ = regular(a.binding)
    need(identity(raw)["sha256"] == a.binding_sha256 == os.environ.get("P196_BINDING_SHA256"),
         "Binding changed")
    b = parse(raw)
    control = Path(__file__).resolve().parent
    need(a.binding.resolve() == control / "binding.json", "Binding path differs")
    plan, approval = admission(control, b, raw,
         minimum_remaining_seconds=220 * 60 if a.action == "admit" else 0)
    repo, evidence = a.repo.resolve(), a.evidence.resolve()
    need(not evidence.is_relative_to(repo) and not repo.is_relative_to(evidence)
         and evidence.is_relative_to(Path(os.environ["RUNNER_TEMP"]).resolve()),
         "Evidence must remain disjoint from the isolated candidate in RUNNER_TEMP")
    need(not evidence.is_symlink(), "Redirected evidence directory")
    evidence.mkdir(parents=True, exist_ok=True)
    if a.action == "admit":
        write_original(evidence / "delta-admission.json", {
             "schema": "p196.one-low-three-native.admission.v1",
             "status": "ADMITTED_FOR_EXACT_SOURCE_CHECKS_ONLY", "binding": identity(raw),
             "plan": b["control_files"]["plan.json"], "approval": approval,
             "candidate": b["candidate"], "base": b["base"],
             "compiler_policy_execution": POLICY_EXECUTION,
             "native_acceptance": None, "main_updated": False})
        print("Exact Root SOURCE and INPUT are bound; native checks have not run.")
        return
    admitted = parse(regular(evidence / "delta-admission.json")[0])
    need(admitted["status"] == "ADMITTED_FOR_EXACT_SOURCE_CHECKS_ONLY"
         and admitted["binding"] == identity(raw) and admitted["approval"] == approval
         and admitted["compiler_policy_execution"] == POLICY_EXECUTION,
         "Original admission differs")
    source = source_check(repo, b, plan)
    if a.action == "preflight":
        from compiler_policy_primitives import require_empty_cache
        require_empty_cache(repo)
        admission(control, b, raw)
        write_original(evidence / "cache-source-check.json", {
             "schema_version": 1, "action": "fresh-empty-project-cache",
             "status": "source-and-empty-cache-passed",
             "candidate": b["candidate"], "base": b["base"], "source": source_summary(source),
             "previous_marker": None, "native_verification": "not-run", "main_updated": False,
             "compiler_policy": RUNTIME_CONTRACT["compiler_policy"],
             "policy_binding": identity(raw), "root_policy_authorization": b["authority"],
             "cache_restore_allowed": False, "inherited_replay_acceptance": False})
        print("Exact source and empty project cache passed; no native proof was executed.")
        return
    preflight_raw, _ = regular(evidence / "cache-source-check.json")
    preflight = parse(preflight_raw)
    need(preflight["status"] == "source-and-empty-cache-passed"
         and preflight["policy_binding"] == identity(raw)
         and preflight["root_policy_authorization"] == b["authority"]
         and preflight["candidate"] == b["candidate"] and preflight["base"] == b["base"]
         and preflight["source"] == source_summary(source)
         and preflight["previous_marker"] is None
         and preflight["cache_restore_allowed"] is False
         and preflight["inherited_replay_acceptance"] is False,
         "Original source or empty-cache preflight differs")
    command_prefix = [str(Path(sys.executable).resolve()), "-B",
         str(control / "native_delta_gate.py")]
    def source_argv(action):
        return command_prefix + [action, "--binding", str(control / "binding.json"),
             "--binding-sha256", identity(raw)["sha256"], "--repo", str(repo),
             "--evidence", str(evidence)]
    preflight_phase, _ = completed_phase(evidence, "source-cache-preflight",
         source_argv("preflight"), repo, 270)
    need(preflight_phase["original"]["source"].get("commit") == b["candidate"]["commit"]
         and preflight_phase["original"]["source"].get("tree") == b["candidate"]["tree"],
         "Source/cache phase identity differs")
    runtime = runtime_check(repo, evidence, b)
    receipt = {"schema": "p196.migrated-native-delta.check.v1", "action": a.action,
             "candidate": b["candidate"], "base": b["base"], "binding": identity(raw),
             "plan": b["control_files"]["plan.json"], "approval": approval,
             "source": source, "runtime": runtime, "main_updated": False,
             "run": {k: os.environ.get(k) for k in (
                 "GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_JOB")},
             "status": "source-and-runtime-passed", "full_union_acceptance": False,
             "expected_selection": {"modules": plan["modules"],
                 "projects": sorted(plan["projects"]), "delta_counts": plan["delta_counts"],
                 "current_counts": plan["source_counts"]},
             "compiler_policy_execution": POLICY_EXECUTION,
             "source_cache_preflight": {"receipt": identity(preflight_raw),
                 "completed_phase": preflight_phase},
             "source_component_reviews": b["component_source_reviews"]}
    if a.action == "before":
        from compiler_policy_primitives import require_fresh_replay_start
        actual_runtime = parse(regular(evidence / "runtime/runtime-preparation.json")[0])
        require_fresh_replay_start(repo, evidence, actual_runtime,
                                   RUNTIME_CONTRACT["compiler_policy"])
        receipt["native_acceptance"] = "not-run"
    else:
        start = parse(regular(evidence / "delta-source-before.json")[0])
        need(start["action"] == "before" and start["status"] == "source-and-runtime-passed"
             and start["binding"] == identity(raw) and start["source"] == source
             and start["runtime"] == runtime and start["compiler_policy_execution"] == POLICY_EXECUTION
             and start["source_cache_preflight"] == receipt["source_cache_preflight"],
             "Native source or runtime changed during execution")
        before_phase, _ = completed_phase(evidence, "source-before",
             source_argv("before"), repo, 270)
        need(before_phase["original"]["source"].get("commit") == b["candidate"]["commit"]
             and before_phase["original"]["source"].get("tree") == b["candidate"]["tree"],
             "Completed source-before phase identity differs")
        canonical, _ = completed_phase(evidence, "canonical-verification", [
             str(Path(sys.executable).resolve()), "-B", "tools/verify.py", "--changed", BASE_COMMIT,
             "--report-json", str(evidence / "delta-verification.json")], repo, 8400)
        need(canonical["original"]["source"].get("commit") == b["candidate"]["commit"]
             and canonical["original"]["source"].get("tree") == b["candidate"]["tree"],
             "Canonical phase source differs")
        original,_=regular(evidence/"delta-verification.json")
        report=parse(original)
        need(report["schema"]==1 and report["status"]=="passed"
             and report["mode"]=="changed" and report["base"]==b["base"]["commit"]
             and report["toolchain"] == RUNTIME_CONTRACT["toolchain"]
             and report["compiler_version"] == runtime["compiler_version"],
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
        literal_audits = []
        for full_type in plan["full_type_audits"]:
            type_phase, type_log = completed_phase(evidence, full_type["phase"],
                 ["lake", "env", "lean", str(repo / full_type["path"])], repo / "lean", 270)
            need(type_phase["original"]["source"].get("commit") == b["candidate"]["commit"]
                 and type_phase["original"]["source"].get("tree") == b["candidate"]["tree"],
                 "Literal full-type phase source differs")
            type_text = type_log.decode("utf-8").replace("\n ", " ")
            matches = list(re.finditer(
                 r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",
                 type_text, re.M))
            need(len(matches) == 3 and {match.group(1) for match in matches} == set(full_type["endpoints"])
                 and "declaration uses 'sorry'" not in type_text,
                 "Exact original full-type endpoint output is incomplete or inadmissible")
            observed = {}
            for match in matches:
                axioms = [x.strip() for x in (match.group(2) or "").split(",") if x.strip()]
                need(set(axioms) <= allowed, "Literal full-type audit uses an unapproved axiom")
                observed[match.group(1)] = axioms
            literal_audits.append({"source": full_type, "phase": type_phase,
                                   "observed_axioms": observed})
        receipt.update(status="changed-native-passed",
             native_acceptance="exact selected three-module delta only; independent acceptance pending",
             report=identity(original), phases=report["phases"],
             completed_canonical_phase=canonical, completed_source_before_phase=before_phase,
             full_type_audits=literal_audits,
             required_full_base_source=BASE_COMMIT,
             required_full_base_tree=BASE_TREE,
             successful_full_base_acceptance=None,
             base_modules_accepted_by_this_run=0,
             composition_required=True, independent_native_acceptance=None)
    admission(control, b, raw)
    write_original(evidence / ("delta-source-" + a.action + ".json"), receipt)
    print(json.dumps({"status": receipt["status"], "action": a.action,
                      "modules": 3, "full_union_acceptance": False,
                      "main_updated": False}, sort_keys=True))


if __name__ == "__main__":
    main()
