"""Read-only exact124 provider authority for BThirteenNineElevenReturn.

The inherited122 verifier and baseline120 verifier remain byte-identical.
Only their pure verification functions are loaded; no old common, runner,
compiler, checker, object restoration, or provider proof action is invoked.
The fresh common remains responsible for all124 actual staged source/object pairs.
"""
import hashlib
import json
import sys
from pathlib import Path, PurePosixPath
from types import ModuleType

ANCHORS = json.loads(r'''{
  "source_plan": {
    "bytes": 674084,
    "sha256": "78a13d85259875ea4e80842965301dd0b5f0eb72e7a1190e7e5bc5b57164d61c",
    "git_blob": "f81ed6e63bdc2d52e11554b006dd20f5b4b19995"
  },
  "portable_helper": {
    "bytes": 3610,
    "sha256": "0000838d399fba8e6cdf3e44ec6bc9c04765d031c888c5efe9998f9d75cb4bb9",
    "git_blob": "f874970dbe95e02014d6f545cd431ceb4ca8f9f5"
  },
  "baseline_helper": {
    "bytes": 7259,
    "sha256": "9e5a08bee81b2e6840a57f57307f9c6195449f0d100a75264c35dc6a295019dc",
    "git_blob": "34d64bc706fdd15e83ae575e452e30949262e59e"
  },
  "original_config": {
    "bytes": 31153,
    "sha256": "070983bd64469a323a48b4f9330f821cfb4e177335f4723c32aa7de110e28106",
    "git_blob": "f62587fbc92eb53b50e93ea189b555852449aa6d"
  },
  "original_manifest": {
    "bytes": 57093,
    "sha256": "abce399e733f07dc00442303c929af277ffcb69aa2f7bf81ce3bbcc6ff999060",
    "git_blob": "31e3f7e9aa631dde0ac825c3aa7008ab65213d4b"
  },
  "base122": {
    "bytes": 656756,
    "sha256": "b48e691b106bd9a0cf683c98303acf0f1b1537f86185dab30518e650922c90a8",
    "git_blob": "dadb9567cbebb24fe1025addd6e607bc33c8b294"
  },
  "base120": {
    "bytes": 651873,
    "sha256": "5a31d5cd67e3fee32816c311aa55fe36b4b993168891869bbfd53ee125e0a19a",
    "git_blob": "14a70eb4d9e270875472a830bb0f4b30a1a68587"
  },
  "original84": {
    "bytes": 214519,
    "sha256": "4508e098a0c7f4ff1569f8ecbdb68d30a21afb660ed554f4f88893d0cd4eb91e",
    "git_blob": "dc11f5e6d552993c2923137aa802700d608a3bd8"
  },
  "subset97": {
    "bytes": 322863,
    "sha256": "4ec25ee1ee0ad873a8fda4eb22812a372f027a8806592f586df2f8267a386bc5",
    "git_blob": "17282469929399b245590098bdad5769f8f18c3a"
  }
}''')
TARGET = "P196.Direct196Overflow.BThirteenNineElevenReturn"
PARENTS = {
    "P196.Direct196Overflow.BThirteenNineNineReturn": ("1399", 1, 1, 2),
    "P196.Direct196Overflow.BSixFourteenFourteenReturn": ("61414", 2, 2, 4),
}
ACTIONS = ("strict-build", "official-same-object-replay",
           "imported-axiom-audit", "full-type-audit")

def _normal(p):
    return {"bytes": p["bytes"], "sha256": p["sha256"],
            "git_blob": p.get("git_blob", p.get("blob"))}

def verify_provider_authority(C, P, W, R, L, K, exact, need, sha, pin):
    W = Path(W).resolve()

    def require(ok, message):
        ok = bool(ok)
        need(ok, message)
        if not ok:
            raise ValueError(message)

    def owned(relative):
        require(isinstance(relative, str) and relative != "",
                "authority path is missing")
        rel = PurePosixPath(relative)
        require(not rel.is_absolute() and ".." not in rel.parts
                and "\\" not in relative, "authority path escapes owned root")
        p = W
        for part in rel.parts:
            p = p / part
            require(not p.is_symlink(), "authority metadata symlink is forbidden")
        require(p.resolve().is_relative_to(W),
                "authority path resolves outside owned root")
        return p

    def read(ref, expected=None):
        require(isinstance(ref, dict) and "relative_path" in ref,
                "authority file record has no relative_path")
        q = _normal(ref)
        require(type(q["bytes"]) is int and q["bytes"] >= 0
                and isinstance(q["sha256"], str) and len(q["sha256"]) == 64
                and isinstance(q["git_blob"], str) and len(q["git_blob"]) == 40,
                "authority file pin is incomplete")
        if expected is not None:
            require(q == _normal(expected), "authority immutable pin differs")
        data = owned(ref["relative_path"]).read_bytes()
        actual = {
            "bytes": len(data),
            "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(
                b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
        }
        require(actual == q, "authority whole file identity differs")
        exact(data, q)
        return data

    def load(ref, expected=None):
        return json.loads(read(ref, expected))

    def file_ref(relative, original):
        return dict(relative_path=relative, **_normal(original))

    authority_binding = C["provider_authority"]
    require(authority_binding["inherited_root"] == "input/inherited1399"
            and authority_binding["exact_parent_roots"] == {
                "1399": "input/accepted1399", "61414": "input/accepted61414"},
            "owned authority roots differ")
    require(authority_binding["accepted_dependency_rebuilds"] ==
            authority_binding["accepted_dependency_replays"] ==
            C["accepted_proof_replays"] == 0,
            "provider authority permits rebuilding or replay")
    helper_pins = []
    def collect_helper_pins(value):
        if isinstance(value, dict):
            if "bytes" in value and "sha256" in value:
                helper_pins.append(_normal(value))
            else:
                for child in value.values():
                    collect_helper_pins(child)
        elif isinstance(value, list):
            for child in value:
                collect_helper_pins(child)
    collect_helper_pins(authority_binding["inherited_helpers"])
    require(len(helper_pins) == 2 and
            {json.dumps(x, sort_keys=True) for x in helper_pins} ==
            {json.dumps(ANCHORS[k], sort_keys=True)
             for k in ("portable_helper", "baseline_helper")},
            "current inherited helper metadata differs")
    plan_paths = [relative for relative in
                  ("input/source_packet/dependency_plan.json",
                   "input/source_packet/DEPENDENCIES.json")
                  if owned(relative).is_file()]
    require(plan_paths, "exact original source plan is absent")
    plans = [load(file_ref(relative, ANCHORS["source_plan"]))
             for relative in plan_paths]
    plan = plans[0]
    require(all(x == plan for x in plans), "source-plan aliases disagree")
    require(P["providers"] == plan["providers"] and len(P["providers"]) == 124,
            "selected124 provider records are not literal")
    require(plan["provider_count"] == 124 and plan["graph_count"] == 125
            and plan["target"]["module"] == TARGET, "selected scope differs")
    root = authority_binding["inherited_root"]
    inherited = owned(root)
    manifest = load(file_ref(root + "/controls/manifest.json",
                             ANCHORS["original_manifest"]))
    mf = {r["relative_path"]: r for r in manifest["files"]}
    require(len(mf) == len(manifest["files"]),
            "original manifest has duplicate paths")

    def old_file(relative, expected=None):
        require(relative in mf, "required original metadata is absent from manifest")
        if expected is not None:
            require(_normal(mf[relative]) == _normal(expected),
                    "original manifest record differs")
        return file_ref(root + "/" + relative, mf[relative])

    oldC = load(old_file("controls/config.json", ANCHORS["original_config"]))
    oldP = load(old_file("input/providers.json", ANCHORS["base122"]))
    P120 = load(old_file("input/baseline120.json", ANCHORS["base120"]))
    OLD = load(old_file("input/original84.json", ANCHORS["original84"]))
    require(len(oldP["providers"]) == 122 and len(P120["providers"]) == 120,
            "inherited provider counts differ")
    require(set(plan["providers"]) - set(oldP["providers"]) == set(PARENTS)
            and all(plan["providers"][n] == r
                    for n, r in oldP["providers"].items()),
            "base122 records or exact two additions differ")
    second = load(file_ref(
        authority_binding["exact_parent_roots"]["61414"] + "/input/providers.json",
        ANCHORS["subset97"]))
    require(len(second["providers"]) == 97
            and all(n in oldP["providers"] and oldP["providers"][n] == r
                    for n, r in second["providers"].items()),
            "second97 closure is not the identical-record subset")

    for field in ("runtime", "limits", "allowed_axioms"):
        require(C[field] == P[field] == plan[field] == oldC[field]
                == oldP[field] == second[field],
                "current and inherited runtime/limits/axioms differ")
    require(plan["limits"] == {
        "seconds_per_action": 1200, "address_space_bytes": 8589934592,
        "threads": 1}, "current resource caps differ")
    require(C["runtime_paths"]["compiler"] == str(L)
            == oldC["runtime_paths"]["compiler"]
            and C["runtime_paths"]["checker"] == str(K)
            == oldC["runtime_paths"]["checker"]
            and C["runtime_paths"]["official_root"]
            == oldC["runtime_paths"]["official_root"],
            "literal retained runtime report requires its original runtime paths")
    require(_normal(C["runtime_manifest"]) == _normal(oldC["runtime_manifest"]),
            "current runtime manifest identity differs")
    require(C["original_runtime_manifest"] == oldC["original_runtime_manifest"],
            "original runtime history differs")

    # Authenticate every metadata file the unchanged inherited functions read.
    authority = oldC["portable_recovery_authority"]
    required = {"input/runtime_readiness.json", authority["scope_copy"]["relative_path"]}
    required.update(authority["baseline120"][k]["relative_path"]
                    for k in ("provider_result", "runtime_report", "runtime_manifest"))
    for entry in oldC["retained_acceptances"].values():
        required.update(r["relative_path"] for r in entry["files"])
    for relative in sorted(required):
        read(old_file(relative))
    baseline_bytes = read(file_ref("controls/baseline120_authority.py",
                                   ANCHORS["baseline_helper"]))
    portable_bytes = read(file_ref("controls/portable_authority.py",
                                   ANCHORS["portable_helper"]))
    require(_normal(mf["controls/baseline120_authority.py"])
            == ANCHORS["baseline_helper"]
            and _normal(mf["controls/portable_authority.py"])
            == ANCHORS["portable_helper"], "inherited helper manifest pins differ")

    # Execute only the verified function definitions. Its ordinary helper import
    # is isolated to the exact copied baseline module and restored afterwards.
    baseline_module = ModuleType("baseline120_authority")
    baseline_module.__file__ = str(owned("controls/baseline120_authority.py"))
    exec(compile(baseline_bytes, baseline_module.__file__, "exec"),
         baseline_module.__dict__)
    sentinel = object()
    previous = sys.modules.get("baseline120_authority", sentinel)
    portable_module = ModuleType("_p196_13911_retained_portable122")
    portable_module.__file__ = str(owned("controls/portable_authority.py"))
    try:
        sys.modules["baseline120_authority"] = baseline_module
        exec(compile(portable_bytes, portable_module.__file__, "exec"),
             portable_module.__dict__)
        portable_module.verify_portable_authority(
            oldC, oldP, P120, OLD, inherited, R, L, K, exact, require, sha, pin)
    finally:
        if previous is sentinel:
            sys.modules.pop("baseline120_authority", None)
        else:
            sys.modules["baseline120_authority"] = previous

    # The immutable selected graph is complete and has no extra unreachable rows.
    graph = dict(plan["graph"])
    nodes = set(plan["providers"]) | {TARGET}
    order = plan["topological_order"]
    require(set(graph) == nodes and len(order) == len(set(order)) == 125
            and set(order) == nodes, "complete graph node set differs")
    position = {n: i for i, n in enumerate(order)}
    require(graph[TARGET] == plan["target"]["imports"]
            and all(graph[n] == r["imports"] for n, r in plan["providers"].items()),
            "graph/import record differs")
    for n, deps in graph.items():
        for dep in deps:
            require(dep in ("Lean", "Std") or
                    (dep in nodes and position[dep] < position[n]),
                    "provider graph has a missing or non-topological edge")
    reachable = set()
    def visit(n):
        if n in ("Lean", "Std") or n in reachable:
            return
        reachable.add(n)
        for dep in graph[n]:
            visit(dep)
    visit(TARGET)
    require(reachable == nodes, "provider graph includes an unreachable node")
    require(len(C["targets"]) == 1 and C["targets"][0]["module"] == TARGET,
            "current target selection differs")
    target = C["targets"][0]
    require(_normal(target["source"]) == _normal(plan["target"]["source"])
            and _normal(target["audit"]) == _normal(plan["target"]["audit"])
            and target["imports"] == plan["target"]["imports"]
            and target["full_theorem_assertions"] == 1
            and target["definition_signatures"] == 1
            and target["definition_body_assertions"] == 1,
            "current target public scope differs")

    require(set(C["retained_acceptances"]) == set(PARENTS),
            "two appended accepted parent bindings differ")
    for module, (tag, full, predicates, endpoints) in PARENTS.items():
        row, e = plan["providers"][module], C["retained_acceptances"][module]
        parent_root = authority_binding["exact_parent_roots"][tag]
        copied = {}
        for entry in e["files"]:
            relative = entry["relative_path"]
            require(relative.startswith(parent_root + "/")
                    and relative not in copied,
                    "parent copied-file path is outside its root or duplicated")
            copied[relative] = entry
            read(entry)
        def copied_ref(key, expected):
            ref = e[key]
            require(ref["relative_path"] in copied
                    and _normal(copied[ref["relative_path"]]) == _normal(ref),
                    "parent evidence pointer is absent from copied files")
            return load(ref, expected)
        def require_copied_body(expected):
            found = [ref for ref in copied.values()
                     if _normal(ref) == _normal(expected)]
            require(found, "exact parent source/audit copy is absent")
            read(found[0], expected)
        q = copied_ref("outcome", row["evidence"]["outcome"])
        registry = copied_ref("registry", row["evidence"]["registry"])
        done = copied_ref("completion", row["evidence"]["completion"])
        parentC = load(file_ref(parent_root + "/controls/config.json", q["contract"]))
        parentM = load(file_ref(parent_root + "/controls/manifest.json",
                               q["control_manifest"]))
        parentMF = {r["relative_path"]: r for r in parentM["files"]}
        require(len(parentMF) == len(parentM["files"]),
                "parent original manifest has duplicate paths")
        require_copied_body(row["source"])
        require_copied_body(row["audit"])
        require(_normal(e["audit"]) == _normal(row["audit"]),
                "retained full-audit pin differs")
        require(_normal(parentMF["controls/" + Path(q["runner"]["path"]).name])
                == _normal(q["runner"])
                and _normal(parentMF["input/runtime_readiness.json"])
                == _normal(q["runtime_readiness"]),
                "original runner/readiness manifest metadata differs")
        require(set(registry) == {module}
                and registry[module] == row["original_accepted_record"],
                "original parent registry differs")
        require(q["module"] == module and q["status"] == "SCOPED_RESEARCH_ACCEPTANCE"
                and q["all_actions"] == 4 and q["imports"] == row["imports"],
                "original parent acceptance is incomplete")
        for kind in ("source", "audit", "object"):
            require(_normal(q[kind]) == _normal(row[kind])
                    == _normal(registry[module][kind]),
                    "parent source/audit/object tuple differs")
        require(len(parentC["targets"]) == 1
                and parentC["targets"][0]["module"] == module,
                "original parent target selection differs")
        pt = parentC["targets"][0]
        require(_normal(pt["source"]) == _normal(q["source"])
                and _normal(pt["audit"]) == _normal(q["audit"])
                and pt["imports"] == row["imports"],
                "parent target contract source/audit/imports differ")
        require(_normal(parentMF["controls/config.json"]) == _normal(q["contract"])
                and _normal(parentMF[pt["source_path"]]) == _normal(q["source"])
                and _normal(parentMF[pt["audit_path"]]) == _normal(q["audit"]),
                "parent frozen manifest target binding differs")
        require(parentC["runtime"] == q["runtime"] == plan["runtime"]
                and parentC["limits"] == plan["limits"]
                and parentC["allowed_axioms"] == plan["allowed_axioms"],
                "parent runtime/resources/axioms differ")
        require(done["status"] == "SCOPED_RESEARCH_ACCEPTANCE"
                and done["targets"] == [module]
                and done["successful_proof_actions"] == 4
                and _normal(done["accepted_registry"]) == _normal(e["registry"])
                and _normal(done["control_manifest"]) == _normal(q["control_manifest"]),
                "original completion does not bind registry/manifest")
        require(q["full_theorem_assertions"] == done["full_theorem_assertions"]
                == pt["full_theorem_assertions"] == full
                and q["definition_signatures"] == done["definition_signatures"]
                == pt["definition_signatures"] == predicates
                and done["definition_body_assertions"]
                == pt["definition_body_assertions"] == predicates
                and q["axiom_endpoint_count"] == done["axiom_endpoint_count"]
                == endpoints, "original full type/predicate counts differ")
        require(q["theorem_endpoints"] == pt["theorem_endpoints"]
                and q["definition_endpoints"] == pt["definition_endpoints"]
                and set(q["axioms"]) == set(pt["endpoints"])
                and q["axioms"] == registry[module]["axioms"]
                and all(set(xs) <= set(plan["allowed_axioms"])
                        for xs in q["axioms"].values()),
                "original endpoint/axiom contract differs")
        require(tuple(x["name"] for x in q["actions"]) == ACTIONS
                and len(e["actions"]) == 4,
                "original four action ordering differs")
        for old, slot in zip(q["actions"], e["actions"]):
            for key in ("record", "log"):
                require(slot[key]["relative_path"] in copied
                        and _normal(copied[slot[key]["relative_path"]])
                        == _normal(slot[key]),
                        "original action file is absent from copied-file bindings")
            record = load(slot["record"])
            log = read(slot["log"])
            require(record == old and hashlib.sha256(log).hexdigest()
                    == old["log_sha256"] == slot["log"]["sha256"],
                    "original whole action JSON/log does not match outcome")
            require(old["status"] == "passed" and old["exit_code"] == 0
                    and old["wall_timeout"] is False
                    and old["cpu_limit_seconds"] == old["wall_limit_seconds"] == 1200
                    and old["address_space_limit_bytes"] == 8589934592
                    and old["LEAN_NUM_THREADS"] == "1",
                    "original action result or resource limits differ")
        strict, replay, imported, full_audit = q["actions"]
        require(strict["command"][0] == parentC["runtime_paths"]["compiler"]
                and "-j1" in strict["command"]
                and "-DwarningAsError=true" in strict["command"]
                and "-o" in strict["command"]
                and strict["command"][strict["command"].index("-o")+1]
                    == q["object"]["path"]
                and replay["command"] == [parentC["runtime_paths"]["checker"], module],
                "original strict or same-object replay command differs")
        require(all(x["command"][0] == parentC["runtime_paths"]["compiler"]
                    and "-j1" in x["command"]
                    and "-DwarningAsError=true" in x["command"]
                    for x in (imported, full_audit)),
                "original audit invocation contract differs")
        require(q["accepted_dependency_compilation"] is False
                and q["accepted_dependency_replay"] is False
                and done["accepted_dependency_compilations"] == 0
                and done["accepted_dependency_replays"] == 0,
                "original accepted-provider boundary was upgraded")

    return {"status": "EXACT124_PROVIDER_AUTHORITY_VERIFIED_READ_ONLY",
            "base_providers": 122, "identical_second_subset": 97,
            "added_accepted_parents": sorted(PARENTS), "providers": 124,
            "graph_nodes": 125, "native_calls": 0, "provider_replays": 0,
            "provider_rebuilds": 0, "historical_fourth_gate_imputed": False}
