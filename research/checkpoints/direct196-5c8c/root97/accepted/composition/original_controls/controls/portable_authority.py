"""Exact129 authority: literal126 helper plus three accepted supplier records.

Read-only evidence and byte checks. No historical controller is imported and no
Lean/checker, provider rebuild, replay, download or file write is performed here.
The inherited helper is authenticated before its definitions are loaded.
"""
import copy
import json
from pathlib import Path

TARGET = "P196.Direct196Overflow.BFifteenEightSixteenSixteenReturn"
AUTHORITY_SCHEMA = "p196.fifteen-eight-sixteen-sixteen.portable129-authority.v1"
BINDING_SCHEMA = "p196.fifteen-eight-sixteen-sixteen.accepted129-binding.v1"
FIXED = {
    "helper": {
        "bytes": 4956,
        "sha256": "4e444c356cce2bdd4bff8d0b3374b8dfcc2b1ba7181cc0b1a9c82efce6a3ef13",
        "git_blob": "5402da52649ae9d99163dcc338c4620359ebefa7"
    },
    "inventory": {
        "bytes": 687383,
        "sha256": "bd7d4d037a82595a0aa29f388b369e106c28881a07c3cf9d3bbc361bc031f069",
        "git_blob": "b666929d8644b6fef930c6cae09a0d1fc68dcff7"
    },
    "plan": {
        "bytes": 737217,
        "sha256": "4cf3cb7c324d7de370da606955882c7f2289dbf8952102895514f0f59cc016ff",
        "git_blob": "f9689817077cd4fe8a78a850c9e7f2fac1f8ae42"
    },
    "target_source": {
        "bytes": 7527,
        "sha256": "cc825e6daffd05cd0a2763f1b604d5b25bffd3bc4f9bdfe6d2e9d9175efaa664",
        "git_blob": "c12137399eab2568d8393e911618de26047e6349"
    },
    "target_audit": {
        "bytes": 25991,
        "sha256": "116201bd07a17c009e470171854968ccef92536da9cb4d8b45de5bde9db402b4",
        "git_blob": "fe7ebe0b623d29d6144706f788a7e386c01d5dd1"
    }
}
SPECS = {
    "P196.Direct196Overflow.BFifteenEightFamilyReturn": {
        "outcome": {
            "bytes": 12714,
            "sha256": "2f8abead1d0612ef7fd30bcc5b901602c45e40662825a67d539a9168a28207b7",
            "git_blob": "de9c1c73221a9654dd5627ea95e1809a18f81a7d"
        },
        "registry": {
            "bytes": 2318,
            "sha256": "aaa80f9f37526962454b4c1ade939875ecac1977b175bcdbebe5c56cbc444c28",
            "git_blob": "00ffcde3d203c62b8454e97206764048b9f1e392"
        },
        "completion": {
            "bytes": 1154,
            "sha256": "c18535bb04c4fd27ecaa750b4228e73211a13ead707fc7a19de5d9b6a15fbc52",
            "git_blob": "fbe0405719275d073ab67e3914e78e50a9161ccc"
        },
        "outcome_schema": "p196.fifteen-eight-family-portable-native.v1",
        "full_theorem_assertions": 4,
        "definition_signatures": 2,
        "definition_body_assertions": 2,
        "axiom_endpoint_count": 6,
        "original_provider_counters": {
            "active_provider_count": 97,
            "historical_provider_count": 84,
            "additional_historical_provider_count": 13,
            "retained_native_provider_count": 0
        }
    },
    "P196.Direct196Overflow.BSixteenSevenZero": {
        "outcome": {
            "bytes": 12244,
            "sha256": "c724e14b044063e63885841aaa66eb00c3215690b5b63b69ba4ca427463b4d11",
            "git_blob": "9cd3868010123e21ec2a65f7be4392121ac65c70"
        },
        "registry": {
            "bytes": 2242,
            "sha256": "498fa2ad3b6981ae5a97b01d9b73c49b5f412e0f17bdb0e1905ca88bfc5f760a",
            "git_blob": "2e0ed2b954f05f282f8828895dbf36f903aa5f03"
        },
        "completion": {
            "bytes": 1140,
            "sha256": "560a1bb0a8a53efa3756ca6a506ef7bf2d9f86b37e282b896cad84a82808e830",
            "git_blob": "98fe1c18404c7b29b50cd3f9bf76bdd3f4b37598"
        },
        "outcome_schema": "p196.sixteen-seven-zero-portable-native.v2",
        "full_theorem_assertions": 5,
        "definition_signatures": 0,
        "definition_body_assertions": 0,
        "axiom_endpoint_count": 5,
        "original_provider_counters": {
            "active_provider_count": 125,
            "historical_provider_count": 84,
            "additional_historical_provider_count": 42,
            "retained_native_provider_count": 0
        }
    },
    "P196.Direct196Overflow.BSixteenSixteenReturn": {
        "outcome": {
            "bytes": 12123,
            "sha256": "069912357404bf5f897b5e09d9db35d3982cc0fe2a28f8d75bc322d161d9d492",
            "git_blob": "ae69beecb3a6e748ed9feb6d5dec63a3819f3b65"
        },
        "registry": {
            "bytes": 2082,
            "sha256": "882c35da7944a7a6034c889881a861562030fc13bef47476cb929a71fdf3995e",
            "git_blob": "3ec64fac7b7d0600cde8e0c90807b513a3ef3d17"
        },
        "completion": {
            "bytes": 1148,
            "sha256": "6e7cf273ce09196c1349468357ebe83911cfad3044c159e98e49a03fff72c00d",
            "git_blob": "250dc133a2c916a0eb2156937069024d0bfcde1f"
        },
        "outcome_schema": "p196.sixteen-sixteen-portable-native.v2",
        "full_theorem_assertions": 3,
        "definition_signatures": 2,
        "definition_body_assertions": 2,
        "axiom_endpoint_count": 5,
        "original_provider_counters": {
            "active_provider_count": 126,
            "historical_provider_count": 84,
            "additional_historical_provider_count": 42,
            "retained_native_provider_count": 0
        }
    }
}
SUPPLIERS = tuple(SPECS)
ACTION_NAMES = (
    "strict-build", "official-same-object-replay",
    "imported-axiom-audit", "full-type-audit",
)

def _identity(row):
    return (row["bytes"], row["sha256"], row.get("git_blob", row.get("blob")))


def verify_portable_authority(C, P, P120, PORT, OLD, W, R, L, K,
                              exact, need, sha, pin):
    """Verify inherited authority unchanged, then the three accepted extensions."""
    W = Path(W)
    root = W.resolve(strict=True)

    def read_record(row, label, fixed=None):
        rel = row.get("relative_path")
        need(isinstance(rel, str) and bool(rel), label + ": missing relative path")
        path = Path(rel)
        need(not path.is_absolute() and ".." not in path.parts,
             label + ": path must remain inside the owned context")
        cursor = W
        for part in path.parts:
            cursor = cursor / part
            need(not cursor.is_symlink(), label + ": symlink is not an exact file")
        need(cursor.is_file() and cursor.resolve(strict=True).is_relative_to(root),
             label + ": copied regular file is missing")
        body = cursor.read_bytes()
        exact(body, row)
        if fixed is not None:
            need(_identity(row) == _identity(fixed), label + ": selected identity differs")
            exact(body, fixed)
        return body

    def read_json(row, label, fixed=None):
        return json.loads(read_record(row, label, fixed))

    a = C["portable_recovery_authority"]
    need(a["schema"] == AUTHORITY_SCHEMA,
         "portable129 authority schema differs")
    need(a["accepted126_inventory"]["relative_path"] == "input/accepted126.json",
         "base126 inventory path differs")
    base = read_json(a["accepted126_inventory"], "accepted126 inventory",
                     FIXED["inventory"])
    need(len(base["providers"]) == 126, "accepted126 inventory count differs")

    # Hash the exact helper before executing its definitions. No historical
    # controller is imported and the supplied C is never changed.
    helper_row = dict(FIXED["helper"],
                      relative_path="controls/portable126_authority.py")
    helper_body = read_record(helper_row, "literal portable126 helper", FIXED["helper"])
    helper_name = str(W / helper_row["relative_path"])
    namespace = {"__name__": "_p196_composition_portable126", "__file__": helper_name}
    exec(compile(helper_body, helper_name, "exec"), namespace)
    verify126 = namespace["verify_portable_authority"]
    C126 = copy.deepcopy(C)
    C126["portable_recovery_authority"] = copy.deepcopy(a["base126_authority"])
    C126["retained_acceptances"] = {}
    verify126(C126, base, P120, PORT, OLD, W, R, L, K,
              exact, need, sha, pin)

    binding = read_json(a["accepted129_binding"], "accepted129 binding")
    need(binding["schema"] == BINDING_SCHEMA and binding["target"] == TARGET,
         "accepted129 binding target differs")
    plan = read_json(binding["plan"], "frozen composition plan", FIXED["plan"])
    need(plan["module"] == TARGET and plan["provider_count"] == 129
         and plan["p196_graph_nodes"] == 130, "composition129/130 scope differs")
    need(plan["imports"] == list(SUPPLIERS)
         and set(P["providers"]) == set(base["providers"]) | set(SUPPLIERS)
         and len(P["providers"]) == 129,
         "the exact three accepted additions differ")
    need(P["providers"] == plan["providers"]
         and all(P["providers"][n] == p for n, p in base["providers"].items()),
         "selected or inherited provider record changed")
    need(plan["accepted_provider_rebuilds"] == plan["accepted_provider_replays"] == 0
         and plan["historical_fourth_gate_imputed"] is False
         and plan["canonical_adoption_imputed"] is False,
         "composition plan altered original qualifications")
    need(_identity(plan["source"]) == _identity(FIXED["target_source"])
         and _identity(plan["audit"]) == _identity(FIXED["target_audit"]),
         "composition source or audit identity differs")

    graph = {n: row["imports"] for n, row in P["providers"].items()}
    graph[TARGET] = plan["imports"]
    need(plan["graph"] == graph and len(graph) == 130,
         "composition import graph differs")
    need(P["topological_order"] == plan["topological_order"],
         "selected topological order differs from the frozen plan")
    order = plan["topological_order"]
    need(len(order) == len(set(order)) == 129 and set(order) == set(P["providers"]),
         "provider topological order is incomplete")
    positions = {n: i for i, n in enumerate(order)}
    visiting, visited, standard = set(), set(), set()

    def visit(name):
        if name not in graph:
            root_name = name.split(".", 1)[0]
            need(root_name in {"Lean", "Std"}, "unselected import: " + name)
            standard.add(root_name)
            return
        need(name not in visiting, "cycle in the frozen composition graph")
        if name in visited:
            return
        visiting.add(name)
        for dependency in graph[name]:
            if name != TARGET and dependency in positions:
                need(positions[dependency] < positions[name],
                     "provider order violates an import dependency")
            visit(dependency)
        visiting.remove(name)
        visited.add(name)

    visit(TARGET)
    need(visited == set(graph) and len(visited) == 130
         and standard == set(plan["standard_runtime_roots"]) == {"Lean", "Std"},
         "composition graph is not the exact minimal129/130 closure")
    need(set(binding["suppliers"]) == set(SUPPLIERS)
         and set(C["retained_acceptances"]) == set(SUPPLIERS),
         "unselected retained native supplier introduced")
    need(C["runtime"] == base["runtime"]
         and C["limits"] == base["limits"]
         == {"seconds_per_action": 1200, "address_space_bytes": 8589934592, "threads": 1},
         "selected runtime or resource limits differ")
    need(set(C["allowed_axioms"]) == set(base["allowed_axioms"])
         == {"propext", "Classical.choice", "Quot.sound"},
         "allowed axiom set differs")

    for module in SUPPLIERS:
        spec = SPECS[module]
        b = binding["suppliers"][module]
        selected = P["providers"][module]
        added = plan["current_accepted_additions"][module]
        need(b["module"] == module, "supplier binding module differs")
        outcome = read_json(b["original_outcome"], module + " original outcome", spec["outcome"])
        registry = read_json(b["original_registry"], module + " original registry", spec["registry"])
        completion = read_json(b["original_completion"], module + " original completion", spec["completion"])
        need(outcome["schema"] == spec["outcome_schema"]
             and outcome["status"] == "SCOPED_RESEARCH_ACCEPTANCE"
             and outcome["module"] == module and outcome["all_actions"] == 4,
             module + ": original four-gate acceptance differs")
        need(set(registry) == {module}, module + ": original registry scope differs")
        record = registry[module]
        need(_identity(selected["outcome"]) == _identity(added["outcome"])
             == _identity(spec["outcome"]) and added["all_actions"] == 4,
             module + ": frozen outcome identity differs")
        need(selected["origin"] == "CURRENT_SCOPED_RESEARCH_FOUR_GATE_ACCEPTANCE"
             and selected["retained_status"] == "SCOPED_RESEARCH_ACCEPTANCE"
             and selected["accepted_provider_rebuilds"] == selected["accepted_provider_replays"] == 0,
             module + ": selected qualification differs")
        for kind in ("source", "audit", "object"):
            need(selected[kind] == outcome[kind] == record[kind]
                 and _identity(added[kind]) == _identity(outcome[kind]),
                 module + ": original " + kind + " tuple changed")
            read_record(b[kind], module + " copied " + kind, outcome[kind])
        need(b["original_source"] == outcome["source"]
             and b["original_object"] == outcome["object"],
             module + ": original source/object locator changed")
        module_path = module.replace(".", "/")
        need(b["stage_source"]["relative_path"] == "stage/sources/" + module_path + ".lean"
             and b["object"]["relative_path"] == "stage/lib/" + module_path + ".olean",
             module + ": canonical staged paths differ")
        read_record(b["stage_source"], module + " staged source", outcome["source"])
        need(selected["imports"] == outcome["imports"],
             module + ": accepted source import tuple differs")
        need(record["outcome"] == str(Path(outcome["actions"][0]["log"]).with_name("outcome.json")),
             module + ": original registry outcome locator differs")
        for copied_name, original_name in (
                ("config", "contract"), ("manifest", "control_manifest"),
                ("runner", "runner"), ("readiness", "runtime_readiness")):
            read_record(b["original_controls"][copied_name],
                        module + " copied original " + copied_name, outcome[original_name])
        need(outcome["runtime"] == C["runtime"],
             module + ": original runtime differs from the selected runtime")
        need(completion["status"] == "SCOPED_RESEARCH_ACCEPTANCE"
             and completion["targets"] == [module]
             and completion["successful_proof_actions"] == 4,
             module + ": original completion differs")
        need(_identity(completion["accepted_registry"]) == _identity(spec["registry"])
             and completion["control_manifest"] == outcome["control_manifest"],
             module + ": completion authority join differs")
        for key in ("full_theorem_assertions", "definition_signatures", "axiom_endpoint_count"):
            need(selected[key] == outcome[key] == record[key] == completion[key] == spec[key],
                 module + ": " + key + " qualification differs")
        need(completion["definition_body_assertions"] == spec["definition_body_assertions"],
             module + ": original full predicate bodies differ")
        need(record["axioms"] == selected["axioms"] == outcome["axioms"],
             module + ": original axiom map differs")
        need(set(outcome["axioms"]) == set(outcome["endpoints"])
             and outcome["source_endpoints"] == outcome["endpoints"]
             and len(outcome["endpoints"]) == spec["axiom_endpoint_count"]
             and all(set(xs) <= set(C["allowed_axioms"]) for xs in outcome["axioms"].values()),
             module + ": original endpoint or axiom qualification differs")

        actions = outcome["actions"]
        copied = b["actions"]
        need(len(actions) == len(copied) == 4
             and tuple(x["name"] for x in actions) == ACTION_NAMES
             and tuple(x["name"] for x in copied) == ACTION_NAMES
             and selected["actions"] == actions,
             module + ": original action sequence differs")
        for action, item in zip(actions, copied):
            need(read_json(item["record"], module + " action " + action["name"]) == action,
                 module + ": original action record changed")
            need(item["log"]["sha256"] == action["log_sha256"],
                 module + ": original action/log identity differs")
            read_record(item["log"], module + " log " + action["name"])
            need(action["exit_code"] == 0 and action["status"] == "passed"
                 and action["wall_timeout"] is False,
                 module + ": an original gate did not pass")
            need(action["cpu_limit_seconds"] == action["wall_limit_seconds"] == 1200
                 and action["address_space_limit_bytes"] == 8589934592
                 and action["LEAN_NUM_THREADS"] == "1",
                 module + ": original gate limits differ")
        need(len({x["LEAN_PATH"] for x in actions}) == 1
             and actions[1]["command"][-1] == module
             and actions[0]["command"][-2] == outcome["object"]["path"],
             module + ": original same-object action binding differs")
        # Keep original counters verbatim; do not sum or rewrite their meanings.
        need(all(outcome[k] == value for k, value in spec["original_provider_counters"].items())
             and outcome["retained_provider_acceptances"] == {},
             module + ": original provider metadata differs")
        need(outcome["accepted_dependency_compilation"] is False
             and outcome["accepted_dependency_replay"] is False
             and outcome["old_intake_actions"] == 0
             and completion["accepted_dependency_compilations"] == 0
             and completion["accepted_dependency_replays"] == 0,
             module + ": reuse was converted to new provider proof work")
        need(outcome["p196_status"] == completion["p196_status"] == "UNDECIDED",
             module + ": scoped acceptance was promoted")
        need(C["retained_acceptances"][module] == b["original_outcome"],
             module + ": configured retained outcome binding differs")
