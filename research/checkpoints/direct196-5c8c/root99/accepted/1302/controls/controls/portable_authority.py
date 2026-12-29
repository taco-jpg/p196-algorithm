"""Read-only authority for the exact 126 historical providers plus accepted 1616.

The original portable126_authority.py remains byte-identical. This wrapper
loads only that helper, not any historical controller or runner. It validates
copied original evidence and exact current provider bytes; it never compiles,
replays, downloads, writes a file, or mutates the supplied configuration.
"""
import copy
import json
from pathlib import Path

MODULE = "P196.Direct196Overflow.BSixteenSixteenReturn"
TARGET = "P196.Direct196Overflow.BFourFourZeroTwoReturn"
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
        "bytes": 706423,
        "sha256": "2d2442d2cb3d170c074fa4063bae96d391bcf6a4f72ab8a61e39011c1feeaaa9",
        "git_blob": "9389d2b77bba70773be86bc9c3cf88754ac4f348"
    },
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
    "source": {
        "bytes": 32126,
        "sha256": "805bfa8159bb15570a399d3cdbeef1a1979b2d041c1b545766155b98d21d896a",
        "git_blob": "ea6e8904b49a4aee9108d8436873018ad73b8a88"
    },
    "audit": {
        "bytes": 6032,
        "sha256": "2bd5aa38b2948d7e0dd9e02ed96786f4200a933a1c3d4b6bfc5e613458f21fba",
        "git_blob": "49d57ea882e1d308551255c71bc6d6d0546b9518"
    },
    "object": {
        "bytes": 2828744,
        "sha256": "30215fe905b33608487b53ca6384c44446b626f8d5ee60a778285bdeb51d5f4f",
        "git_blob": "931b1e1e3804754f7c6d90ac45578a3229290975"
    }
}
ACTION_NAMES = (
    "strict-build", "official-same-object-replay",
    "imported-axiom-audit", "full-type-audit",
)


def _identity(row):
    return (row["bytes"], row["sha256"], row.get("git_blob", row.get("blob")))


def verify_portable_authority(C, P, P120, PORT, OLD, W, R, L, K,
                              exact, need, sha, pin):
    """Verify inherited authority unchanged, then the one accepted extension."""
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
    need(a["schema"] == "p196.44.portable127-authority.v1",
         "exact127 authority schema differs")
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
    namespace = {"__name__": "_p196_44_portable126", "__file__": helper_name}
    exec(compile(helper_body, helper_name, "exec"), namespace)
    verify126 = namespace["verify_portable_authority"]
    C126 = copy.deepcopy(C)
    C126["portable_recovery_authority"] = copy.deepcopy(a["base126_authority"])
    C126["retained_acceptances"] = {}
    verify126(C126, base, P120, PORT, OLD, W, R, L, K,
              exact, need, sha, pin)

    binding = read_json(a["accepted1616_binding"], "accepted1616 binding")
    need(binding["schema"] == "p196.44.accepted1616-binding.v1"
         and binding["module"] == MODULE, "accepted1616 binding scope differs")
    plan = read_json(binding["plan"], "original Root44 provider plan", FIXED["plan"])
    need(plan["provider_count"] == 127 and plan["p196_node_count"] == 128
         and plan["target"]["module"] == TARGET, "Root44 graph scope differs")
    need(plan["accepted_dependency_rebuilds"] == 0
         and plan["accepted_dependency_replays"] == 0,
         "Root44 provider plan contains proof work")
    need(_identity(plan["base_provider_selection"]) == _identity(FIXED["inventory"]),
         "Root44 original base126 inventory differs")
    need(len(P["providers"]) == 127
         and set(P["providers"]) == set(base["providers"]) | {MODULE},
         "exactly one accepted supplier must extend the126")
    need(all(P["providers"][name] == row for name, row in base["providers"].items()),
         "an inherited provider record changed")
    need(P["providers"] == plan["providers"], "Root44 selected provider records differ")
    selected = P["providers"][MODULE]
    evidence = selected["evidence"]

    outcome = read_json(binding["original_outcome"], "original accepted1616 outcome",
                        FIXED["outcome"])
    registry = read_json(binding["original_registry"], "original accepted1616 registry",
                         FIXED["registry"])
    completion = read_json(binding["original_completion"], "original1616 completion",
                           FIXED["completion"])
    for key, field in (("outcome", "outcome"), ("registry", "accepted_registry"),
                       ("completion", "completion")):
        need(_identity(evidence[field]) == _identity(FIXED[key]),
             "Root44 " + key + " authority differs")
    need(outcome["schema"] == "p196.sixteen-sixteen-portable-native.v2"
         and outcome["status"] == "SCOPED_RESEARCH_ACCEPTANCE"
         and outcome["module"] == MODULE and outcome["all_actions"] == 4,
         "the original1616 result is not its complete four-gate acceptance")
    need(set(registry) == {MODULE}, "original1616 registry scope differs")
    record = registry[MODULE]
    for key in ("source", "object"):
        need(selected[key] == outcome[key] == record[key],
             "original1616 " + key + " record changed")
        need(binding["original_" + key] == outcome[key],
             "binding changed an original1616 " + key + " locator")
        need(_identity(outcome[key]) == _identity(FIXED[key]),
             "original1616 " + key + " identity differs")
        read_record(binding[key], "current exact1616 " + key, FIXED[key])
    read_record(binding["stage_source"], "staged exact1616 source", FIXED["source"])
    need(binding["stage_source"]["relative_path"] ==
         "stage/sources/P196/Direct196Overflow/BSixteenSixteenReturn.lean"
         and binding["object"]["relative_path"] ==
         "stage/lib/P196/Direct196Overflow/BSixteenSixteenReturn.olean",
         "current1616 canonical stage paths differ")
    need(record["audit"] == outcome["audit"]
         and _identity(outcome["audit"]) == _identity(FIXED["audit"]),
         "accepted1616 audit identity differs")
    read_record(binding["audit"], "copied original1616 full3 audit", FIXED["audit"])
    need(selected["imports"] == outcome["imports"]
         and selected["local_source"] == outcome["source"]
         and selected["local_object"] == outcome["object"],
         "accepted1616 original import/local locator tuple differs")
    need(record["outcome"] == evidence["outcome"]["path"],
         "original1616 registry outcome locator changed")
    need(_identity(outcome["input_closure"]) == _identity(FIXED["inventory"]),
         "accepted1616 original input closure differs")
    for copied_name, original_name in (
            ("config", "contract"), ("manifest", "control_manifest"),
            ("runner", "runner"), ("readiness", "runtime_readiness")):
        read_record(binding["original_controls"][copied_name],
                    "copied original1616 " + copied_name, outcome[original_name])
    need(C["runtime"] == outcome["runtime"] == plan["runtime"],
         "accepted1616 runtime differs from the selected runtime")
    need(C["limits"] == plan["limits"]
         == {"seconds_per_action": 1200, "address_space_bytes": 8589934592, "threads": 1},
         "selected resource limits differ")
    need(set(C["allowed_axioms"]) == set(plan["allowed_axioms"])
         == {"propext", "Classical.choice", "Quot.sound"},
         "allowed axiom set differs")

    need(completion["status"] == "SCOPED_RESEARCH_ACCEPTANCE"
         and completion["targets"] == [MODULE]
         and completion["successful_proof_actions"] == 4,
         "original1616 completion differs")
    need(_identity(completion["accepted_registry"]) == _identity(FIXED["registry"])
         and completion["control_manifest"] == outcome["control_manifest"],
         "original1616 completion authority join differs")
    for key, count in (("full_theorem_assertions", 3), ("definition_signatures", 2),
                       ("axiom_endpoint_count", 5)):
        need(record[key] == outcome[key] == completion[key] == count,
             "original1616 " + key + " differs")
    need(completion["definition_body_assertions"] == evidence["definition_body_assertions"] == 2,
         "original1616 full predicate bodies differ")
    need(evidence["full_theorem_assertions"] == 3 and evidence["definition_signatures"] == 2,
         "Root44 accepted1616 full-type qualification differs")
    need(record["axioms"] == evidence["axioms"] == outcome["axioms"],
         "original1616 axiom map differs")
    need(set(outcome["axioms"]) == set(outcome["endpoints"])
         and outcome["source_endpoints"] == outcome["endpoints"]
         and len(outcome["endpoints"]) == 5
         and all(set(v) <= set(C["allowed_axioms"]) for v in outcome["axioms"].values()),
         "original1616 endpoint or axiom qualification differs")

    actions = outcome["actions"]
    need(len(actions) == 4 and tuple(x["name"] for x in actions) == ACTION_NAMES
         and evidence["gate_actions"] == actions, "original1616 actions differ")
    copied = binding["actions"]
    need(len(copied) == 4 and tuple(x["name"] for x in copied) == ACTION_NAMES,
         "copied original1616 action sequence differs")
    for action, item in zip(actions, copied):
        need(read_json(item["record"], "original action " + action["name"]) == action,
             "an original1616 action record changed")
        need(item["log"]["sha256"] == action["log_sha256"],
             "original1616 action/log identity differs")
        read_record(item["log"], "original log " + action["name"])
        need(action["exit_code"] == 0 and action["status"] == "passed"
             and action["wall_timeout"] is False,
             "an original1616 gate did not pass")
        need(action["cpu_limit_seconds"] == action["wall_limit_seconds"] == 1200
             and action["address_space_limit_bytes"] == 8589934592
             and action["LEAN_NUM_THREADS"] == "1",
             "original1616 gate limits differ")
    need(actions[0]["LEAN_PATH"] == actions[1]["LEAN_PATH"]
         == actions[2]["LEAN_PATH"] == actions[3]["LEAN_PATH"]
         and actions[1]["command"][-1] == MODULE,
         "original1616 replay was not the selected same-library module")

    need(outcome["active_provider_count"] == 126
         and outcome["historical_provider_count"] == 84
         and outcome["additional_historical_provider_count"] == 42
         and outcome["retained_native_provider_count"] == 0
         and outcome["retained_provider_acceptances"] == {},
         "original1616 provider scope differs")
    need(outcome["accepted_dependency_compilation"] is False
         and outcome["accepted_dependency_replay"] is False
         and outcome["old_intake_actions"] == 0
         and completion["accepted_dependency_compilations"] == 0
         and completion["accepted_dependency_replays"] == 0
         and evidence["new_compilation"] is False and evidence["new_replay"] is False,
         "accepted1616 reuse was converted to new provider proof work")
    need(outcome["p196_status"] == completion["p196_status"] == "UNDECIDED",
         "accepted1616 scope was promoted")

    # Only the copied original outcome is recorded as the new retained entry.
    # The inherited helper saw a separate empty retained registry in C126.
    need(set(C["retained_acceptances"]) == {MODULE},
         "unselected retained native supplier introduced")
    need(C["retained_acceptances"][MODULE] == binding["original_outcome"],
         "configured retained1616 outcome binding differs")
