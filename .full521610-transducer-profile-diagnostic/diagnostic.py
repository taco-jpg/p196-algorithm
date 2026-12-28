#!/usr/bin/env python3
"""One fixed Transducer with synchronous elaboration, two commands, one shared deadline; diagnostic output only."""
from __future__ import annotations
import argparse
import base64
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import selectors
import shutil
import signal
import stat
import subprocess
import tempfile
import sys
import time
import urllib.error
import urllib.request

HERE = Path(__file__).resolve().parent
def module(name):
    spec = importlib.util.spec_from_file_location(name, HERE / (name + ".py"))
    value = importlib.util.module_from_spec(spec)
    sys.modules[name] = value
    spec.loader.exec_module(value)
    return value

C = module("cache_reader")
L = module("cache_census")
R = module("run_phase")
POLICY_IMPORT_DEPENDENCY = module("compiler_policy_transition")
P = module("prepare_runtime")
FIXED = json.loads("{\"actor_id\":\"128518157\",\"argv\":[\"__P196_PYTHON_REALPATH__\",\"-I\",\"-B\",\"__P196_CONTROL__/diagnostic.py\",\"profile\"],\"assembly_fence\":23,\"build_mode\":\"FRESH_EMPTY_PROJECT_OUTPUT_NO_CACHE\",\"candidate_commit\":\"e3a2cdb0388594ff6dc33d97992de6e13c8ba341\",\"candidate_tree\":\"05ab6a57b953374d09be4999a0be2e303f21918e\",\"compiler_policy\":{\"checker_argv_prefix\":[],\"competing_thread_options\":\"rejected-before-native\",\"compiler_argv_prefix\":[\"-j1\"],\"policy_id\":\"lean419-compiler-explicit-j1-v1\",\"runtime_preparer_sha256\":\"9f222bf375eba60a203dafec1dcf8ae27b117c89d60783e952eaa5303b9c2087\",\"schema_version\":1,\"wrapper_template_sha256\":\"318e6a103bbbd71907e7fd4078fc8c719248b119312f6a020b82d7e4570a4554\"},\"current_source_selection\":{\"kind\":\"complete exact seven-path readback at fixed current candidate\",\"repository\":\"taco-jpg/p196-algorithm\",\"commit\":\"e3a2cdb0388594ff6dc33d97992de6e13c8ba341\",\"tree\":\"05ab6a57b953374d09be4999a0be2e303f21918e\",\"project_source_bodies\":4,\"project_source_bytes\":1684825,\"configuration_bodies\":3,\"source_status\":\"Separately preserved one-line Elab.async false target candidate; all theorem bodies, three dependency bodies and configurations exact; current diagnostic unrun.\",\"actual_native_outcome\":null},\"custody_branch\":\"maintenance/full521610-transducer-sync-data301-f23-f25-r1\",\"diagnostic_qualification\":\"One exact Transducer target with the separately preserved 28-byte file-local Elab.async false option and three unchanged exact local project dependencies. Two explicitly ordered project commands share one outer1230-second deadline. A failed dependency command prevents the profiled target. Complete failure output is diagnostic custody only; overflow, missing EOF, interruption or timeout cannot become a successful compile. All public source statements and compiler/runtime/resource policies stay unchanged. No reusable project cache is admitted.\",\"expected_parent\":\"a711a8dfb87026d6813a09468bb97ff280ba91d2\",\"fresh_build_policy\":{\"build_directory\":\"build\",\"external_packages\":0,\"fallback\":false,\"forbidden_metadata\":[\"kernel-replay-ok.json\",\"p196-runtime-binding.json\",\"p196-final-source-cache.json\"],\"full_runtime_or_replay_credit\":false,\"initial_directories\":[\".\",\"build\"],\"initial_files\":0,\"max_directories\":65536,\"max_file_bytes\":2147483648,\"max_files\":65536,\"max_path_bytes\":4096,\"max_total_bytes\":68719476736,\"old_project_artifacts_allowed\":false,\"output_root\":\"lean/.lake\",\"project_compiled_suffixes\":[\".olean\",\".ilean\"],\"restore\":false,\"save\":false},\"full_native_acceptance\":false,\"git_source_read\":{\"cause_of_predecessor_failure\":\"OBSERVED_R2_STATUS_RC128_THREADED_LSTAT_ERROR; UNDERLYING_OS_CAUSE_UNDETERMINED\",\"combined_complete_stream_bytes\":262144,\"kill_wait_seconds\":5,\"packed_limit_bytes\":67108864,\"packed_window_bytes\":16777216,\"per_command_seconds\":30,\"phase_stream_prefix\":\"P196_DIAGNOSTIC_GIT_V1 \",\"preload_index\":false},\"historical_complete_sources\":{\"bytes\":847193,\"git_blob\":\"b82e96ac81674aea79581b298b031e244aeca97e\",\"sha256\":\"6cfc88e6849eae45a804e7b2c8efee3a69f77c0d5c8e7ceb20f5aee47f651ba7\"},\"historical_selected_subjects\":{\"bytes\":7231,\"git_blob\":\"b2ce11a2cd88706a5c70061fd512d2ef89101991\",\"sha256\":\"b543d6008cf44d460dcdcb175e1b481a0d4feabd4ecc3f58208bbb471c9ba5ba\"},\"inherited_replay_credit\":0,\"lean_commit\":\"6caaee842e9495688c1567e78c0e68dbb96942aa\",\"max_attempt\":1,\"max_project_commands\":2,\"native_lean\":{\"bytes\":8880,\"sha256\":\"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023\"},\"no_cache_save\":true,\"no_clean\":true,\"no_force_rebuild\":true,\"official_replays\":0,\"phase\":\"diagnostic-profiled-transducer\",\"phase_runner\":{\"bytes\":15646,\"git_blob\":\"97178672b32b88ac5ccc8b5c1aa600fdd5b7b4a4\",\"sha256\":\"f15a65ac32846a44d4f92473b71b5e45df252990376da00ab9462e08ffebe429\"},\"phase_timeout_seconds\":1230,\"pinned_diagnostic_analysis\":{\"bytes\":50071,\"git_blob\":\"00bc47ab0f5b3418cc1b3b6d7f12d0c52caa3259\",\"sha256\":\"78df8d5c77c2eb99f68d9e1afe84df6a90925a44570d73025526acdd8702b95f\"},\"preparer\":{\"bytes\":22094,\"git_blob\":\"2e73a5e2d6cdee3783c27d627eae41cb9ade67d7\",\"sha256\":\"9f222bf375eba60a203dafec1dcf8ae27b117c89d60783e952eaa5303b9c2087\"},\"previous_seventeen_failure\":{\"controller\":\"097bb0e423f5953695a12f04690f7c3502c62a00\",\"historical_context\":{\"DATA_commit\":\"d4f7b6b1aa4192b2aca40c9f1410a2ea211928c2\",\"DATA_tree\":\"efc309ae782107e8f62749ddfe0c584adadb78bf\",\"attempt\":1,\"compiler_stream\":{\"bytes\":56031,\"git_blob\":\"fd6fd79eb06e0a846403a6d2a09f54896a19fd88\",\"sha256\":\"5d50fb95be38215618bfe351d306501bf5f791dd4593882be948d1ba58da6fb1\"},\"controller\":\"097bb0e423f5953695a12f04690f7c3502c62a00\",\"independent_DATA_review\":{\"bytes\":10931,\"git_blob\":\"2386c4a1109062d986f2a9d16a44206701c60765\",\"sha256\":\"48e19383a51dc54718a640d0d89763fb7f54e05154649811e9a4d5a64bda36cd\"},\"original_budget\":\"LOG1/ZIP0 CLOSED\",\"phase\":{\"bytes\":3061,\"git_blob\":\"4227dc344e03c38e2f363f1bd6265d0d79682ea5\",\"sha256\":\"7540fa096078c9bd8de7352cead58df0b8c93500297fdce43d0fded6dbfa6120\"},\"run_id\":52249619891,\"source_packet\":{\"bytes\":2660942,\"git_blob\":\"5fa1b5be00f4a4250dcc9c5e092abb15d2123cbf\",\"sha256\":\"30a08ab24b3e0584c51182972f3f09bb5ba6b21a91f0a2f7ea781e778a034233\"}}},\"project_configuration\":{\"lean/lake-manifest.json\":{\"bytes\":110,\"git_blob\":\"19485dc48aa0645b1ff30ed261b6d5c4eafdd19e\",\"sha256\":\"93f51e0e533f935c6b2cace71b8de50ba507f5b8608b8373b84c226067ad3331\"},\"lean/lakefile.toml\":{\"bytes\":105,\"git_blob\":\"c042d94099d3a864983ba27e588b25363f244414\",\"sha256\":\"e9ea9a8bac505b92328460ea6d2c7dd9faf7266aeeef5768f5afb087c0db1647\"},\"lean/lean-toolchain\":{\"bytes\":25,\"git_blob\":\"7aca1d8a939cc24c413eddd793671cdce7070b74\",\"sha256\":\"55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea\"}},\"ref\":\"refs/heads/maintenance/subject-migration-final-b1e-j1-f16-20261226-r1\",\"repository\":\"taco-jpg/p196-algorithm\",\"retained_compiler_native\":{\"bytes\":8880,\"mode\":\"0o755\",\"path\":\"/home/runner/work/_temp/p196-final-elan/toolchains/leanprover--lean4---v4.19.0/bin/lean.p196-native-v419\",\"sha256\":\"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023\"},\"retained_compiler_wrapper\":{\"bytes\":2066,\"mode\":\"0o755\",\"path\":\"/home/runner/work/_temp/p196-final-elan/toolchains/leanprover--lean4---v4.19.0/bin/lean\",\"sha256\":\"433d77a406ac94efe0b0f69709ab4cdc9b0f3878783947abc45b80cd3b8643c2\"},\"root_agent\":301,\"runtime_scope\":\"Byte-exact2e73 compiler_policy()/install_lean_wrapper() only; installed exact Lean and wrapper are authenticated. Existing source/fresh-empty checks remain. Unchanged971 owns the outer session and shared1230-second timeout. The two project commands remain in that same process group; no new session or retry. Full prepare/checker/replay functions are uncalled.\",\"schema\":\"p196.full521610.profiled-transducer-diagnostic.target.v1\",\"scope\":\"ONE_EXACT_TRANSDUCER_SYNC_OPTION_TWO_COMMANDS_ONE_SHARED_DEADLINE\",\"target_count\":1,\"target_source_bytes\":1415358,\"target_source_max_bytes\":1415358,\"targets\":[{\"failed_full_sha256\":\"4e2a5f6f8bb239f2fd7de2e02c86397bf8010a6a00d0a2234cc90b43f31bb088\",\"identity\":{\"bytes\":1415358,\"sha256\":\"759bec197d0c96341a04c1390b815d7ed84e8e31846ae0ae84a283067d6d59b8\",\"git_blob\":\"6cdaebd67352ef7fd091fde7e0facf8bb09544d1\"},\"mode\":\"100644\",\"module\":\"P196.Automata.FoldedTransducer.ExactGraph.TransducerTablesChecks\",\"path\":\"lean/P196/Automata/FoldedTransducer/ExactGraph/TransducerTablesChecks.lean\",\"repaired_after_observed_oom\":true}],\"toolchain\":\"leanprover/lean4:v4.19.0\",\"transport_fence\":25,\"dependencies\":[{\"module\":\"P196.Automata.FoldedTransducer.ExactGraph.TransducerTablesData\",\"path\":\"lean/P196/Automata/FoldedTransducer/ExactGraph/TransducerTablesData.lean\",\"mode\":\"100644\",\"identity\":{\"bytes\":47389,\"git_blob\":\"23e6f3171620fc01930fe76a6c980f0205ae0498\",\"sha256\":\"48f9823fd6d44ad8ce6ac22e6493269c0b7b673c6327d8255136885a96ec4495\"}},{\"module\":\"P196.Automata.FoldedTransducer.ExactGraph.TransducerDefs\",\"path\":\"lean/P196/Automata/FoldedTransducer/ExactGraph/TransducerDefs.lean\",\"mode\":\"100644\",\"identity\":{\"bytes\":3209,\"git_blob\":\"7742b0b922e0e2de96fa9fba46253f11d211bac2\",\"sha256\":\"2407ee442323da96f3fe9d6d6ebb317f7085058f57d2d71aedd87290b61f2014\"}},{\"module\":\"P196.Foundations.LychrelDigitSums\",\"path\":\"lean/P196/Foundations/LychrelDigitSums.lean\",\"mode\":\"100644\",\"identity\":{\"bytes\":218869,\"sha256\":\"3f4bc3865bb6137b7ad155fbd8f4ef45351ec594467428643b90a09eec901889\",\"git_blob\":\"39ff10d576be64ebc72cb5269323f0378b1ada53\"}}],\"dependency_count\":3,\"dependency_source_bytes\":269467,\"selected_source_count\":4,\"selected_source_bytes\":1684825,\"project_commands\":[{\"index\":1,\"role\":\"dependencies\",\"argv\":[\"lake\",\"build\",\"+P196.Automata.FoldedTransducer.ExactGraph.TransducerTablesData\"]},{\"index\":2,\"role\":\"profiled-target\",\"argv\":[\"lake\",\"env\",\"lean\",\"././././P196/Automata/FoldedTransducer/ExactGraph/TransducerTablesChecks.lean\",\"-R\",\"./././.\",\"-o\",\"././.lake/build/lib/lean/P196/Automata/FoldedTransducer/ExactGraph/TransducerTablesChecks.olean\",\"-i\",\"././.lake/build/lib/lean/P196/Automata/FoldedTransducer/ExactGraph/TransducerTablesChecks.ilean\",\"-c\",\"././.lake/build/ir/P196/Automata/FoldedTransducer/ExactGraph/TransducerTablesChecks.c\",\"--json\",\"--profile\",\"-Dprofiler.threshold=0\",\"--stats\"]}],\"profiler_flags\":[\"--profile\",\"-Dprofiler.threshold=0\",\"--stats\"],\"shared_deadline\":{\"seconds\":1230,\"per_command_budget_reset\":false,\"outer_phase_runner_exact\":{\"bytes\":15646,\"git_blob\":\"97178672b32b88ac5ccc8b5c1aa600fdd5b7b4a4\",\"sha256\":\"f15a65ac32846a44d4f92473b71b5e45df252990376da00ab9462e08ffebe429\"},\"commands_inherit_outer_process_group\":true},\"profile_output\":{\"aggregate_retained_bytes\":16777216,\"read_block_bytes\":65536,\"overflow_probe_bytes\":1,\"truncation_can_pass\":false,\"stdout_and_stderr\":\"combined in original arrival order per command\",\"stage_order\":\"dependencies then profiled-target; skip target unless dependency command returns zero with complete output\",\"snapshot_file\":\"profile-execution.json\"},\"previous_repaired_seventeen_failure\":{\"controller\":\"cf33af110667d98ea3afa2e7721df7c829c56280\",\"run_id\":\"52267630544\",\"attempt\":1,\"job\":\"161636434872\",\"DATA_commit\":\"22f42783c50a01674f131122f2875125fb5688a7\",\"DATA_tree\":\"af009c499177c1f6f13f1c423aa3c49d38e6111b\",\"independent_DATA_review\":{\"bytes\":5597,\"sha256\":\"a281bcbb4a6ddb2aec2fe5065660e281a1c0144aa1c5bdf4f132fa7bb64adc9e\",\"git_blob\":\"db305e1323403602d1a9072c433555268372a01c\"},\"original_budget\":\"LOG1/ZIP0 CLOSED\",\"six_explicit_OOM\":true,\"selected_Built\":0,\"unfinished_targets\":11},\"pinned_source_investigation\":{\"bytes\":19419,\"sha256\":\"4b8affdb5c3d84328e28952121c21fac17d8b3a39c4b9d8404c6c3ffd5004d63\",\"git_blob\":\"214ef5df62e8ba0312c2a8b3f8f246acb91e53d8\"},\"historical_seventeen_target\":{\"bytes\":18214,\"sha256\":\"e60956a761ec0b4eb0ebd12173adaa8eccd2308cd69d1dfcab64db159ca80333\",\"git_blob\":\"0712959163d052bdbbd77e6500cc706cf789aca0\"},\"driver_argv_binding\":\"At runtime P196_PYTHON must be the absolute resolved current sys.executable, and the script must be the actual authenticated HERE/diagnostic.py. Exact resolved argv is recorded by unchanged971 and checked after the phase.\"}")
TARGET_PIN = {"bytes":12917,"sha256":"9b50df49ba71c57b6d19cc7884480afcb33328562695c50017003303261f971c","git_blob":"325f9a22c239fc717147aa35aa6145eb6dd08488"}

SCHEMA = "p196.full521610.profiled-transducer-diagnostic"
CONTROL_NAME = ".full521610-transducer-profile-diagnostic"
OUTPUT_NAME = "p196-full521610-transducer-profile-diagnostic"
SMALL_LIMIT = 262144
SELECTED_SOURCE_LIMIT = 1415358
SELECTED_SOURCE_BYTES = 1684825
TARGET_SOURCE_BYTES = 1415358
DEPENDENCY_SOURCE_BYTES = 269467
HISTORICAL_FAILED_FULL_SHA256 = {"P196.Automata.FoldedTransducer.ExactGraph.TransducerTablesChecks":"4e2a5f6f8bb239f2fd7de2e02c86397bf8010a6a00d0a2234cc90b43f31bb088"}
REPAIRED_MODULES = frozenset(["P196.Automata.FoldedTransducer.ExactGraph.TransducerTablesChecks"])
FILE_LIMIT = 16777216
JSON_LIMIT = 25165824
TEST_COUNT = 16
API_BASE = "https://api.github.com/repos/" + FIXED["repository"]
SOURCE_FILES = {"diagnostic.py", "test_diagnostic.py", "cache_reader.py", "cache_census.py",
                "run_phase.py", "prepare_runtime.py", "compiler_policy_transition.py",
                "diagnostic-target.json"}
PIN_FIELDS = ("source", "input", "authority", "lease", "lease_original",
              "transport_lease", "transport_lease_original")
ALIASES = {"require": C.require, "identity": C.identity, "canonical": C.canonical,
           "now_text": C.now_text, "remaining": C.remaining, "parse_json": C.parse_json,
           "write_new": C.write_new, "append_journal": C.append_journal,
           "NoRedirect": C.NoRedirect}
globals().update(ALIASES)

def valid_pin(value):
    return (type(value) is dict and set(value) == {"bytes", "sha256", "git_blob"}
            and type(value["bytes"]) is int and 0 <= value["bytes"] <= FILE_LIMIT
            and isinstance(value["sha256"], str) and re.fullmatch(r"[0-9a-f]{64}", value["sha256"])
            and isinstance(value["git_blob"], str) and re.fullmatch(r"[0-9a-f]{40}", value["git_blob"]))

def fixed_subject(manifest, source):
    return {"source_manifest": manifest, "source_approval": source, "target": TARGET_PIN,
            "scope": FIXED["scope"], "target_count": 1, "selected_source_count": 4,
            "repository": FIXED["repository"], "ref": FIXED["ref"],
            "candidate_commit": FIXED["candidate_commit"], "candidate_tree": FIXED["candidate_tree"],
            "build_mode": FIXED["build_mode"], "fresh_build_policy": FIXED["fresh_build_policy"],
            "project_configuration": FIXED["project_configuration"],
            "argv": FIXED["argv"], "project_commands": FIXED["project_commands"],
            "profiler_flags": FIXED["profiler_flags"], "profile_output": FIXED["profile_output"],
            "phase_timeout_seconds": 1230, "max_project_commands": 2,
            "custody_branch": FIXED["custody_branch"], "expected_parent": FIXED["expected_parent"],
            "official_replays": 0, "full_native_acceptance": False}

def context(env, event, parent):
    require(parent == FIXED["expected_parent"], "exact diagnostic predecessor")
    require(env.get("GITHUB_ACTIONS") == "true" and env.get("GITHUB_EVENT_NAME") == "push", "Actions push required")
    require(env.get("GITHUB_REPOSITORY") == FIXED["repository"] and env.get("GITHUB_REF") == FIXED["ref"], "exact same ref")
    require(env.get("GITHUB_RUN_ATTEMPT") == "1" and env.get("GITHUB_ACTOR_ID") == FIXED["actor_id"], "one attempt and actual actor")
    require(re.fullmatch(r"[1-9][0-9]*", env.get("GITHUB_RUN_ID", "")) is not None, "actual run id")
    require(re.fullmatch(r"[0-9a-f]{40}", env.get("GITHUB_SHA", "")) is not None and env["GITHUB_SHA"] != parent, "new controller")
    require(event.get("ref") == FIXED["ref"] and event.get("before") == parent and event.get("after") == env["GITHUB_SHA"],
            "actual fixed diagnostic predecessor transition")
    require(event.get("created") is False and event.get("deleted") is False and event.get("forced") is False,
            "existing-ref nonforce transition")
    return {k: env[k] for k in ("GITHUB_REPOSITORY", "GITHUB_REF", "GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT")}

def approvals(docs, pins, manifest, timestamp):
    source, approved, authority = (docs[n] for n in ("source", "input", "authority"))
    require(source.get("schema") == SCHEMA + ".source-approval.v1"
            and source.get("status") == "APPROVED_SOURCE_ONLY" and source.get("issuer_agent") == 301
            and source.get("actual_complete_source_read") is True
            and source.get("subject") == {"source_manifest": manifest, "scope": FIXED["scope"]}, "genuine current SOURCE")
    subject = fixed_subject(manifest, pins["source"])
    require(approved.get("schema") == SCHEMA + ".input-approval.v1"
            and approved.get("status") == "APPROVED_EXACT_PROFILED_TRANSDUCER_INPUT"
            and approved.get("issuer_agent") == 301 and approved.get("subject") == subject
            and approved.get("safe_to_publish_complete_diagnostic_data") is True, "exact diagnostic INPUT")
    require(authority.get("schema") == SCHEMA + ".authority.v1"
            and authority.get("status") == "AUTHORIZED_SINGLE_DIAGNOSTIC_ATTEMPT"
            and authority.get("issuer_agent") == 301 and authority.get("assembly_fence") == 23
            and authority.get("transport_fence") == 25 and authority.get("subject") == subject
            and authority.get("max_runs") == 1 and authority.get("max_attempt") == 1
            and authority.get("max_project_commands") == 2, "finite diagnostic authority")
    require(authority.get("source_approval") == pins["source"] and authority.get("input_approval") == pins["input"],
            "actual authority approvals")
    issued, expires = C.instant(authority["issued_at"]), C.instant(authority["expires_at"])
    require(0 < expires - issued <= 7200 and issued <= timestamp < expires, "finite current authority time")
    for name, original, fence, schema, task in (
            ("lease", "lease_original", 23, "p196.root.assembly-lease-evidence.v1", "assembly_task"),
            ("transport_lease", "transport_lease_original", 25, "p196.root.transport-lease-evidence.v1", "transport_task")):
        lease = docs[name]
        require(lease.get("schema") == schema and lease.get("agent_id") == 301 and lease.get("fence") == fence
                and lease.get("task") == authority.get(task) and lease.get("original_evidence") == pins[original],
                "genuine current lease " + name)
        require(authority.get(name) == pins[name] and authority.get(original) == pins[original], "authority lease pins")
        require(C.instant(lease["observed_at"]) <= issued < C.instant(lease["expires_at"]), "lease valid when authority issued")
    return subject, authority

def paths():
    workspace = C.no_symlink_path(Path(os.environ["GITHUB_WORKSPACE"]))
    temp = C.no_symlink_path(Path(os.environ["RUNNER_TEMP"]))
    control, evidence = workspace / CONTROL_NAME, temp / OUTPUT_NAME
    require(control.is_dir() and evidence.is_dir(), "fixed control and evidence directories")
    return control, evidence, workspace / "repository"

def target_binding(control, manifest):
    raw = C.read_file(control / "diagnostic-target.json", SMALL_LIMIT)
    actual = identity(raw)
    require(actual == TARGET_PIN == manifest["files"]["diagnostic-target.json"],
            "fixed target bytes, embedded pin and manifest")
    require(parse_json(raw) == FIXED, "fixed target value")
    target_module = "P196.Automata.FoldedTransducer.ExactGraph.TransducerTablesChecks"
    dependency_modules = ["P196.Automata.FoldedTransducer.ExactGraph.TransducerTablesData",
                          "P196.Automata.FoldedTransducer.ExactGraph.TransducerDefs",
                          "P196.Foundations.LychrelDigitSums"]
    targets, dependencies = FIXED["targets"], FIXED["dependencies"]
    require(type(targets) is list and len(targets) == FIXED["target_count"] == 1
            and [row["module"] for row in targets] == [target_module]
            and type(dependencies) is list and len(dependencies) == FIXED["dependency_count"] == 3
            and [row["module"] for row in dependencies] == dependency_modules,
            "one exact Transducer and three exact local dependencies")
    all_sources = targets + dependencies
    require(len({row["path"] for row in all_sources}) == FIXED["selected_source_count"] == 4,
            "four distinct selected source paths")
    for row in all_sources:
        require(row["path"] == "lean/" + row["module"].replace(".", "/") + ".lean"
                and row["mode"] == "100644" and valid_pin(row["identity"])
                and 0 < row["identity"]["bytes"] <= SELECTED_SOURCE_LIMIT,
                "exact bounded selected source tuple")
    row = targets[0]
    require(set(HISTORICAL_FAILED_FULL_SHA256) == {target_module}
            and REPAIRED_MODULES == {target_module}
            and row["failed_full_sha256"] == HISTORICAL_FAILED_FULL_SHA256[target_module]
            and row["repaired_after_observed_oom"] is True
            and row["identity"]["sha256"] != row["failed_full_sha256"],
            "preserved failed-FULL subject and exact unchanged repaired Transducer")
    require(sum(row["identity"]["bytes"] for row in targets) == FIXED["target_source_bytes"] == TARGET_SOURCE_BYTES
            and sum(row["identity"]["bytes"] for row in dependencies) == FIXED["dependency_source_bytes"] == DEPENDENCY_SOURCE_BYTES
            and sum(row["identity"]["bytes"] for row in all_sources) == FIXED["selected_source_bytes"] == SELECTED_SOURCE_BYTES
            and max(row["identity"]["bytes"] for row in all_sources) == FIXED["target_source_max_bytes"] == SELECTED_SOURCE_LIMIT,
            "exact target/dependency/combined source counts")
    target_path = "P196/Automata/FoldedTransducer/ExactGraph/TransducerTablesChecks"
    expected = [
        {"index": 1, "role": "dependencies",
         "argv": ["lake", "build", "+" + dependency_modules[0]]},
        {"index": 2, "role": "profiled-target",
         "argv": ["lake", "env", "lean", "././././" + target_path + ".lean", "-R", "./././.",
                  "-o", "././.lake/build/lib/lean/" + target_path + ".olean",
                  "-i", "././.lake/build/lib/lean/" + target_path + ".ilean",
                  "-c", "././.lake/build/ir/" + target_path + ".c",
                  "--json", "--profile", "-Dprofiler.threshold=0", "--stats"]}]
    require(FIXED["project_commands"] == expected and FIXED["max_project_commands"] == 2
            and FIXED["profiler_flags"] == ["--profile", "-Dprofiler.threshold=0", "--stats"]
            and FIXED["argv"] == ["__P196_PYTHON_REALPATH__", "-I", "-B",
                                  "__P196_CONTROL__/diagnostic.py", "profile"]
            and FIXED["phase_timeout_seconds"] == 1230,
            "exact two commands and profiler options under one shared deadline")
    require(FIXED["shared_deadline"]["seconds"] == 1230
            and FIXED["shared_deadline"]["per_command_budget_reset"] is False
            and FIXED["shared_deadline"]["commands_inherit_outer_process_group"] is True
            and FIXED["profile_output"]["aggregate_retained_bytes"] == FILE_LIMIT
            and FIXED["profile_output"]["read_block_bytes"] == 65536
            and FIXED["profile_output"]["overflow_probe_bytes"] == 1
            and FIXED["profile_output"]["truncation_can_pass"] is False,
            "fixed deadline, process custody and truthful output bound")
    return actual

def controls(control, evidence):
    mp = parse_json(os.environ["P196_SOURCE_MANIFEST"].encode("ascii"))
    bp = parse_json(os.environ["P196_BINDING"].encode("ascii"))
    mr, br = C.read_file(control / "source-manifest.json", SMALL_LIMIT), C.read_file(control / "binding.json", SMALL_LIMIT)
    C.exact_identity(mr, mp); C.exact_identity(br, bp)
    manifest, binding = parse_json(mr), parse_json(br)
    require(manifest.get("schema") == SCHEMA + ".source-manifest.v1" and set(manifest["files"]) == SOURCE_FILES, "exact diagnostic source set")
    for name, pin in manifest["files"].items():
        C.exact_identity(C.read_file(control / name, SMALL_LIMIT), pin)
    target_binding(control, manifest)
    require(binding.get("schema") == SCHEMA + ".binding.v1" and binding.get("source_manifest") == mp
            and set(binding) == {"schema", "source_manifest", *PIN_FIELDS}, "exact control binding")
    pins = {n: binding[n] for n in PIN_FIELDS}
    docs = {}
    for name, pin in pins.items():
        require(valid_pin(pin) and pin["bytes"] <= SMALL_LIMIT, "bounded genuine control pin")
        raw = C.read_file(control / (name + ".json"), SMALL_LIMIT)
        C.exact_identity(raw, pin); docs[name] = parse_json(raw)
    fresh_subject, authority = approvals(docs, pins, mp, time.time())
    event = parse_json(C.read_file(Path(os.environ["GITHUB_EVENT_PATH"]), 1048576))
    actual_context = context(os.environ, event, FIXED["expected_parent"])
    return {"schema": SCHEMA + ".controls.v1", "source_manifest": mp, "binding": bp,
            "context": actual_context, "build_mode": FIXED["build_mode"], "authority": pins["authority"],
            "authority_expires_at": authority["expires_at"], "subject": docs["input"]["subject"],
            "official_replays": 0, "full_native_acceptance": False}

def tests_passed(root):
    body = C.read_file(root / "tests.json", SMALL_LIMIT)
    value = parse_json(body)
    require(value.get("schema") == SCHEMA + ".tests.v1" and value.get("tests_run") == TEST_COUNT
            and value.get("successful") is True and value.get("failures") == 0 and value.get("errors") == 0
            and value.get("skipped") == 0 and value.get("expected_failures") == 0
            and value.get("unexpected_successes") == 0 and value.get("forbidden_attempts") == [],
            "actual diagnostic boundary tests required")
    exit_value = parse_json(C.read_file(root / "test-exit.json", SMALL_LIMIT))
    require(exit_value.get("returncode") == 0 and exit_value.get("syntax_returncode") == 0, "actual syntax/test exits")
    expected = {n: identity(C.read_file(HERE / n, SMALL_LIMIT)) for n in ("diagnostic.py", "test_diagnostic.py")}
    require(value.get("tested_sources") == expected, "exact tested diagnostic source")
    return identity(body)

def git(repo, args):
    require(args in (["rev-parse", "HEAD"], ["rev-parse", "HEAD^{tree}"],
                     ["status", "--porcelain=v1", "--untracked-files=all"]), "fixed read-only Git argv")
    argv = ["git", "-c", "core.packedGitWindowSize=16m", "-c", "core.packedGitLimit=64m",
            "-c", "core.preloadIndex=false", "-C", str(repo), *args]
    prefix = "P196_DIAGNOSTIC_GIT_V1 "
    started = time.monotonic()
    record = {"schema": SCHEMA + ".git-command.v1", "argv": argv, "cwd": os.getcwd(),
              "timeout_seconds": 30, "kill_wait_seconds": 5, "returncode": None,
              "timed_out": False, "error": None, "cleanup_error": None,
              "complete": False, "stdout": None, "stderr": None}
    print(prefix + canonical({"event": "BEGIN", "argv": argv, "timeout_seconds": 30,
                              "combined_stream_limit": SMALL_LIMIT}).decode("ascii").rstrip("\n"), flush=True)
    process = None
    cleanup_started = False
    stdout = b""
    # Existing RLIMIT_FSIZE remains in force; file-backed capture avoids pipe-buffer growth.
    with tempfile.TemporaryFile() as out_file, tempfile.TemporaryFile() as err_file:
        try:
            process = subprocess.Popen(argv, stdout=out_file, stderr=err_file)
            try:
                process.wait(timeout=30)
            except subprocess.TimeoutExpired:
                record["timed_out"] = True
                cleanup_started = True
                process.kill()
                process.wait(timeout=5)
        except BaseException as exc:
            record["error"] = C.receipt_error(exc)
            if process is not None and not cleanup_started:
                try:
                    if process.poll() is None:
                        cleanup_started = True
                        process.kill()
                        process.wait(timeout=5)
                except BaseException as cleanup:
                    record["cleanup_error"] = C.receipt_error(cleanup)
        finally:
            if process is not None:
                record["returncode"] = process.poll()
            available = SMALL_LIMIT
            for name, stream in (("stdout", out_file), ("stderr", err_file)):
                stream.flush()
                size = os.fstat(stream.fileno()).st_size
                stream.seek(0)
                body = stream.read(min(size, available))
                available -= len(body)
                record[name] = {"file_bytes": size, "retained_identity": identity(body),
                                "complete": len(body) == size,
                                "encoding": "base64", "body": base64.b64encode(body).decode("ascii")}
                if name == "stdout":
                    stdout = body
            record["complete"] = (record["returncode"] is not None
                                  and record["stdout"]["complete"] and record["stderr"]["complete"])
            record["elapsed_seconds"] = time.monotonic() - started
            print(prefix + canonical({"event": "RESULT", **record}).decode("ascii").rstrip("\n"), flush=True)
    require(record["error"] is None and record["cleanup_error"] is None, "Git process/capture failed; exact receipt emitted")
    require(record["complete"], "Git output incomplete or exceeds fixed combined bound; exact prefixes emitted")
    require(not record["timed_out"] and record["returncode"] == 0, "fixed Git source check failed; exact streams emitted")
    return stdout

def source_state(repo):
    require(git(repo, ["rev-parse", "HEAD"]).decode().strip() == FIXED["candidate_commit"], "exact candidate commit")
    require(git(repo, ["rev-parse", "HEAD^{tree}"]).decode().strip() == FIXED["candidate_tree"], "exact candidate tree")
    require(not git(repo, ["status", "--porcelain=v1", "--untracked-files=all"]), "unchanged tracked checkout")
    selected = []
    for row in FIXED["targets"] + FIXED["dependencies"]:
        raw = C.read_file(repo / row["path"], row["identity"]["bytes"])
        C.exact_identity(raw, row["identity"])
        selected.append({"module": row["module"], "path": row["path"], "mode": row["mode"],
                         "identity": identity(raw)})
    configuration = {}
    for name, pin in FIXED["project_configuration"].items():
        body = C.read_file(repo / name, SMALL_LIMIT)
        C.exact_identity(body, pin)
        configuration[name] = identity(body)
    return {"commit": FIXED["candidate_commit"], "tree": FIXED["candidate_tree"],
            "targets": selected[:1], "dependencies": selected[1:], "target_count": 1,
            "target_source_bytes": selected[0]["identity"]["bytes"],
            "selected_source_count": len(selected),
            "selected_source_bytes": sum(row["identity"]["bytes"] for row in selected),
            "project_configuration": configuration, "git_status": "clean",
            "fresh_build_is_ignored_working_data": True}

def fresh_build_census(repo, require_empty=False):
    policy = FIXED["fresh_build_policy"]
    lean = C.no_symlink_path(repo / "lean")
    output = lean / ".lake"
    require(output.is_dir() and not output.is_symlink(), "regular fresh output root required")
    build = output / "build"
    require(build.is_dir() and not build.is_symlink(), "regular fresh build directory required")
    for name in policy["forbidden_metadata"]:
        require(not (output / name).exists() and not (output / name).is_symlink(),
                "no inherited runtime, replay or saved-cache metadata")
    root_children = list(output.iterdir())
    for path in root_children:
        if path.is_dir():
            require(not path.is_symlink() and path.name in ("build", "packages"),
                    "unlisted project output directory")
    packages = output / "packages"
    if packages.exists() or packages.is_symlink():
        require(packages.is_dir() and not packages.is_symlink() and not any(packages.iterdir()),
                "fixed project declares no external packages")
    # Scan only the fixed active Lean checkout, excluding its separately censused output root.
    source_files, source_directories = 0, 0
    def fail_enumeration(exc):
        raise exc
    for directory, children, names in os.walk(lean, followlinks=False, onerror=fail_enumeration):
        directory = Path(directory)
        require(stat.S_ISDIR(directory.lstat().st_mode) and not directory.is_symlink(),
                "active source directory must be regular")
        source_directories += 1
        require(source_directories <= policy["max_directories"], "active source directory count bound")
        if directory == lean and ".lake" in children:
            children.remove(".lake")
        for child in children:
            path = directory / child
            require(stat.S_ISDIR(path.lstat().st_mode) and not path.is_symlink(),
                    "active source directory cannot redirect imports")
        for name in names:
            path = directory / name
            require(stat.S_ISREG(path.lstat().st_mode) and not path.is_symlink(),
                    "active source file must be regular")
            require(not name.endswith(tuple(policy["project_compiled_suffixes"])),
                    "no project compiled artifact outside the fresh output root")
            source_files += 1
            require(source_files <= policy["max_files"], "active source file count bound")
    files, directories, total = {}, [], 0
    for directory, children, names in os.walk(output, followlinks=False, onerror=fail_enumeration):
        directory = Path(directory)
        require(stat.S_ISDIR(directory.lstat().st_mode) and not directory.is_symlink(),
                "fresh output directory is not regular")
        relative = directory.relative_to(output).as_posix()
        require(len(relative.encode()) <= policy["max_path_bytes"], "fresh output directory path bound")
        directories.append(relative)
        require(len(directories) <= policy["max_directories"], "fresh output directory count bound")
        for child in children:
            path = directory / child
            require(stat.S_ISDIR(path.lstat().st_mode) and not path.is_symlink(),
                    "fresh output contains a nonregular directory")
        for name in names:
            path = directory / name
            before = path.lstat()
            info, _ = L.read_file(path, policy["max_file_bytes"])
            require(L.stable(before) == L.stable(path.lstat()), "fresh output changed during census")
            relative = path.relative_to(output).as_posix()
            require(len(relative.encode()) <= policy["max_path_bytes"], "fresh output file path bound")
            files[relative] = {**info, "mode": oct(stat.S_IMODE(before.st_mode))}
            total += info["bytes"]
            require(len(files) <= policy["max_files"] and total <= policy["max_total_bytes"],
                    "complete fresh output census bound")
    value = {"schema": SCHEMA + ".fresh-build-state.v1", "build_mode": FIXED["build_mode"],
             "files": dict(sorted(files.items())), "directories": sorted(directories),
             "total_bytes": total, "active_source_files": source_files,
             "active_source_directories": source_directories, "external_packages": 0,
             "inherited_runtime_or_replay_metadata": False}
    if require_empty:
        require(not value["files"] and value["directories"] == policy["initial_directories"]
                and value["total_bytes"] == 0, "checked-empty project output required")
    return value

def fresh_admission(control, root, repo, bound):
    result = {"schema": SCHEMA + ".fresh-admission.v1", "status": "FAILED", "error": None,
              "source": None, "fresh_before": None, "created_directories": [],
              "build_mode": FIXED["build_mode"], "inherited_project_artifacts": None,
              "official_replays": 0, "full_native_acceptance": False}
    try:
        require(not any(name in os.environ for name in ("P196_CACHE_HIT", "P196_MATCHED_KEY")),
                "fresh diagnostic has no cache restore input")
        result["source"] = source_state(repo)
        for path in (repo / "lean/.lake", repo / "lean/.lake/build"):
            if path.exists() or path.is_symlink():
                require(path.is_dir() and not path.is_symlink(), "existing output path must be a regular directory")
            else:
                path.mkdir(mode=0o700)
                result["created_directories"].append(path.relative_to(repo).as_posix())
        before = fresh_build_census(repo, require_empty=True)
        result["fresh_before"] = write_new(root, "fresh-build-before.json", canonical(before), FILE_LIMIT)
        result.update(status="FRESH_EMPTY_PROJECT_OUTPUT_ADMITTED", inherited_project_artifacts=0)
    except BaseException as exc:
        result["error"] = C.receipt_error(exc)
    finally:
        write_new(root, "fresh-admission.json", canonical(result))
    return 0 if result["status"] == "FRESH_EMPTY_PROJECT_OUTPUT_ADMITTED" else 1

def fresh_prerequisite(root, repo):
    admission = parse_json(C.read_file(root / "fresh-admission.json", SMALL_LIMIT))
    require(admission.get("status") == "FRESH_EMPTY_PROJECT_OUTPUT_ADMITTED"
            and admission.get("build_mode") == FIXED["build_mode"], "actual fresh admission required")
    before = C.read_file(root / "fresh-build-before.json", FILE_LIMIT)
    C.exact_identity(before, admission["fresh_before"])
    require(parse_json(before) == fresh_build_census(repo, require_empty=True),
            "fresh output remains exactly empty before compiler and project command")
    return identity(before)


def prepared_compiler_matches(value):
    require(value.get("compiler_policy") == FIXED["compiler_policy"], "same exact compiler policy")
    require(value.get("wall_seconds") == 1200 and value.get("cpu_seconds") == 1200
            and value.get("virtual_memory_kib") == 8388608 and value.get("stack_kib") == 65536, "unchanged compiler limits")
    require(value["native"] == FIXED["retained_compiler_native"]
            and value["wrapper"] == FIXED["retained_compiler_wrapper"], "exact retained native/wrapper bytes, modes and paths")
    require(P.identity(Path(value["native"]["path"])) == value["native"]
            and P.identity(Path(value["wrapper"]["path"])) == value["wrapper"], "actual compiler bytes unchanged")
    require(Path(value["wrapper"]["path"]).read_bytes() == P.compiler_wrapper_bytes(Path(value["native"]["path"])),
            "byte-exact2e73 compiler wrapper")
    return value

def compiler_setup(root, repo):
    result = {"schema": SCHEMA + ".compiler-setup.v1", "status": "FAILED", "commands": [],
              "compiler": None, "lake": None, "error": None, "checker_prepared": False,
              "official_replays": 0, "full_runtime_acceptance": False}
    def command(argv, maximum=60):
        entry = {"argv": list(map(str, argv)), "cwd": str(repo / "lean"), "started": now_text()}
        result["commands"].append(entry)
        log_path = root / ("compiler-command-%02d.log" % len(result["commands"]))
        entry.update(log=log_path.name, timeout_seconds=maximum, returncode=None, output=None,
                     complete_forwarding=False, stream_offset=sum(x.get("output", {}).get("bytes", 0)
                     for x in result["commands"][:-1] if x.get("output") is not None))
        observed = None
        try:
            with log_path.open("xb") as stream:
                observed = subprocess.run(entry["argv"], cwd=repo / "lean", stdout=stream,
                                          stderr=subprocess.STDOUT, timeout=maximum, check=False)
                stream.flush(); os.fsync(stream.fileno())
            entry["returncode"] = observed.returncode
        except subprocess.TimeoutExpired:
            entry["status"] = "timed-out"
            raise
        finally:
            entry["finished"] = now_text()
            if log_path.is_file():
                body = C.read_file(log_path, FILE_LIMIT)
                entry["output"] = identity(body)
                sys.stdout.buffer.write(body); sys.stdout.buffer.flush()
                entry["complete_forwarding"] = True
        require(observed is not None and observed.returncode == 0, "compiler setup command failed")
        return body
    try:
        fresh_prerequisite(root, repo)
        require(P.compiler_policy() == FIXED["compiler_policy"], "byte-exact runtime preparer policy")
        require(Path(os.environ["ELAN_HOME"]).resolve() == Path(os.environ["RUNNER_TEMP"]).resolve() / "p196-final-elan",
                "fixed job-local toolchain root")
        command(["elan", "toolchain", "install", FIXED["toolchain"]], 600)
        selected = Path(command(["elan", "which", "lean"]).decode().strip())
        home = Path(os.environ["ELAN_HOME"]).resolve()
        require(selected.is_absolute() and not selected.is_symlink()
                and selected.resolve().is_relative_to(home / "toolchains") and selected.name == "lean",
                "actual pinned job-local compiler path")
        executable = selected.resolve()
        native = executable.with_name("lean.p196-native-v419")
        candidate = native if native.exists() else executable
        require({k: P.identity(candidate)[k] for k in ("bytes", "sha256")} == FIXED["native_lean"],
                "native bytes authenticated before invoking compiler")
        compiler = P.install_lean_wrapper(executable)
        prepared_compiler_matches(compiler)
        version = command([str(executable), "--version"])
        githash = command([str(executable), "--githash"])
        require(b"version 4.19.0," in version and githash.decode("ascii").strip() == FIXED["lean_commit"], "official version and commit")
        require(command([str(executable), "--version"]) == version
                and command([str(executable), "--githash"]) == githash, "wrapped identity probes")
        lake = executable.with_name("lake")
        require(lake.is_file() and not lake.is_symlink() and os.access(lake, os.X_OK), "actual same-toolchain Lake")
        with Path(os.environ["GITHUB_PATH"]).open("a") as output:
            output.write(str(executable.parent) + "\n"); output.flush(); os.fsync(output.fileno())
        with Path(os.environ["GITHUB_ENV"]).open("a") as output:
            output.write("ELAN_TOOLCHAIN=" + FIXED["toolchain"] + "\nLEAN_NUM_THREADS=1\n")
            output.flush(); os.fsync(output.fileno())
        result.update(status="EXACT_COMPILER_ONLY_PREPARED", compiler=compiler, lake=P.identity(lake),
                      version=version.decode().strip(), githash=githash.decode().strip())
    except BaseException as exc:
        result["error"] = C.receipt_error(exc)
    finally:
        write_new(root, "compiler-setup.json", canonical(result))
    return 0 if result["status"] == "EXACT_COMPILER_ONLY_PREPARED" else 1

def runtime_admission(root):
    value = parse_json(C.read_file(root / "compiler-setup.json", SMALL_LIMIT))
    require(value.get("status") == "EXACT_COMPILER_ONLY_PREPARED", "actual compiler setup")
    prepared_compiler_matches(value["compiler"])
    require(P.identity(Path(value["lake"]["path"])) == value["lake"]
            and Path(shutil.which("lake") or "").resolve() == Path(value["lake"]["path"]).resolve(), "actual Lake PATH identity")
    require(os.environ.get("LEAN_NUM_THREADS") == "1" and os.environ.get("ELAN_TOOLCHAIN") == FIXED["toolchain"], "exact outer threads/toolchain")
    require(not any(n in os.environ for n in ("LAKE_OVERRIDE_LEAN", "LEAN_SYSROOT", "LEAN", "LEAN_PATH", "LEAN_SRC_PATH",
                                             "PYTHONPATH", "PYTHONHOME", "PYTHONINSPECT", "PYTHONSTARTUP", "LEAN4CHECKER")),
            "no alternate compiler, import or checker selectors")
    return value

def admit_command(root, repo, bound):
    require(C.instant(bound["authority_expires_at"]) - time.time() >= 1260,
            "authority covers one shared1230-second profiling phase")
    source = source_state(repo); runtime_admission(root)
    fresh_before = fresh_prerequisite(root, repo)
    for name in (FIXED["phase"] + ".json", FIXED["phase"] + ".log",
                 "profile-execution.json", "diagnostic-admission.json"):
        require(not (root / name).exists(), "one profiling attempt; no retry")
    value = {"schema": SCHEMA + ".command-admission.v1", "status": "ADMITTED_FIXED_TWO_COMMAND_PROFILE",
             "target_count": 1, "selected_source_count": 4,
             "source": source, "compiler_setup": identity(C.read_file(root / "compiler-setup.json", SMALL_LIMIT)),
             "argv": profile_driver_argv(), "project_commands": FIXED["project_commands"],
             "cwd": str(repo / "lean"), "timeout_seconds": 1230,
             "build_mode": FIXED["build_mode"], "fresh_before": fresh_before, "empty_at_command_admission": True,
             "binding": bound["binding"], "official_replays": 0, "full_native_acceptance": False}
    write_new(root, "diagnostic-admission.json", canonical(value))
    return 0

def diagnostic_phase_exact(phase, log, cwd):
    require(phase.get("phase") == FIXED["phase"] and phase.get("argv") == profile_driver_argv()
            and phase.get("argv_exact") is True and phase.get("cwd") == cwd and phase.get("timeout_seconds") == 1230,
            "exact profiling driver argv/cwd/shared budget")
    require(phase.get("status") in ("passed", "failed", "timed-out", "interrupted")
            and type(phase.get("runner_exit_code")) is int, "actual terminal diagnostic exit")
    actual = identity(log)
    require(phase["log"].get("bytes") == actual["bytes"] and phase["log"].get("sha256") == actual["sha256"]
            and phase["log"].get("stream_bytes") == actual["bytes"] and phase["log"].get("stream_sha256") == actual["sha256"]
            and phase["log"].get("file_fsync_succeeded") is True and phase["log"].get("finalization") == "completed",
            "complete raw combined diagnostic stream required")
    return actual

def after(root, repo, bound):
    result = {"schema": SCHEMA + ".result.v1", "status": "INCOMPLETE_DIAGNOSTIC_DATA",
              "diagnostic_exit": None, "phase": None, "log": None, "fresh_after": None,
              "target_count": 1, "profile_execution": None, "profile_outcomes": None,
              "diagnostic_compile_success": False, "source_after": None, "errors": [],
              "build_mode": FIXED["build_mode"], "official_replays": 0, "full_native_acceptance": False}
    try:
        admission = parse_json(C.read_file(root / "diagnostic-admission.json", SMALL_LIMIT))
        require(admission.get("binding") == bound["binding"]
                and admission.get("argv") == profile_driver_argv()
                and admission.get("project_commands") == FIXED["project_commands"]
                and admission.get("build_mode") == FIXED["build_mode"]
                and admission.get("empty_at_command_admission") is True,
                "actual fresh profiling admission")
        before = C.read_file(root / "fresh-build-before.json", FILE_LIMIT)
        C.exact_identity(before, admission["fresh_before"])
        phase_raw = C.read_file(root / (FIXED["phase"] + ".json"), SMALL_LIMIT)
        phase = parse_json(phase_raw)
        log = C.read_file(root / (FIXED["phase"] + ".log"), FILE_LIMIT)
        result["log"] = diagnostic_phase_exact(phase, log, str(repo / "lean"))
        require(phase.get("source", {}).get("commit") == FIXED["candidate_commit"]
                and phase.get("source", {}).get("tree") == FIXED["candidate_tree"],
                "actual profiling source receipt")
        outer = parse_json(C.read_file(root / "diagnostic-outer-exit.json", SMALL_LIMIT))
        require(outer.get("schema") == SCHEMA + ".command-exit.v1"
                and outer.get("command") == FIXED["phase"]
                and type(outer.get("returncode")) is int
                and outer["returncode"] == phase["runner_exit_code"], "actual outer exit equality")
        result["phase"] = identity(phase_raw)
        result["diagnostic_exit"] = phase["runner_exit_code"]
        execution = C.read_file(root / "profile-execution.json", SMALL_LIMIT)
        outcome = profile_receipt_exact(parse_json(execution), log, phase, bound, str(repo / "lean"))
        result["profile_execution"] = identity(execution)
        result["profile_outcomes"] = outcome
        result["diagnostic_compile_success"] = outcome["diagnostic_compile_success"]
    except BaseException as exc:
        result["errors"].append(C.receipt_error(exc))
    try:
        result["source_after"] = source_state(repo)
        runtime_admission(root)
        value = fresh_build_census(repo, require_empty=False)
        result["fresh_after"] = write_new(root, "fresh-build-after.json", canonical(value), FILE_LIMIT)
    except BaseException as exc:
        result["errors"].append(C.receipt_error(exc))
    outcome = result["profile_outcomes"]
    if not result["errors"] and outcome is not None and outcome["complete_execution_record"] and outcome["complete_native_output"]:
        result["status"] = "COMPLETE_DIAGNOSTIC_DATA"
    if result["status"] != "COMPLETE_DIAGNOSTIC_DATA":
        result["diagnostic_compile_success"] = False
    write_new(root, "diagnostic-result.json", canonical(result))
    return 0 if result["status"] == "COMPLETE_DIAGNOSTIC_DATA" else 1

def profile_driver_argv():
    executable = os.environ["P196_PYTHON"]
    require(Path(executable).is_absolute()
            and str(Path(executable).resolve()) == executable
            and Path(sys.executable).resolve() == Path(executable),
            "exact resolved workflow Python interpreter")
    return [executable, "-I", "-B", str(HERE / "diagnostic.py"), "profile"]


def profile_forward(block, stream, output):
    """One bounded aggregate stream; retain one overflow probe separately."""
    require(type(block) is bytes and len(block) <= 65536, "bounded native output block")
    available = FILE_LIMIT - stream["bytes"]
    require(0 <= available <= FILE_LIMIT, "aggregate stream accounting")
    kept = block[:available]
    if kept:
        written = output.write(kept)
        require(written == len(kept), "complete native output forwarding")
        output.flush()
        stream["digest"].update(kept)
        stream["bytes"] += len(kept)
    return kept, block[len(kept):]


def profile_command(repo, command, item, deadline, stream, save):
    """Children share the outer971 session; none can escape its hard deadline."""
    process = None
    selector = selectors.DefaultSelector()
    digest = hashlib.sha256()
    observed_digest = hashlib.sha256()
    item.update(status="RUNNING", started_at=now_text(),
                started_monotonic=time.monotonic(), stream_offset=stream["bytes"],
                stream_bytes=0, stream_sha256=digest.hexdigest(), observed_bytes=0,
                observed_sha256=observed_digest.hexdigest(), eof=False, error=None,
                overflow_probe_base64=None, returncode=None, pid=None,
                shared_deadline_monotonic=deadline, stream_complete=False)
    item["remaining_seconds_at_start"] = max(0.0, deadline - item["started_monotonic"])
    save()
    exit_code = 70
    exit_seen = None
    try:
        if time.monotonic() >= deadline:
            item["status"] = "TIMED_OUT_BEFORE_START"
            exit_code = 124
            return exit_code
        process = subprocess.Popen(command["argv"], cwd=str(repo / "lean"),
                                   stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT, start_new_session=False)
        item["pid"] = process.pid
        save()
        os.set_blocking(process.stdout.fileno(), False)
        selector.register(process.stdout, selectors.EVENT_READ)
        next_snapshot = time.monotonic() + 1.0
        while selector.get_map() or process.poll() is None:
            moment = time.monotonic()
            if C.INTERRUPTED is not None:
                item["status"] = "INTERRUPTED"
                exit_code = 128 + C.INTERRUPTED
                break
            if moment >= deadline:
                item["status"] = "TIMED_OUT"
                exit_code = 124
                break
            if process.poll() is not None:
                exit_seen = moment if exit_seen is None else exit_seen
                if selector.get_map() and moment - exit_seen >= 3.0:
                    raise RuntimeError("Descendant retained the native stream after command exit")
            for key, _ in selector.select(min(0.05, max(0.0, deadline - moment))):
                try:
                    block = os.read(key.fd, min(65536, FILE_LIMIT - stream["bytes"] + 1))
                except BlockingIOError:
                    continue
                if not block:
                    selector.unregister(key.fileobj)
                    item["eof"] = True
                    continue
                item["observed_bytes"] += len(block)
                observed_digest.update(block)
                kept, probe = profile_forward(block, stream, sys.stdout.buffer)
                digest.update(kept)
                item["stream_bytes"] += len(kept)
                if probe:
                    require(len(probe) == 1, "exact single-byte overflow probe")
                    item["overflow_probe_base64"] = base64.b64encode(probe).decode("ascii")
                    item["status"] = "OUTPUT_OVERFLOW"
                    exit_code = 74
                    break
            if item["status"] == "OUTPUT_OVERFLOW":
                break
            item["stream_sha256"] = digest.hexdigest()
            item["observed_sha256"] = observed_digest.hexdigest()
            if time.monotonic() >= next_snapshot:
                save()
                next_snapshot = time.monotonic() + 1.0
        else:
            item["returncode"] = process.wait(timeout=max(0.001, deadline - time.monotonic()))
            item["status"] = "PASSED" if item["returncode"] == 0 else "FAILED"
            exit_code = R.shell_exit(item["returncode"])
    except BaseException as exc:
        item["status"] = "INTERRUPTED" if C.INTERRUPTED is not None else "FAILED"
        item["error"] = C.receipt_error(exc)
        exit_code = 128 + C.INTERRUPTED if C.INTERRUPTED is not None else 70
    finally:
        if process is not None:
            if process.poll() is None:
                process.kill()
                try:
                    process.wait(timeout=min(0.2, max(0.001, deadline - time.monotonic())))
                except subprocess.TimeoutExpired:
                    pass
            item["returncode"] = process.poll()
            if process.stdout is not None:
                process.stdout.close()
        selector.close()
        item["stream_sha256"] = digest.hexdigest()
        item["observed_sha256"] = observed_digest.hexdigest()
        item["stream_complete"] = (item["eof"] is True and item["error"] is None
                                   and item["overflow_probe_base64"] is None
                                   and item["status"] in ("PASSED", "FAILED"))
        item["finished_at"] = now_text()
        item["elapsed_seconds"] = round(time.monotonic() - item["started_monotonic"], 6)
        item["driver_exit_code"] = exit_code
        save()
    return exit_code


def profile_run(root, repo, bound):
    admission = parse_json(C.read_file(root / "diagnostic-admission.json", SMALL_LIMIT))
    require(admission.get("binding") == bound["binding"]
            and admission.get("argv") == profile_driver_argv()
            and admission.get("project_commands") == FIXED["project_commands"]
            and admission.get("empty_at_command_admission") is True,
            "actual exact two-command admission")
    fresh_prerequisite(root, repo)
    runtime_admission(root)
    require(C.instant(bound["authority_expires_at"]) - time.time() >= 1230,
            "authority covers the complete shared profiling phase")
    start = time.monotonic()
    deadline = start + 1230
    stream = {"bytes": 0, "digest": hashlib.sha256()}
    value = {"schema": SCHEMA + ".profile-execution.v1", "status": "RUNNING",
             "binding": bound["binding"], "candidate_commit": FIXED["candidate_commit"],
             "candidate_tree": FIXED["candidate_tree"], "cwd": str(repo / "lean"),
             "started_at": now_text(), "started_monotonic": start,
             "shared_deadline_monotonic": deadline, "timeout_seconds": 1230,
             "outer971_deadline_authoritative": True, "per_command_budget_reset": False,
             "native_processes_inherit_outer_session": True, "max_project_commands": 2,
             "commands": [{"index": row["index"], "role": row["role"], "argv": row["argv"],
                           "status": "NOT_STARTED", "pid": None, "returncode": None,
                           "stream_offset": 0, "stream_bytes": 0, "stream_sha256": hashlib.sha256().hexdigest(),
                           "stream_complete": False} for row in FIXED["project_commands"]],
             "stream": {"bytes": 0, "sha256": stream["digest"].hexdigest(), "complete": False,
                        "limit_bytes": FILE_LIMIT, "overflow": False},
             "both_commands_succeeded": False, "official_replays": 0,
             "full_native_acceptance": False, "error": None, "driver_exit_code": None}
    path = root / "profile-execution.json"
    R.atomic_json(path, value, initial=True)
    def save():
        value["stream"]["bytes"] = stream["bytes"]
        value["stream"]["sha256"] = stream["digest"].hexdigest()
        R.atomic_json(path, value)
    code = 70
    try:
        for row, item in zip(FIXED["project_commands"], value["commands"]):
            if time.monotonic() >= deadline:
                item.update(status="TIMED_OUT_BEFORE_START", driver_exit_code=124)
                value["status"], code = "TIMED_OUT", 124
                break
            runtime_admission(root)
            code = profile_command(repo, row, item, deadline, stream, save)
            if code != 0:
                value["status"] = item["status"]
                if row["index"] == 1:
                    value["commands"][1]["status"] = "SKIPPED_AFTER_DEPENDENCY_FAILURE"
                break
        else:
            value["status"] = "PASSED"
            code = 0
        started = [item for item in value["commands"] if item.get("started_at") is not None]
        value["stream"]["complete"] = bool(started) and all(item["stream_complete"] for item in started)
        value["stream"]["overflow"] = any(item.get("overflow_probe_base64") is not None for item in started)
        value["both_commands_succeeded"] = (value["status"] == "PASSED" and code == 0
            and len(started) == 2 and value["stream"]["complete"]
            and all(item["status"] == "PASSED" and item["returncode"] == 0 for item in started))
        if code == 0:
            require(value["both_commands_succeeded"], "zero exit requires both complete native commands")
    except BaseException as exc:
        value["status"] = "INTERRUPTED" if C.INTERRUPTED is not None else "FAILED"
        value["error"] = C.receipt_error(exc)
        value["stream"]["complete"] = False
        value["both_commands_succeeded"] = False
        code = 128 + C.INTERRUPTED if C.INTERRUPTED is not None else 70
    finally:
        value["finished_at"] = now_text()
        value["elapsed_seconds"] = round(time.monotonic() - start, 6)
        value["driver_exit_code"] = code
        save()
    return code


def profile_receipt_exact(value, log, phase, bound, cwd):
    require(value.get("schema") == SCHEMA + ".profile-execution.v1"
            and value.get("binding") == bound["binding"]
            and value.get("candidate_commit") == FIXED["candidate_commit"]
            and value.get("candidate_tree") == FIXED["candidate_tree"]
            and value.get("cwd") == cwd and value.get("timeout_seconds") == 1230
            and value.get("max_project_commands") == 2
            and value.get("per_command_budget_reset") is False
            and value.get("outer971_deadline_authoritative") is True
            and value.get("native_processes_inherit_outer_session") is True,
            "exact two-command execution context")
    start, deadline = value.get("started_monotonic"), value.get("shared_deadline_monotonic")
    require(type(start) in (int, float) and type(deadline) in (int, float)
            and 0 <= start < deadline < float("inf") and abs(deadline - start - 1230) < 0.000001,
            "one shared finite deadline")
    rows = value.get("commands")
    require(type(rows) is list and len(rows) == 2, "exact two ordered execution rows")
    offset, started, all_eof = 0, [], True
    for index, (item, fixed) in enumerate(zip(rows, FIXED["project_commands"])):
        require(item.get("index") == fixed["index"] and item.get("role") == fixed["role"]
                and item.get("argv") == fixed["argv"], "exact dependency/profile argv")
        began = item.get("started_at") is not None
        if began:
            started.append(item)
            require(item.get("shared_deadline_monotonic") == deadline
                    and item.get("stream_offset") == offset
                    and type(item.get("stream_bytes")) is int
                    and 0 <= item["stream_bytes"] <= len(log) - offset,
                    "native stream offsets and shared deadline")
            body = log[offset:offset + item["stream_bytes"]]
            require(identity(body)["sha256"] == item.get("stream_sha256"), "whole retained command stream")
            offset += item["stream_bytes"]
            complete = item.get("stream_complete") is True
            if complete:
                require(item.get("eof") is True and item.get("error") is None
                        and item.get("overflow_probe_base64") is None
                        and item.get("observed_bytes") == item["stream_bytes"]
                        and item.get("observed_sha256") == item["stream_sha256"]
                        and type(item.get("returncode")) is int
                        and item.get("status") == ("PASSED" if item["returncode"] == 0 else "FAILED"),
                        "complete command EOF/exit/identity")
            probe = item.get("overflow_probe_base64")
            if probe is not None:
                decoded = base64.b64decode(probe, validate=True)
                require(len(decoded) == 1 and item.get("status") == "OUTPUT_OVERFLOW"
                        and item.get("observed_bytes") == item["stream_bytes"] + 1
                        and item.get("observed_sha256") == identity(body + decoded)["sha256"]
                        and complete is False, "truthful exact overflow probe")
            began_at = item.get("started_monotonic")
            require(type(began_at) in (int, float) and start <= began_at < float("inf")
                    and item.get("remaining_seconds_at_start") == max(0.0, deadline - began_at),
                    "actual command start consumes shared remaining budget")
            all_eof = all_eof and complete
        else:
            require(item.get("status") in ("NOT_STARTED", "SKIPPED_AFTER_DEPENDENCY_FAILURE", "TIMED_OUT_BEFORE_START")
                    and item.get("returncode") is None and item.get("pid") is None,
                    "unstarted command has no fabricated outcome")
        if index == 1 and began:
            require(rows[0].get("status") == "PASSED" and rows[0].get("returncode") == 0
                    and rows[0].get("stream_complete") is True,
                    "profile target starts only after complete dependency success")
    stream = value.get("stream", {})
    terminal = value.get("status") != "RUNNING" and type(value.get("driver_exit_code")) is int
    require(stream.get("limit_bytes") == FILE_LIMIT and type(stream.get("bytes")) is int
            and 0 <= stream["bytes"] <= len(log) <= FILE_LIMIT,
            "bounded aggregate native stream")
    if terminal:
        require(stream["bytes"] == len(log) == offset and stream.get("sha256") == identity(log)["sha256"],
                "terminal whole aggregate stream identity")
    else:
        require(stream["bytes"] <= len(log), "interrupted progress prefix")
    complete = terminal and bool(started) and all_eof and stream.get("complete") is True and stream.get("overflow") is False
    command_success = (complete and len(started) == 2
        and value.get("status") == "PASSED" and value.get("driver_exit_code") == 0
        and all(item.get("returncode") == 0 and item.get("status") == "PASSED" for item in started))
    success = command_success and phase.get("status") == "passed" and phase.get("runner_exit_code") == 0
    require(value.get("both_commands_succeeded") is command_success,
            "no prefix, timeout, failed or skipped command becomes command success")
    observed_overflow = any(item.get("overflow_probe_base64") is not None for item in rows)
    if terminal:
        require(stream.get("overflow") is observed_overflow, "exact retained overflow qualification")
    if terminal and phase.get("status") not in ("timed-out", "interrupted"):
        require(value["driver_exit_code"] == phase.get("runner_exit_code"), "actual driver/outer exit equality")
    if phase.get("runner_exit_code") == 0:
        require(success, "zero outer exit requires both complete successful commands")
    return {"complete_execution_record": terminal, "complete_native_output": complete,
            "diagnostic_compile_success": success, "started_commands": len(started),
            "commands": rows, "overflow": observed_overflow,
            "qualification": "Diagnostic custody only; last completed profiler event is not a failing-declaration proof.",
            "official_replays": 0, "full_native_acceptance": False}

class API:
    def __init__(self, root, token, authorize, opener=None):
        require(bool(token) and "\n" not in token and "\r" not in token, "API credential absent or malformed")
        self.root, self.token, self.authorize = root, token, authorize
        self.opener = opener or urllib.request.build_opener(urllib.request.ProxyHandler({}), NoRedirect())
        self.sequence = 0

    def request(self, role, method, suffix, payload=None, cap=SMALL_LIMIT, seconds=15):
        require(re.fullmatch(r"[a-z0-9-]+", role) is not None, "HTTP role")
        require(method in ("GET", "POST"), "HTTP method")
        require(suffix.startswith("/git/") and "?" not in suffix and "#" not in suffix and "://" not in suffix, "Git API only")
        require(not any(x in suffix for x in ("/../", "//", "%")), "unsafe API suffix")
        allowed = (method == "GET" and re.fullmatch(r"/git/(?:blobs|trees|commits)/[0-9a-f]{40}", suffix)) or (
            method == "GET" and suffix == "/git/ref/heads/" + FIXED["custody_branch"]) or (
            method == "POST" and suffix in ("/git/blobs", "/git/trees", "/git/commits", "/git/refs"))
        require(bool(allowed), "unlisted Git API route")
        if method == "POST":
            self.authorize()
        encoded = None if payload is None else canonical(payload)
        require(encoded is None or len(encoded) <= JSON_LIMIT, "request JSON exceeds bound")
        self.sequence += 1
        require(self.sequence <= 48, "HTTP call count exceeds bound")
        prefix = "http-" + str(self.sequence).zfill(2) + "-" + role
        request = urllib.request.Request(API_BASE + suffix, data=encoded, method=method,
            headers={"Authorization": "Bearer " + self.token, "Accept": "application/vnd.github+json",
                     "X-GitHub-Api-Version": "2022-11-28", "Accept-Encoding": "identity",
                     "Content-Type": "application/json", "User-Agent": "p196-exact-carrier261419"})
        event = {"role": role, "method": method, "url": API_BASE + suffix, "started": now_text(),
                 "request_identity": None if encoded is None else identity(encoded), "response_status": None,
                 "response_complete": False, "response_identity": None, "error_type": None}
        response = None
        body = bytearray()
        try:
            try:
                response = self.opener.open(request, timeout=remaining(seconds))
            except urllib.error.HTTPError as exc:
                response = exc
            event["response_status"] = response.status
            require(response.headers.get("Content-Encoding", "identity").lower() == "identity", "encoded HTTP response")
            while True:
                remaining(seconds)
                block = response.read(min(65_536, cap + 1 - len(body)))
                if not block:
                    event["response_complete"] = True
                    break
                body.extend(block)
                require(len(body) <= cap, "HTTP response bound exceeded; retained prefix is incomplete")
            raw = bytes(body)
            require(self.token.encode() not in raw, "credential unexpectedly echoed in response")
            require(response.status == (201 if method == "POST" else 200), "unexpected HTTP status " + str(response.status))
            value = parse_json(raw)
            require(isinstance(value, dict), "HTTP JSON object required")
            return value
        except BaseException as exc:
            event["error_type"] = type(exc).__name__
            raise
        finally:
            if response is not None:
                response.close()
            raw = bytes(body)
            event["response_identity"] = identity(raw)
            event["finished"] = now_text()
            if self.token.encode() in raw:
                event["response_withheld"] = "credential echoed; no body persisted"
            else:
                event["response_file"] = prefix + ".json"
                write_new(self.root, prefix + ".json", raw, cap + 1)
            append_journal(self.root, event, self.token)


SMALL_ROLES = ("source-validation.json", "authorization-preflight.stdout", "authorization-preflight.stderr",
               "authorization-exit.json", "test-exit.json", "tests.json", "tests.stdout", "tests.stderr",
               "syntax.stdout", "syntax.stderr", "fresh-admission.json", "fresh-guard.json",
               "compiler-setup.json", "compiler-setup-phase.json", "elan-install.json",
               "diagnostic-admission.json", "diagnostic-admit.json", "diagnostic-result.json", "diagnostic-after.json",
               "job-outcomes.json", "diagnostic-outer-exit.json",
               "authorization.stdout", "authorization.stderr",
               "authorize-control-failure.json", "fresh-control-failure.json", "setup-control-failure.json",
               "admit-control-failure.json", "after-control-failure.json", "publish-control-failure.json",
               "profile-execution.json", "profile-control-failure.json")
LARGE_ROLES = ("fresh-build-before.json", "fresh-build-after.json",
               "diagnostic-profiled-transducer.json", "diagnostic-profiled-transducer.log",
               "compiler-setup-phase.log", "elan-install.log",
               "fresh-guard.log", "diagnostic-admit.log", "diagnostic-after.log",
               "compiler-command-01.log", "compiler-command-02.log", "compiler-command-03.log",
               "compiler-command-04.log", "compiler-command-05.log", "compiler-command-06.log")


def publication_large_bodies(root):
    return {name: C.read_file(root / name, FILE_LIMIT) for name in LARGE_ROLES if (root / name).exists()}

def publish(control, root, bound):
    token = os.environ.pop("GITHUB_TOKEN", "")
    final = {"schema": SCHEMA + ".publication.v1", "status": "FAILED", "source": bound,
             "created_commit": None, "created_tree": None, "actual_ref_readback": None, "error": None,
             "later_provider_terminal": None, "later_artifact_upload": None, "full_native_acceptance": False}
    try:
        tests_passed(root)
        result_path = root / "diagnostic-result.json"
        result = parse_json(C.read_file(result_path, SMALL_LIMIT)) if result_path.exists() else None
        complete = result is not None and result.get("status") == "COMPLETE_DIAGNOSTIC_DATA"
        bodies = publication_large_bodies(root)
        if complete:
            needed = set(LARGE_ROLES)
            require(set(bodies) == needed, "complete diagnostic DATA roles")
            for name, pin in ((FIXED["phase"] + ".log", result["log"]), (FIXED["phase"] + ".json", result["phase"]),
                              ("fresh-build-after.json", result["fresh_after"])):
                C.exact_identity(bodies[name], pin)
        capsule = {"schema": SCHEMA + ".capsule.v1", "source": bound, "records": {}, "absent": [],
                   "full_native_acceptance": False}
        for name in SMALL_ROLES:
            path = root / name
            if path.exists() or path.is_symlink():
                raw = C.read_file(path, SMALL_LIMIT)
                require(token.encode() not in raw, "credential in evidence")
                capsule["records"][name] = {"identity": identity(raw), "encoding": "base64",
                                            "complete_body": base64.b64encode(raw).decode("ascii")}
            else:
                capsule["absent"].append(name)
        bodies["diagnostic-capsule.json"] = canonical(capsule)
        require(len(bodies["diagnostic-capsule.json"]) <= FILE_LIMIT, "bounded complete diagnostic capsule")
        request = {"schema": SCHEMA + ".publication-request.v1", "source": bound,
                   "diagnostic_data_complete": complete, "diagnostic_exit": None if result is None else result.get("diagnostic_exit"),
                   "bodies": {n: identity(b) for n, b in bodies.items()}, "custody_branch": FIXED["custody_branch"],
                   "parents": [], "publication": None, "provider_terminal": None, "upload": None,
                   "full_native_acceptance": False}
        bodies["publication-request.json"] = canonical(request)
        write_new(root, "publication-request.json", bodies["publication-request.json"])
        estimated_http_bytes = sum(4 * ((len(body) + 2) // 3) + 4096 for body in bodies.values()) + 48 * 4096
        require(C.output_bytes(root) + estimated_http_bytes + 1048576 <= C.EVIDENCE_LIMIT,
                "complete DATA and response custody must fit unchanged aggregate bound")
        api = API(root, token, lambda: controls(control, root))
        entries = []
        for number, (name, raw) in enumerate(sorted(bodies.items()), 1):
            require(len(raw) <= FILE_LIMIT and token.encode() not in raw, "bounded credential-free DATA")
            pin = identity(raw)
            posted = api.request("body-" + str(number), "POST", "/git/blobs",
                                 {"encoding": "base64", "content": base64.b64encode(raw).decode("ascii")}, seconds=60)
            require(posted.get("sha") == pin["git_blob"], "posted blob identity")
            observed = api.request("body-read-" + str(number), "GET", "/git/blobs/" + pin["git_blob"],
                                   cap=JSON_LIMIT, seconds=60)
            require(C.decode_blob(observed, pin, FILE_LIMIT) == raw, "complete literal Git readback")
            entries.append({"path": name, "mode": "100644", "type": "blob", "sha": pin["git_blob"]})
        tree = C.git_tree_identity(entries)
        posted = api.request("tree", "POST", "/git/trees", {"tree": entries})
        require(posted.get("sha") == tree, "created raw tree")
        observed = api.request("tree-read", "GET", "/git/trees/" + tree)
        require(observed.get("truncated") is False and C.git_tree_identity(observed["tree"]) == tree, "whole raw tree readback")
        normal = lambda rows: sorted(({k: x[k] for k in ("path", "mode", "type", "sha")} for x in rows), key=lambda x: x["path"])
        require(normal(observed["tree"]) == normal(entries), "exact DATA leaves")
        commit = api.request("commit", "POST", "/git/commits",
                             {"message": "Retain one exact profiled Transducer diagnostic " + os.environ["GITHUB_RUN_ID"] + "/1",
                              "tree": tree, "parents": []})["sha"]
        require(re.fullmatch(r"[0-9a-f]{40}", commit) is not None, "actual custody commit")
        actual = api.request("commit-read", "GET", "/git/commits/" + commit)
        require(actual.get("sha") == commit and actual["tree"]["sha"] == tree and actual.get("parents") == [], "orphan custody")
        ref = "refs/heads/" + FIXED["custody_branch"]
        created = api.request("ref", "POST", "/git/refs", {"ref": ref, "sha": commit})
        require(created.get("ref") == ref and created["object"]["sha"] == commit, "fresh custody ref only")
        observed = api.request("ref-read", "GET", "/git/ref/heads/" + FIXED["custody_branch"])
        require(observed.get("ref") == ref and observed["object"]["sha"] == commit, "actual custody readback")
        final.update(status="DIAGNOSTIC_DATA_CUSTODY_VERIFIED" if complete else "FAILURE_DATA_CUSTODY_VERIFIED",
                     created_commit=commit, created_tree=tree, actual_ref_readback=observed)
    except BaseException as exc:
        final["error"] = C.receipt_error(exc, token)
    finally:
        if C.INTERRUPTED is not None:
            final["status"] = "FAILED"
        final["interruption_signal"] = C.INTERRUPTED
        write_new(root, "publication.json", canonical(final))
        print(json.dumps({"status": final["status"], "commit": final["created_commit"], "tree": final["created_tree"],
                          "full_native_acceptance": False}, sort_keys=True))
    return 0 if final["status"] == "DIAGNOSTIC_DATA_CUSTODY_VERIFIED" else 1

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("command", choices=("authorize", "fresh", "setup", "admit", "profile", "after", "publish"))
    args = parser.parse_args()
    seconds = 180 if args.command == "publish" else 200 if args.command in ("fresh", "after") else 525 if args.command == "setup" else 1230 if args.command == "profile" else 45
    if args.command in ("setup", "profile"):
        # Native compiler work keeps the unchanged outer8GiB/stack/CPU limits.
        C.DEADLINE = time.monotonic() + seconds
        for signum in (signal.SIGTERM, signal.SIGINT, signal.SIGALRM):
            signal.signal(signum, C.signal_stop)
        signal.setitimer(signal.ITIMER_REAL, seconds)
    else:
        C.begin_limits(seconds)
    control, root, repo = paths()
    try:
        bound = controls(control, root)
        if args.command == "authorize":
            write_new(root, "source-validation.json", canonical(bound)); return 0
        tests_passed(root)
        if args.command == "fresh":
            return fresh_admission(control, root, repo, bound)
        if args.command == "setup":
            return compiler_setup(root, repo)
        if args.command == "admit":
            return admit_command(root, repo, bound)
        if args.command == "profile":
            return profile_run(root, repo, bound)
        if args.command == "after":
            return after(root, repo, bound)
        return publish(control, root, bound)
    except BaseException as exc:
        name = args.command + "-control-failure.json"
        write_new(root, name, canonical({"schema": SCHEMA + ".failure.v1", "status": "FAILED",
                                        "error": C.receipt_error(exc), "full_native_acceptance": False}))
        return 1

if __name__ == "__main__":
    raise SystemExit(main())
