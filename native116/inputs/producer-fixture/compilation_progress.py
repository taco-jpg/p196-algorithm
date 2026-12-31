#!/usr/bin/env python3
"""Authenticate one exact same-policy compilation-progress continuation.

Restored build artifacts carry no native acceptance. Preserve and remove the
authenticated donor marker/runtime binding/replay ledger before official runtime
setup, then require a genuinely fresh replay of every complete-current module.
No cache is downloaded and no compiler or checker is invoked by this module.
"""
from __future__ import annotations

import datetime
import json
import os
from pathlib import Path, PurePosixPath
import stat

from compiler_policy_transition import (
    PACKAGE, MAX_BINDING, parse, read_file, require, fingerprint, stable,
    source_contract, TOOLCHAIN, LEAN_COMMIT, CHECKER_COMMIT, VERIFIER_SHA256,
    MODE as FRESH_MODE, execution_contract as policy_execution_contract,
)

MODE = "same-policy-build-progress"
ACTION = "same-policy-compilation-progress-fresh-replay-required"
RUNTIME_STATUS = "AUTHORIZED_SAME_POLICY_BUILD_PROGRESS_RUNTIME_SETUP"
AUTHORIZATION_STATUS = "ROOT_AUTHORIZED_SINGLE_SAME_POLICY_FULL_CONTINUATION"
MAX_CACHE_FILES = 65536
MAX_CACHE_FILE_BYTES = 2 * 1024 * 1024 * 1024
MAX_CACHE_TOTAL_BYTES = 64 * 1024 * 1024 * 1024
CACHE_MARKER = "p196-final-source-cache.json"
LEDGER = "kernel-replay-ok.json"
RUNTIME_BINDING = "p196-runtime-binding.json"
DONOR = {"attempt": 1, "cache_availability": None, "cache_key": "p196-final-j1-progress-3ad700f62bf18fb59012544f819422d0fd376d67c5d2542f801d0c21e110f99c-52508374659-1", "candidate": {"commit": "00e9c97a41d83ffadd6df6d20d6f8a0c3079adf1", "tree": "cf93856c95ce7cdbc468fee77003b0610adbdadd"}, "completed_build_count": None, "controller_commit": "64c1a1cfe4d1f3160d1c56e0db625f1741944f05", "files": {"member-inventory.json": {"identity": {"bytes": 61968, "sha256": "ca25e8c91dfb2a4306e6ca364001ffe387e0b57f2bfc04c030a928d0601170e4", "git_blob": "aa4036dda745afa88daf6036687c8db58880bb48"}, "original_member": None}, "cache-save-guard.json": {"identity": {"bytes": 260, "sha256": "0fbac8195b14017fc4b486709069c1a6315179c931f84bbaeb1bdda92037c589", "git_blob": "7e010c865e99ee6dc719d92ad39022e003f33267"}, "original_member": "cache-save-guard.json"}, "cache-source-check.json": {"identity": {"bytes": 12477, "sha256": "e3345db455eb7494b90db3b5e0bfc592ab18624625e00148cbb3d8c0acdaec14", "git_blob": "a23e5f6d68893d360616e9e0986952ad5bda8b34"}, "original_member": "cache-source-check.json"}, "source-before.json": {"identity": {"bytes": 3215, "sha256": "629fa57c36357409ac0f83e57a045c1b5299a8d95b3b867413941dddbc6f9a5d", "git_blob": "2aecf9d03dc21a9a2fe5038c767e25c0cbce8c95"}, "original_member": "source-before.json"}, "runtime-preparation.json": {"identity": {"bytes": 15573, "sha256": "8a660dc39f3e12cec80ed30d22a0597f069439853807e6982b65726a563a8238", "git_blob": "479b50df6d6bf18b171b4dc5aa37014a69a6ded7"}, "original_member": "runtime/runtime-preparation.json"}, "final-verification.json": {"identity": {"bytes": 1017676, "sha256": "8bdfef84eaafaa0e8cca1ca8f010f0e68699aea635e5bbaceeac632ab6a169c9", "git_blob": "039b02bb0c382866f2b78800de95433a49f9e244"}, "original_member": "final-verification.json"}, "canonical-verification.json": {"identity": {"bytes": 1890, "sha256": "c462c52c738d99d2cbaf2630b4dedba4b0603c542e113804ec3c175fe88b361c", "git_blob": "a097c634d29dfa7458e522c3253406b28113edd3"}, "original_member": "canonical-verification.json"}, "cache-save-phase.json": {"identity": {"bytes": 2192, "sha256": "548476bd408df9e826c839ac85b1da2cc010fae42fdad546ad2ef3b4acf781bf", "git_blob": "9ca4fe99d2fdfa8d9266bc0bef35822310c4ab5b"}, "original_member": "cache-save-phase.json"}, "job-outcomes.json": {"identity": {"bytes": 2636, "sha256": "4a1ff61585e5c0dc751bddcd50d6f00af54aa5d77a6e5e1640921a8ef431dcc1", "git_blob": "b0f783b4c61c5c81286f6e6ac15f34bb8bff38f0"}, "original_member": "job-outcomes.json"}, "final-binding.json": {"identity": {"bytes": 13501131, "sha256": "3ad700f62bf18fb59012544f819422d0fd376d67c5d2542f801d0c21e110f99c", "git_blob": "6e048b8aa084b48eaf490abda69982cece189365"}, "original_member": None}}, "job_id": "162447547240", "marker": {"bytes": 11853620, "sha256": "5c0630f89adeaf706bdfb3dcbbf0251eec60a6eca9ec6813a905133be4a75525"}, "native_acceptance": False, "original_data_commit": "d70d624c769aa01f045ec7730fb71e056b4617a9", "ref": "refs/heads/maintenance/subject-migration-final-full301-f23-f25-r1", "run_id": "52508374659", "runtime_key": {"checker_commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f", "checker_native": {"bytes": 154840392, "sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"}, "compiler_policy": {"checker_argv_prefix": [], "competing_thread_options": "rejected-before-native", "compiler_argv_prefix": ["-j1"], "policy_id": "lean419-compiler-explicit-j1-v1", "runtime_preparer_sha256": "9f222bf375eba60a203dafec1dcf8ae27b117c89d60783e952eaa5303b9c2087", "schema_version": 1, "wrapper_template_sha256": "318e6a103bbbd71907e7fd4078fc8c719248b119312f6a020b82d7e4570a4554"}, "lean_commit": "6caaee842e9495688c1567e78c0e68dbb96942aa", "lean_native": {"bytes": 8880, "sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"}, "lean_version": "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)", "toolchain": "leanprover/lean4:v4.19.0"}, "schema": "p196.same-policy-full-progress.donor.v1", "source_counts": {"active_modules": 7492, "mathematical_inputs": 8181, "native_inputs": 8185, "registered_endpoints": 13362, "registered_projects": 685, "registry_fragments": 685, "tracked_files": 36503}}
DONOR_BOUND_EXECUTION = {"accepted_unchanged_count_required": 0, "cache_fallback_allowed": False, "cache_restore_allowed": True, "compilation_progress_only": True, "donor": {"attempt": 1, "cache_availability": None, "cache_key": "p196-final-j1-progress-5fb7b206a2033d6fc0c65d3278c8d94cb9bb55129435682dd02811dc13424fdb-52441574576-1", "candidate": {"commit": "00e9c97a41d83ffadd6df6d20d6f8a0c3079adf1", "tree": "cf93856c95ce7cdbc468fee77003b0610adbdadd"}, "completed_build_count": None, "controller_commit": "bae9e5842ea58076f1ebaaca102e8846daa67429", "files": {"cache-save-guard.json": {"identity": {"bytes": 259, "git_blob": "8e407dd2ce4514fe9df0475b37e1bccf9754dba3", "sha256": "c3adbb07bb6d0c43aebdd096753535b8c7618d7804933d7dc458674141d1bbab"}, "original_member": "cache-save-guard.json"}, "cache-save-phase.json": {"identity": {"bytes": 2192, "git_blob": "f40fb712dee3ff8b85e350759257b7eb03cdff24", "sha256": "f6e9c852bd886a7e5a369346da962e2cc872d7dbe00c69dc4c2d5cc1f9174af3"}, "original_member": "cache-save-phase.json"}, "cache-source-check.json": {"identity": {"bytes": 12475, "git_blob": "69786d83986633044608948446825597988804b1", "sha256": "ace52551ebfab20b48d58641ec4f52b511e4b33e72bd888038178e693f4ebba5"}, "original_member": "cache-source-check.json"}, "canonical-verification.json": {"identity": {"bytes": 1890, "git_blob": "260552e388f2aa9b15d252b9ab7fa0c8465b68a5", "sha256": "cbc1adaf9870e820e2bcca19bbdab4970b73e27398debe6299bf7bd86599d12a"}, "original_member": "canonical-verification.json"}, "final-binding.json": {"identity": {"bytes": 13501130, "git_blob": "741fefc214d940e85ecf3bd9eea53390009b47c9", "sha256": "5fb7b206a2033d6fc0c65d3278c8d94cb9bb55129435682dd02811dc13424fdb"}, "original_member": None}, "final-verification.json": {"identity": {"bytes": 1017676, "git_blob": "6d08ca673c7c26e1820f9def638bcd099b9fbf8d", "sha256": "14c7851a6e7eeaeea4dcafb481e4bd98e27caf696555d1d186716c4231aca41a"}, "original_member": "final-verification.json"}, "job-outcomes.json": {"identity": {"bytes": 2636, "git_blob": "dd20cdefdb5af345adfd996a1bdd71ebd405f25a", "sha256": "3786bb65034ba48383e3f7fcfccce270784336257fa36887a1626da2a8fdae01"}, "original_member": "job-outcomes.json"}, "member-inventory.json": {"identity": {"bytes": 61896, "git_blob": "bd0602925dc33a2e3d0b3a486ae897f050c7bfb4", "sha256": "7ac1fd39805b59f9737ad09a5a7dcf07d4979d312aca707af1527a712e7b58d4"}, "original_member": None}, "runtime-preparation.json": {"identity": {"bytes": 15573, "git_blob": "27176980b51c4d9e375fb1953fe2222608ace849", "sha256": "60873423b942eaa81d61ccdb732259a3cdc7c60533b92022ded29a7a6deaa99e"}, "original_member": "runtime/runtime-preparation.json"}, "source-before.json": {"identity": {"bytes": 3215, "git_blob": "a6a4140c841c28509adc009ae8102fb934228d8f", "sha256": "ff2de66b710703f6bcb1c11e4b1c8600ed29f89e8d73a4f256c45a69f77565f7"}, "original_member": "source-before.json"}}, "job_id": "162225651832", "marker": {"bytes": 8014721, "sha256": "a7122190e8276317615533401f060b6f71fd2c13735fd93148144a1527512f6b"}, "native_acceptance": False, "original_data_commit": "c25609d39aa4bbeb5cdfdb26e99921c751760eb0", "ref": "refs/heads/maintenance/subject-migration-final-full301-f23-f25-r1", "run_id": "52441574576", "runtime_key": {"checker_commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f", "checker_native": {"bytes": 154840392, "sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"}, "compiler_policy": {"checker_argv_prefix": [], "competing_thread_options": "rejected-before-native", "compiler_argv_prefix": ["-j1"], "policy_id": "lean419-compiler-explicit-j1-v1", "runtime_preparer_sha256": "9f222bf375eba60a203dafec1dcf8ae27b117c89d60783e952eaa5303b9c2087", "schema_version": 1, "wrapper_template_sha256": "318e6a103bbbd71907e7fd4078fc8c719248b119312f6a020b82d7e4570a4554"}, "lean_commit": "6caaee842e9495688c1567e78c0e68dbb96942aa", "lean_native": {"bytes": 8880, "sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"}, "lean_version": "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)", "toolchain": "leanprover/lean4:v4.19.0"}, "schema": "p196.same-policy-full-progress.donor.v1", "source_counts": {"active_modules": 7492, "mathematical_inputs": 8181, "native_inputs": 8185, "registered_endpoints": 13362, "registered_projects": 685, "registry_fragments": 685, "tracked_files": 36503}}, "fresh_official_replays_required": 7492, "inherited_replay_acceptance": False, "mode": "same-policy-build-progress", "native_acceptance": False, "prior_probe_success_required": False, "schema": "p196.compiler-policy.same-policy-full-continuation.v1", "source_state_sha256": "983a344ed5845fc124c3cc2eba2bcc4fd8733035f8519b75b2cce7562646bbb0"}

POLICY_FENCE_TRANSITION = {"before": {"bytes": 22363, "sha256": "846ba695e62bc19cce9df618ab0904158baab8f4a589cbd62aac59b0767f9a08"}, "after": {"bytes": 22363, "sha256": "80569bdd0b5f9d5a7a4e7d4e2c9084278621c79a53f0c12364f59c21a83539b4"}}
GATE_MODE_TRANSITION = {"before": {"bytes": 31692, "sha256": "4ee14e101f57e98d6c62d791bcce7287a7c87e2d88e965c163875ffaba538093"}, "after": {"bytes": 31692, "sha256": "4ee14e101f57e98d6c62d791bcce7287a7c87e2d88e965c163875ffaba538093"}}


def execution_contract(source):
    return {
        "schema": "p196.compiler-policy.same-policy-full-continuation.v1",
        "mode": MODE, "source_state_sha256": fingerprint(source),
        "donor": DONOR, "cache_restore_allowed": True,
        "cache_fallback_allowed": False, "compilation_progress_only": True,
        "inherited_replay_acceptance": False,
        "fresh_official_replays_required": source["counts"]["active_modules"],
        "accepted_unchanged_count_required": 0,
        "prior_probe_success_required": False, "native_acceptance": False,
    }


def require_donor_relation(binding, donor):
    old_source = source_contract(donor)
    require({"commit": binding["candidate_commit"], "tree": binding["candidate_tree"]} == DONOR["candidate"]
            and binding["candidate_commit"] == donor["candidate_commit"]
            and binding["candidate_tree"] == donor["candidate_tree"]
            and binding["source"] == old_source
            and binding["source"]["counts"] == DONOR["source_counts"],
            "Compilation progress belongs to a different complete candidate/source domain")
    require(binding["runtime_contract"] == donor["runtime_contract"]
            and binding["native_command"] == donor["native_command"]
            and binding["cache_epoch"] == donor["cache_epoch"],
            "Compiler, verifier command, resource policy or cache epoch changed")
    changed = {"compilation_progress.py", "cache_metadata_preflight.py",
               "test_compiler_policy_transition.py", "workflow.yml.in"}
    require(len(binding["control_files"]) == len(donor["control_files"]) == 12
            and set(binding["control_files"]) == set(donor["control_files"]),
            "Continuation control-file domain differs")
    policy_name = "compiler_policy_transition.py"
    require(donor["control_files"].get(policy_name) == POLICY_FENCE_TRANSITION["before"]
            and binding["control_files"].get(policy_name) == POLICY_FENCE_TRANSITION["after"],
            "Only the exact reviewed assembly33/transport35 policy transition is admitted")
    gate_name = "final_full_gate.py"
    require(donor["control_files"].get(gate_name) == GATE_MODE_TRANSITION["before"]
            and binding["control_files"].get(gate_name) == GATE_MODE_TRANSITION["after"],
            "Only the exact reviewed complete-contract mode gate transition is admitted")
    require(all(binding["control_files"][name] == value
                for name, value in donor["control_files"].items()
                if name not in changed and name not in (policy_name, gate_name)),
            "An unchanged phase/runtime/checker/report/literal control differs")
    execution = donor["compiler_policy_execution"]
    require(execution == DONOR_BOUND_EXECUTION,
            "Donor was not the exact separately bound same-policy progress attempt")


def load_donor(binding):
    values, pins = {}, {}
    for name, item in DONOR["files"].items():
        observed, raw = read_file(PACKAGE / "inputs/compilation-progress" / name, MAX_BINDING, True)
        require(observed == item["identity"], "Original donor record differs: " + name)
        values[name], pins[name] = parse(raw), observed
    require_donor_relation(binding, values["final-binding.json"])
    inventory = values["member-inventory.json"]
    members = inventory.get("members")
    require(type(members) is list and len(members) == inventory.get("regular_members") == 58
            and inventory.get("status") == "COMPLETE_ORIGINAL_ZIP_AND_ALL_OBSERVED_MEMBERS_DATA_ONLY",
            "Original donor member custody differs")
    by_path = {}
    for item in members:
        require(type(item) is dict and item.get("path") not in by_path, "Duplicate original donor member")
        by_path[item["path"]] = item
    for name, item in DONOR["files"].items():
        if item["original_member"] is not None:
            original = by_path.get(item["original_member"], {})
            body = original.get("complete_body", {})
            require({key: body.get(key) for key in ("bytes", "sha256", "git_blob")} == pins[name]
                    and original.get("member_read_status") == "COMPLETE_SIZE_CRC_HASH_READBACK",
                    "Donor record is not its complete retained original: " + name)
    before, runtime = values["source-before.json"], values["runtime-preparation.json"]
    old = values["final-binding.json"]
    expected_source = {key: value for key, value in old["source"].items()
                       if key not in ("tracked_inventory", "native_inputs",
                                      "mathematical_inputs", "source_modules_sha256")}
    require(before.get("status") == "ready-for-full-verification"
            and before.get("source") == expected_source
            and before.get("runtime") == DONOR["runtime_key"]
            and before.get("runtime_receipt") == {
                key: pins["runtime-preparation.json"][key] for key in ("bytes", "sha256")},
            "Original complete source/runtime guard differs")
    provider = before["provider_context"]
    require(provider.get("GITHUB_SHA") == DONOR["controller_commit"]
            and provider.get("GITHUB_RUN_ID") == DONOR["run_id"]
            and provider.get("GITHUB_RUN_ATTEMPT") == str(DONOR["attempt"])
            and provider.get("GITHUB_REPOSITORY") == "taco-jpg/p196-algorithm"
            and provider.get("GITHUB_JOB") == "native"
            and provider.get("P196_CANDIDATE_COMMIT") == DONOR["candidate"]["commit"]
            and provider.get("P196_CANDIDATE_TREE") == DONOR["candidate"]["tree"],
            "Original donor provider/source identity differs")
    phase, saved = values["canonical-verification.json"], values["cache-save-phase.json"]
    require(phase.get("run") == saved.get("run") == provider
            and phase.get("status") == "timed-out" and phase.get("returncode") == -9
            and phase.get("runner_exit_code") == 124 and phase.get("timeout_seconds") == 18480
            and phase.get("interruption_signal") is None
            and saved.get("status") == "passed" and saved.get("returncode") == 0
            and saved.get("runner_exit_code") == 0 and saved.get("interruption_signal") is None,
            "Original timeout or progress-preservation phase differs")
    report = values["final-verification.json"]
    require(report.get("status") == "incomplete" and report.get("mode") == "full"
            and report.get("source_commit") == DONOR["candidate"]["commit"]
            and report.get("source_modules_sha256") == old["source"]["source_modules_sha256"]
            and set(report.get("phases", {})) == {"rules"}
            and report["phases"]["rules"].get("status") == "passed",
            "Original failed donor report must remain incomplete")
    require(values["cache-save-guard.json"].get("status") == "source-bound-progress-preserved"
            and values["cache-save-guard.json"].get("marker") == DONOR["marker"]
            and values["cache-save-guard.json"].get("native_acceptance") == "not-asserted"
            and values["job-outcomes.json"]["steps"]["cache_save"]["outcome"] == "success"
            and values["job-outcomes.json"]["steps"]["canonical_gate"]["outcome"] == "failure",
            "Original donor cache-save outcome differs")
    require(runtime.get("status") == "tools-prepared"
            and runtime.get("compiler_policy") == binding["runtime_contract"]["compiler_policy"]
            and runtime.get("replay_cache", {}).get("action") == "fresh-ledger-required"
            and runtime["replay_cache"].get("previous_binding_matches") is False
            and runtime.get("compiler_policy_transition", {}).get("inherited_replay_acceptance") is False,
            "Original donor runtime policy or replay boundary differs")
    return values, pins


def require_authorized(binding, auth):
    require(auth.get("progress_donor") == DONOR
            and auth.get("compilation_progress_only") is True
            and auth.get("fresh_official_replays_required") == binding["source"]["counts"]["active_modules"]
            and auth.get("accepted_unchanged_count_required") == 0
            and auth.get("branch") == DONOR["ref"]
            and os.environ.get("GITHUB_RUN_ID") != DONOR["run_id"]
            and os.environ.get("GITHUB_SHA") != DONOR["controller_commit"],
            "A separate exact Root continuation authority is required")
    load_donor(binding)



def cache_census(cache, require_runtime_binding=True):
    """Stream every transported cache file and record its exact permission mode."""
    cache = Path(cache)
    require(cache.is_dir() and not cache.is_symlink(), "Missing regular restored cache")
    require(all(parent.is_dir() and not parent.is_symlink() for parent in cache.parents),
            "Restored cache traverses a nonregular parent")
    allowed = {"build", LEDGER, RUNTIME_BINDING, CACHE_MARKER}
    require({item.name for item in cache.iterdir()} <= allowed,
            "An untransported project-cache entry was restored")
    files, directories, total = {}, [], 0
    build = cache / "build"
    require(build.is_dir() and not build.is_symlink(), "Missing regular restored build directory")
    for directory, children, names in os.walk(build, followlinks=False):
        directory = Path(directory)
        require(stat.S_ISDIR(directory.lstat().st_mode) and not directory.is_symlink(),
                "Restored build directory is not regular")
        relative = directory.relative_to(cache).as_posix()
        require(len(relative.encode()) <= 4096, "Cache directory path is too long")
        directories.append(relative)
        require(len(directories) <= MAX_CACHE_FILES, "Cache directory census exceeded its bound")
        for child in children:
            path = directory / child
            require(stat.S_ISDIR(path.lstat().st_mode) and not path.is_symlink(),
                    "Restored cache contains a nonregular directory")
        for name in names:
            path = directory / name
            before = path.lstat()
            info, _ = read_file(path, MAX_CACHE_FILE_BYTES)
            require(stable(before) == stable(path.lstat()), "Cache file or mode changed while censusing")
            relative = path.relative_to(cache).as_posix()
            require(len(relative.encode()) <= 4096, "Cache file path is too long")
            files[relative] = {key: info[key] for key in ("sha256", "bytes")}
            files[relative]["mode"] = oct(stat.S_IMODE(before.st_mode))
            total += info["bytes"]
            require(len(files) <= MAX_CACHE_FILES and total <= MAX_CACHE_TOTAL_BYTES,
                    "Complete cache census exceeded its finite bound")
    for name in (LEDGER, RUNTIME_BINDING):
        path = cache / name
        if path.exists() or path.is_symlink():
            before = path.lstat()
            info, _ = read_file(path, MAX_BINDING)
            require(stable(before) == stable(path.lstat()), "Cache metadata changed while censusing")
            files[name] = {key: info[key] for key in ("sha256", "bytes")}
            files[name]["mode"] = oct(stat.S_IMODE(before.st_mode))
            total += info["bytes"]
            require(len(files) <= MAX_CACHE_FILES and total <= MAX_CACHE_TOTAL_BYTES,
                    "Complete cache metadata census exceeded its finite bound")
    require(not require_runtime_binding or RUNTIME_BINDING in files,
            "Restored progress has no complete policy-aware runtime binding")
    return {"files": dict(sorted(files.items())), "directories": sorted(directories)}


def build_only(census):
    return {"files": {name: value for name, value in census["files"].items()
                      if name.startswith("build/")}, "directories": census["directories"]}


def retain(directory, name, raw):
    directory = Path(directory)
    require(directory.is_dir() and not directory.is_symlink(), "Missing external evidence directory")
    require(PurePosixPath(name).name == name and name not in ("", ".", ".."),
            "Invalid progress evidence name")
    destination = directory / name
    with destination.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    observed, reread = read_file(destination, MAX_BINDING, True)
    require(reread == raw, "Original progress evidence was not fully retained")
    return observed


def write_record(directory, name, value):
    return retain(directory, name, (json.dumps(value, indent=2, sort_keys=True) + "\n").encode())


def read_record(evidence, name, maximum=1024 * 1024):
    pin, raw = read_file(Path(evidence) / name, maximum, True)
    return parse(raw), pin



def validate_metadata(evidence, config=None):
    """Metadata is an availability prerequisite, never cache-content proof."""
    config = DONOR if config is None else config
    import cache_metadata_preflight as metadata
    target = metadata.selected_target(STRONG_MODE if config is not DONOR else MODE)
    value, pin = read_record(evidence, "cache-metadata-preflight.json")
    request, request_pin = read_record(evidence, "cache-metadata-request.json")
    phase, phase_pin = read_record(evidence, "cache-metadata-phase.json")
    response_pin, response_raw = read_file(Path(evidence) / "cache-metadata-response.body",
                                           metadata.MAX_RESPONSE, True)
    require(value.get("schema") == "p196.same-policy-full-progress.cache-metadata-preflight.v1"
            and value.get("status") == "EXACT_KEY_REF_PRESENT_METADATA_ONLY"
            and value.get("repository") == metadata.REPOSITORY
            and value.get("ref") == config["ref"] == target["ref"]
            and value.get("key") == config["cache_key"] == target["key"]
            and value.get("endpoint") == request.get("endpoint") == target["url"]
            and value.get("request_initiations") == 1
            and value.get("response_complete") is True
            and value.get("response_retained") is True and value.get("http_status") == 200
            and value.get("native_acceptance") is False
            and value.get("cache_restore_performed") is False
            and value.get("error") is None,
            "The exact one-request cache metadata preflight did not pass")
    response = value.get("response", {})
    require(response.get("path") == "cache-metadata-response.body"
            and {key: response.get(key) for key in ("bytes", "sha256", "git_blob")} == response_pin
            and value.get("response_observed_identity") == response_pin
            and request.get("schema") == "p196.same-policy-full-progress.cache-metadata-request.v1"
            and request.get("method") == "GET"
            and request.get("redirects_allowed") is False
            and request.get("automatic_retry") is False
            and request.get("token_retained") is False,
            "Complete original metadata request/response differs")
    parsed = parse(response_raw)
    entries = parsed.get("actions_caches")
    require(type(parsed.get("total_count")) is int and type(entries) is list
            and 0 <= parsed["total_count"] <= 100 and len(entries) == parsed["total_count"]
            and value.get("total_count") == parsed["total_count"],
            "The complete metadata page is not bounded")
    matches = [item for item in entries if type(item) is dict
               and item.get("key") == config["cache_key"] and item.get("ref") == config["ref"]]
    require(matches and value.get("matching_caches") == matches,
            "The exact donor key/ref is not present in the original metadata response")
    require(phase.get("phase") == "cache-metadata-phase"
            and phase.get("status") == "passed" and phase.get("returncode") == 0
            and phase.get("runner_exit_code") == 0 and phase.get("interruption_signal") is None
            and phase.get("timeout_seconds") == 45 and phase.get("argv_exact") is True
            and phase.get("argv") == [os.environ["P196_PYTHON"], "-I", "-B",
                                      str(PACKAGE / "cache_metadata_preflight.py")]
            and phase.get("cwd") == os.environ["GITHUB_WORKSPACE"],
            "Original metadata wrapper did not complete its exact command")
    for key in ("GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_RUN_ID",
                "GITHUB_RUN_ATTEMPT", "P196_CANDIDATE_COMMIT", "P196_CANDIDATE_TREE"):
        require(phase.get("run", {}).get(key) == os.environ.get(key),
                "Metadata wrapper belongs to a different actual provider/source context")
    log_pin, _raw = read_file(Path(evidence) / "cache-metadata-phase.log", 1024 * 1024, True)
    log = phase.get("log", {})
    require(log.get("path") == "cache-metadata-phase.log"
            and {key: log.get(key) for key in ("bytes", "sha256")} == {
                key: log_pin[key] for key in ("bytes", "sha256")}
            and log.get("finalization") == "completed"
            and log.get("file_fsync_succeeded") is True
            and log.get("stdout_forwarded_completely") is True,
            "Complete original metadata command log differs")
    return {"preflight": pin, "request": request_pin, "response": response_pin,
            "phase": phase_pin, "log": log_pin}



def stage_progress(root, evidence, donor, config=None):
    """Preserve the complete authenticated census before removing only its metadata."""
    config = DONOR if config is None else config
    cache, evidence = Path(root) / "lean/.lake", Path(evidence)
    marker_pin, marker_raw = read_file(cache / CACHE_MARKER, MAX_BINDING, True)
    retained = {CACHE_MARKER: retain(evidence, "progress-restored-cache-marker.json", marker_raw)}
    require({key: marker_pin[key] for key in ("bytes", "sha256")} == config["marker"],
            "The exact saved donor marker was not restored")
    saved = parse(marker_raw)
    require(type(saved) is dict and set(saved) == {
                "schema_version", "source", "runtime", "contents", "native_acceptance"}
            and saved.get("schema_version") == 1
            and saved.get("source") == donor["source-before.json"]["cache_source"]
            and saved.get("runtime") == config["runtime_key"]
            and saved.get("native_acceptance") == "not-asserted; inspect original full report and final receipt",
            "Restored marker source/runtime/acceptance boundary differs")
    census = cache_census(cache)
    require(saved.get("contents") == census, "Restored file/mode/directory census differs from the donor")
    census_pin = write_record(evidence, "progress-restored-census.json", census)
    metadata_pins = {}
    for name in (RUNTIME_BINDING, LEDGER):
        path = cache / name
        if name not in census["files"]:
            require(not path.exists() and not path.is_symlink(), "Unlisted cache metadata exists")
            continue
        info, raw = read_file(path, MAX_BINDING, True)
        require({key: info[key] for key in ("sha256", "bytes")} == {
                    key: census["files"][name][key] for key in ("sha256", "bytes")}
                and oct(stat.S_IMODE(path.lstat().st_mode)) == census["files"][name]["mode"],
                "Authenticated cache metadata changed")
        if name == RUNTIME_BINDING:
            require(parse(raw) == donor["runtime-preparation.json"]["replay_cache"]["expected"],
                    "Restored runtime binding has a different compiler/checker/verifier policy")
        retained[name] = retain(evidence, "progress-restored-" + name, raw)
        metadata_pins[name] = info
    require(read_file(cache / CACHE_MARKER, MAX_BINDING)[0] == marker_pin
            and cache_census(cache) == census, "Restored progress changed before retirement")
    # All complete originals and the observed census are now fsynced and read back.
    retired = []
    for name in (LEDGER, RUNTIME_BINDING, CACHE_MARKER):
        path = cache / name
        expected = marker_pin if name == CACHE_MARKER else metadata_pins.get(name)
        if expected is not None:
            require(read_file(path, MAX_BINDING)[0] == expected,
                    "Progress metadata changed before authenticated removal")
            path.unlink()
            retired.append(name)
    after = cache_census(cache, require_runtime_binding=False)
    require(after == build_only(census)
            and not any((cache / name).exists() or (cache / name).is_symlink()
                        for name in (LEDGER, RUNTIME_BINDING, CACHE_MARKER)),
            "Only complete donor build artifacts may remain before fresh runtime setup")
    return {
        "schema": "p196.same-policy-full-progress.restored-build.v1",
        "preserved_originals": retained, "observed_census": census_pin,
        "build_census_sha256": fingerprint(build_only(census)),
        "restored_file_count": len(census["files"]),
        "restored_file_bytes": sum(value["bytes"] for value in census["files"].values()),
        "retired_metadata": retired, "build_artifacts_preserved": True,
        "inherited_replay_acceptance": False, "native_acceptance": False,
    }


def cache_check(root, evidence, binding, summary, binding_pin, authorization_pin, literal_pin):
    config = selected_donor(binding)
    require(os.environ.get("P196_RESTORED_CACHE_HIT") == "true"
            and os.environ.get("P196_RESTORED_CACHE_KEY") == config["cache_key"],
            "Exact provider cache restore did not succeed; no fallback is admitted")
    evidence = Path(evidence).resolve()
    require(evidence.is_relative_to(Path(os.environ["RUNNER_TEMP"]).resolve())
            and not evidence.is_relative_to(Path(root).resolve()),
            "Progress evidence must remain outside the candidate")
    metadata = validate_metadata(evidence, config)
    donor, donor_pins = (load_strong_donor(binding) if
                         binding["compiler_policy_execution"]["mode"] == STRONG_MODE else load_donor(binding))
    progress = stage_progress(root, evidence, donor, config)
    value = {
        "schema_version": 1, "action": ACTION, "source": summary,
        "cache_source": {
            "binding_sha256": binding_pin["sha256"],
            "candidate_commit": binding["candidate_commit"], "candidate_tree": binding["candidate_tree"],
            "tracked_fingerprint_sha256": binding["source"]["tracked_fingerprint_sha256"],
            "mathematical_fingerprint_sha256": binding["source"]["mathematical_fingerprint_sha256"],
            "cache_epoch": binding["cache_epoch"]},
        "previous_marker": progress["preserved_originals"][CACHE_MARKER],
        "native_verification": "not-run", "main_updated": False,
        "recorded_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "compiler_policy": binding["runtime_contract"]["compiler_policy"],
        "policy_binding": binding_pin, "root_policy_authorization": authorization_pin,
        "literal_audit_inputs": literal_pin,
        "compilation_progress": {**progress, "donor": config,
                                  "donor_record_pins": donor_pins, "metadata": metadata},
    }
    raw = (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()
    require(len(raw) <= 1024 * 1024, "Compact continuation preflight exceeded the unchanged read bound")
    retain(evidence, "cache-source-check.json", raw)
    return value



def retained_progress(evidence, receipt, binding):
    config = selected_donor(binding)
    progress = receipt.get("compilation_progress", {})
    require(receipt.get("action") == ACTION
            and receipt.get("native_verification") == "not-run"
            and receipt.get("main_updated") is False
            and receipt.get("compiler_policy") == binding["runtime_contract"]["compiler_policy"]
            and progress.get("schema") == "p196.same-policy-full-progress.restored-build.v1"
            and progress.get("donor") == config
            and progress.get("donor_record_pins") == {
                name: item["identity"] for name, item in config["files"].items()}
            and progress.get("build_artifacts_preserved") is True
            and progress.get("inherited_replay_acceptance") is False
            and progress.get("native_acceptance") is False,
            "Continuation preflight has a different donor or acceptance boundary")
    saved, marker_pin = read_record(evidence, "progress-restored-cache-marker.json", MAX_BINDING)
    census, census_pin = read_record(evidence, "progress-restored-census.json", MAX_BINDING)
    preserved = progress.get("preserved_originals", {})
    require(marker_pin == receipt.get("previous_marker") == preserved.get(CACHE_MARKER)
            and {key: marker_pin[key] for key in ("bytes", "sha256")} == config["marker"]
            and census_pin == progress.get("observed_census")
            and saved.get("contents") == census
            and saved.get("runtime") == config["runtime_key"],
            "Complete preserved marker/census differs from the exact donor")
    expected_names = {CACHE_MARKER, RUNTIME_BINDING}
    if LEDGER in census["files"]:
        expected_names.add(LEDGER)
    require(set(preserved) == expected_names
            and progress.get("retired_metadata") == [
                name for name in (LEDGER, RUNTIME_BINDING, CACHE_MARKER) if name in expected_names],
            "Preserved/retired metadata domain differs")
    for name in expected_names - {CACHE_MARKER}:
        observed, raw = read_file(Path(evidence) / ("progress-restored-" + name), MAX_BINDING, True)
        require(observed == preserved[name]
                and {key: observed[key] for key in ("bytes", "sha256")} == {
                    key: census["files"][name][key] for key in ("bytes", "sha256")},
                "A complete preserved runtime binding or ledger changed")
        if name == RUNTIME_BINDING:
            previous = parse(raw)
            require(previous.get("schema_version") == 2
                    and previous.get("compiler_policy") == binding["runtime_contract"]["compiler_policy"]
                    and previous.get("toolchain") == TOOLCHAIN
                    and previous.get("lean_commit") == LEAN_COMMIT
                    and previous.get("checker_commit") == CHECKER_COMMIT
                    and previous.get("lean_native_sha256") == config["runtime_key"]["lean_native"]["sha256"]
                    and previous.get("checker_native_sha256") == config["runtime_key"]["checker_native"]["sha256"]
                    and previous.get("verifier_sha256") == VERIFIER_SHA256,
                    "The preserved donor runtime policy differs")
    expected_build = build_only(census)
    require(progress.get("build_census_sha256") == fingerprint(expected_build)
            and progress.get("restored_file_count") == len(census["files"])
            and progress.get("restored_file_bytes") == sum(x["bytes"] for x in census["files"].values()),
            "Observed cache counts or complete build fingerprint differ")
    return expected_build


def runtime_preflight(root, evidence, binding, binding_pin, authorization_pin, policy):
    receipt, receipt_pin = read_record(evidence, "cache-source-check.json")
    require(receipt.get("policy_binding") == binding_pin
            and receipt.get("root_policy_authorization") == authorization_pin
            and receipt.get("compiler_policy") == policy,
            "Runtime did not consume the exact Root-bound continuation preflight")
    expected_build = retained_progress(evidence, receipt, binding)
    cache = Path(root) / "lean/.lake"
    require(cache_census(cache, require_runtime_binding=False) == expected_build
            and not any((cache / name).exists() or (cache / name).is_symlink()
                        for name in (CACHE_MARKER, RUNTIME_BINDING, LEDGER)),
            "Authenticated build progress changed or old replay metadata remains")
    return {
        "status": RUNTIME_STATUS, "binding": binding_pin, "preflight": receipt_pin,
        "root_authorization": authorization_pin, "compiler_policy": policy,
        "restored_build_census_sha256": fingerprint(expected_build),
        "preserved_originals": receipt["compilation_progress"]["preserved_originals"],
        "inherited_replay_acceptance": False, "native_acceptance": False,
    }


def validate_before(root, evidence, binding, runtime_key, runtime,
                    receipt, binding_pin, authorization_pin):
    config = selected_donor(binding)
    if binding.get("compiler_policy_execution", {}).get("mode") == STRONG_MODE:
        require_strong_job_budget(evidence)
    original, receipt_pin = read_record(evidence, "cache-source-check.json")
    require(original == receipt
            and receipt.get("policy_binding") == binding_pin
            and receipt.get("root_policy_authorization") == authorization_pin,
            "Actual continuation preflight changed")
    expected_build = retained_progress(evidence, receipt, binding)
    setup = runtime.get("compiler_policy_transition", {})
    require(setup.get("status") == RUNTIME_STATUS
            and setup.get("binding") == binding_pin and setup.get("preflight") == receipt_pin
            and setup.get("root_authorization") == authorization_pin
            and setup.get("compiler_policy") == binding["runtime_contract"]["compiler_policy"]
            and setup.get("restored_build_census_sha256") == fingerprint(expected_build)
            and setup.get("preserved_originals") == receipt["compilation_progress"]["preserved_originals"]
            and setup.get("inherited_replay_acceptance") is False
            and setup.get("native_acceptance") is False
            and runtime_key == config["runtime_key"],
            "Prepared official runtime differs from the exact donor compiler/checker policy")
    cache = Path(root) / "lean/.lake"
    current = cache_census(cache)
    require(build_only(current) == expected_build
            and set(current["files"]) == set(expected_build["files"]) | {RUNTIME_BINDING}
            and not (cache / CACHE_MARKER).exists() and not (cache / CACHE_MARKER).is_symlink()
            and not (cache / LEDGER).exists() and not (cache / LEDGER).is_symlink(),
            "Build artifacts changed during runtime setup or replay acceptance was inherited")
    # The caller next runs its unchanged require_fresh_replay_start predicate,
    # including previous_binding_matches=False and no prior/quarantine receipts.


STRONG_MODE = "same-strong-policy-build-progress"
STRONG_AUTHORIZATION_SCHEMA = "p196.full-strong-progress.main-execution-authorization.v1"
STRONG_AUTHORIZATION_STATUS = "ROOT_AUTHORIZED_SINGLE_STRONG_POLICY_FULL_CONTINUATION"
STRONG_TARGET = {
    "run_id": "52808440909", "attempt": 1, "ref": "refs/heads/main",
    "job_id": "163463671890",
    "controller_commit": "53e3407bbf925d90e439a2aa7286cd5b9c75d9b6",
    "candidate": {"commit": "b283d2db20630113f53ca5f8ceff7d8212218480",
                  "tree": "4efae2793ddcbb93993fda3933a239dbdb728546"},
    "cache_key": "p196-final-strong-fresh-810cb3bbcf5e648d385198ff349718b314ae88f20e577bfcb6f385da3c0cf07d-52808440909-1",
    "binding": {"bytes": 12045248,
                "sha256": "810cb3bbcf5e648d385198ff349718b314ae88f20e577bfcb6f385da3c0cf07d",
                "git_blob": "3e55bc099ac800808c0fb438fa81212f2127fdba"},
}
STRONG_CHANGED_CONTROLS = {
    "compilation_progress.py", "compiler_policy_transition.py",
    "final_full_gate.py", "cache_metadata_preflight.py", "test_current_full.py",
}
STRONG_REPORT_PATHS = {
    "source-before.json": "source-before.json",
    "runtime-preparation.json": "runtime/runtime-preparation.json",
    "final-verification.json": "final-verification.json",
    "canonical-verification.json": "canonical-verification.json",
    "cache-save-guard.json": "cache-save-guard.json",
    "cache-save-phase.json": "cache-save-phase.json",
    "cache-source-check.json": "cache-source-check.json",
    "job-outcomes.json": "job-outcomes.json",
}
STRONG_AUXILIARY_PATHS = {
    "member-inventory.json", "original-run.json", "original-job.json",
    "original-artifact.json", "final-binding.json",
}

STRONG_ARTIFACT = {
    "id": 18285218319, "name": "final-integrated-migration-52808440909-1",
    "archive": {"bytes": 1735491,
                "sha256": "698070bb1b8af5cc0a7e0d07745775e94c70a5771097701452befa72d4eb4da0"},
}

def strong_donor_contract(config):
    """Validate only explicit current DATA; the historical j1 donor cannot match."""
    import re
    from compiler_policy_transition import valid_pin, CONTROL_NAMES, POLICY_ID
    keys = {
        "schema", "status", "run_id", "attempt", "job_id", "controller_commit",
        "ref", "candidate", "cache_key", "binding", "cache_availability",
        "completed_build_count", "marker", "runtime_key", "source_counts",
        "original_DATA", "files", "original_member_count", "control_transition",
        "inherited_replay_acceptance", "native_acceptance",
    }
    require(type(config) is dict and set(config) == keys
            and config["schema"] == "p196.same-strong-policy-full-progress.donor.v1"
            and config["status"] == "COMPLETE_DONOR_DATA_BOUND_NO_NATIVE_CREDIT",
            "Current strong-policy donor DATA remains unbound")
    require(all(config[name] == value for name, value in STRONG_TARGET.items())
            and type(config["attempt"]) is int
            and type(config["job_id"]) is str
            and re.fullmatch(r"[1-9][0-9]{0,19}", config["job_id"])
            and type(config["controller_commit"]) is str
            and re.fullmatch(r"[0-9a-f]{40}", config["controller_commit"]),
            "Only the exact current strong-policy timeout donor is admitted")
    require(config["cache_availability"] is None
            and config["completed_build_count"] is None
            and config["inherited_replay_acceptance"] is False
            and config["native_acceptance"] is False
            and type(config["original_member_count"]) is int
            and config["original_member_count"] == 53,
            "Donor DATA cannot assert cache availability, build or replay acceptance")
    valid_pin(config["original_DATA"])
    marker = config["marker"]
    require(type(marker) is dict and set(marker) == {"bytes", "sha256"}
            and type(marker["bytes"]) is int and 0 < marker["bytes"] <= MAX_BINDING
            and type(marker["sha256"]) is str
            and re.fullmatch(r"[0-9a-f]{64}", marker["sha256"]),
            "Complete original marker identity remains unbound")
    files = config["files"]
    require(type(files) is dict and set(files) ==
            set(STRONG_REPORT_PATHS) | STRONG_AUXILIARY_PATHS,
            "Every exact donor report and immutable provider record is required")
    for name, item in files.items():
        require(type(item) is dict and set(item) == {"identity", "original_member"}
                and item["original_member"] == STRONG_REPORT_PATHS.get(name),
                "Donor record provenance differs: " + name)
        valid_pin(item["identity"])
    require(files["final-binding.json"]["identity"] == STRONG_TARGET["binding"],
            "The complete original codec wire differs")
    counts, runtime = config["source_counts"], config["runtime_key"]
    require(type(counts) is dict and counts.get("active_modules") == 7492
            and counts.get("native_inputs") == 8185
            and type(runtime) is dict and set(runtime) == {
                "toolchain", "lean_commit", "checker_commit", "lean_version",
                "lean_native", "checker_native", "lean_shared_library",
                "historical_shared_library_equality", "compiler_policy"}
            and runtime["toolchain"] == TOOLCHAIN
            and runtime["lean_commit"] == LEAN_COMMIT
            and runtime["checker_commit"] == CHECKER_COMMIT
            and runtime["historical_shared_library_equality"] is None,
            "Complete current official donor runtime/source remains unbound")
    policy = runtime["compiler_policy"]
    require(type(policy) is dict and policy.get("policy_id") == POLICY_ID
            and policy.get("compiler_argv_prefix") ==
                ["-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true"]
            and policy.get("checker_argv_prefix") == []
            and policy.get("competing_thread_options") == "rejected-before-native",
            "A weaker or different compiler policy cannot donate progress")
    for name in ("lean_native", "checker_native", "lean_shared_library"):
        item = runtime[name]
        require(type(item) is dict and set(item) == {"bytes", "sha256"}
                and type(item["bytes"]) is int and item["bytes"] > 0
                and type(item["sha256"]) is str
                and re.fullmatch(r"[0-9a-f]{64}", item["sha256"]),
                "Original official runtime binary identity remains unbound")
    transition = config["control_transition"]
    require(type(transition) is dict and set(transition) == STRONG_CHANGED_CONTROLS
            and STRONG_CHANGED_CONTROLS < CONTROL_NAMES,
            "Exact finite strong-continuation control transition differs")
    for name, pair in transition.items():
        require(type(pair) is dict and set(pair) == {"before", "after"},
                "Whole control pair is required: " + name)
        for item in pair.values():
            require(type(item) is dict and set(item) == {"bytes", "sha256"}
                    and type(item["bytes"]) is int and 0 < item["bytes"] <= 2 * 1024 * 1024
                    and type(item["sha256"]) is str
                    and re.fullmatch(r"[0-9a-f]{64}", item["sha256"]),
                    "Complete control pair identity differs: " + name)
    return config


def strong_execution_contract(source, config):
    config = strong_donor_contract(config)
    require(source["counts"] == config["source_counts"],
            "Strong continuation must retain the complete donor source population")
    return {
        "schema": "p196.compiler-policy.same-strong-policy-full-continuation.v1",
        "mode": STRONG_MODE, "source_state_sha256": fingerprint(source),
        "donor": config, "cache_restore_allowed": True,
        "cache_fallback_allowed": False, "compilation_progress_only": True,
        "inherited_replay_acceptance": False,
        "fresh_official_replays_required": source["counts"]["active_modules"],
        "accepted_unchanged_count_required": 0,
        "prior_probe_success_required": False, "native_acceptance": False,
    }


def selected_donor(binding):
    execution = binding.get("compiler_policy_execution", {})
    if execution.get("mode") == STRONG_MODE:
        return strong_donor_contract(execution.get("donor"))
    # Retained historical owned tests only. The policy loader still refuses MODE.
    return DONOR


def require_strong_donor_relation(binding, original):
    from compiler_policy_transition import CONTROL_NAMES, MODE as FRESH, execution_contract
    config = selected_donor(binding)
    require(binding.get("compiler_policy_execution") ==
            strong_execution_contract(binding["source"], config),
            "The current continuation contract is not exact")
    old_source = source_contract(original)
    require({"commit": binding["candidate_commit"], "tree": binding["candidate_tree"]} ==
            config["candidate"] ==
            {"commit": original["candidate_commit"], "tree": original["candidate_tree"]}
            and binding["source"] == old_source
            and old_source["counts"] == config["source_counts"],
            "The whole current source/candidate must equal the actual strong donor")
    require(binding["runtime_contract"] == original["runtime_contract"]
            and binding["runtime_contract"]["compiler_policy"] ==
                config["runtime_key"]["compiler_policy"]
            and binding["native_command"] == original["native_command"]
            and binding["cache_epoch"] == original["cache_epoch"],
            "Strong compiler/runtime/native command or epoch differs")
    require(original.get("compiler_policy_execution") ==
            execution_contract(old_source, FRESH),
            "Only the complete originally fresh strong-policy donor is admitted")
    old_controls, current = original["control_files"], binding["control_files"]
    require(set(old_controls) == set(current) == CONTROL_NAMES and len(current) == 15,
            "All fifteen complete native controls are required")
    for name in CONTROL_NAMES:
        if name in STRONG_CHANGED_CONTROLS:
            pair = config["control_transition"][name]
            require(old_controls[name] == pair["before"] and current[name] == pair["after"],
                    "A selected strong control pair differs: " + name)
        else:
            require(current[name] == old_controls[name],
                    "An unchanged native/runtime/replay/audit control differs: " + name)


def require_strong_authorized(binding, auth):
    config = selected_donor(binding)
    require(auth.get("schema") == STRONG_AUTHORIZATION_SCHEMA
            and auth.get("status") == STRONG_AUTHORIZATION_STATUS
            and auth.get("progress_donor") == config
            and auth.get("donor_DATA") == config["original_DATA"]
            and auth.get("compilation_progress_only") is True
            and auth.get("fresh_official_replays_required") == 7492
            and auth.get("accepted_unchanged_count_required") == 0
            and auth.get("inherited_replay_acceptance") is False
            and auth.get("branch") == config["ref"]
            and os.environ.get("GITHUB_RUN_ID") != config["run_id"]
            and os.environ.get("GITHUB_SHA") != config["controller_commit"],
            "A distinct exact current strong-progress Root authority is required")
    load_strong_donor(binding)

def load_strong_donor(binding):
    """Read only complete immutable donor DATA; no artifact or LOG endpoint."""
    from binding_codec import decode
    from compiler_policy_transition import valid_pin
    import re
    config = selected_donor(binding)
    base = PACKAGE / "inputs/strong-compilation-progress"
    data_pin, data_raw = read_file(base / "Root-DATA.json", MAX_BINDING, True)
    require(data_pin == config["original_DATA"], "Genuine strong-donor Root DATA differs")
    data = parse(data_raw)
    require(data.get("schema") == "p196.Root-strong-full-progress-DATA.v1"
            and data.get("status") == "ACCEPTED_COMPLETE_STRONG_POLICY_TIMEOUT_DONOR_DATA"
            and data.get("donor") == {k: v for k, v in config.items() if k != "original_DATA"}
            and data.get("complete_original_archive_and_members") is True
            and data.get("native_acceptance") is False,
            "Root DATA must select every exact original donor record without native credit")
    values, pins = {}, {}
    for name, item in config["files"].items():
        observed, raw = read_file(base / name, MAX_BINDING, True)
        require(observed == item["identity"], "Complete current donor record differs: " + name)
        values[name] = decode(raw) if name == "final-binding.json" else parse(raw)
        pins[name] = observed
    require_strong_donor_relation(binding, values["final-binding.json"])
    inventory = values["member-inventory.json"]
    require(inventory.get("schema") == "p196-original-full-complete-member-inventory-v1"
            and inventory.get("file_count") == config["original_member_count"] == 53
            and type(inventory.get("members")) is list
            and 53 <= len(inventory["members"]) <= 1024
            and inventory.get("all_members_crc_checked") is True
            and inventory.get("members_executed") is False
            and inventory.get("cache_restored") is False
            and inventory.get("native_acceptance") is False,
            "Complete current original member inventory differs")
    archive = inventory.get("archive")
    valid_pin(archive)
    require({key: archive[key] for key in ("bytes", "sha256")} == STRONG_ARTIFACT["archive"],
            "The complete original donor archive identity differs")
    require(inventory.get("target") == {
        "run_id": int(config["run_id"]), "job_id": int(config["job_id"]),
        "attempt": config["attempt"], "head": config["controller_commit"],
        "workflow_path": ".github/workflows/verify-final-integrated-migration.yml",
        "artifact_id": STRONG_ARTIFACT["id"], "artifact_name": STRONG_ARTIFACT["name"],
        "archive": STRONG_ARTIFACT["archive"], "file_count": 53,
        "expected_reports": list(STRONG_REPORT_PATHS.values())},
        "Current donor inventory belongs to another original acquisition")
    members = {}
    for item in inventory["members"]:
        require(type(item) is dict and type(item.get("path")) is str
                and item["path"] not in members and type(item.get("directory")) is bool,
                "Duplicate or untyped original donor member")
        path = PurePosixPath(item["path"])
        require(not path.is_absolute() and ".." not in path.parts and "\\" not in item["path"]
                and "\0" not in item["path"], "Unsafe original donor member path")
        if not item["directory"]:
            member_pin = item.get("identity")
            require(type(member_pin) is dict and set(member_pin) == {"bytes", "sha256", "git_blob"}
                    and type(member_pin["bytes"]) is int and 0 <= member_pin["bytes"] <= 64 * 1024 * 1024
                    and type(member_pin["sha256"]) is str
                    and re.fullmatch(r"[0-9a-f]{64}", member_pin["sha256"])
                    and type(member_pin["git_blob"]) is str
                    and re.fullmatch(r"[0-9a-f]{40}", member_pin["git_blob"]),
                    "Original member has no bounded complete byte identity")
            require(item.get("complete_CRC_checked") is True
                    and type(item.get("identity")) is dict
                    and item["identity"].get("bytes") == item.get("declared_bytes"),
                    "Original donor member lacks complete byte/CRC custody")
        members[item["path"]] = item
    require(sum(not item["directory"] for item in members.values()) == 53,
            "Exact original53-file census differs")
    for name, path in STRONG_REPORT_PATHS.items():
        item = members.get(path)
        require(item is not None and item["directory"] is False
                and item["identity"] == pins[name] and item["complete_CRC_checked"] is True,
                "Current donor report is not its whole original member: " + name)
    run, job, artifact = (values[name] for name in
                          ("original-run.json", "original-job.json", "original-artifact.json"))
    require(str(run.get("id")) == config["run_id"] and run.get("run_attempt") == 1
            and run.get("head_sha") == config["controller_commit"]
            and run.get("status") == "completed"
            and run.get("conclusion") in ("failure", "timed_out")
            and str(job.get("id")) == config["job_id"]
            and str(job.get("run_id")) == config["run_id"]
            and job.get("head_sha") == config["controller_commit"]
            and job.get("status") == "completed"
            and job.get("conclusion") in ("failure", "timed_out")
            and artifact.get("id") == STRONG_ARTIFACT["id"]
            and artifact.get("name") == STRONG_ARTIFACT["name"],
            "Original run/job/artifact provider relation differs")
    before, runtime = values["source-before.json"], values["runtime-preparation.json"]
    old = values["final-binding.json"]
    expected_source = {key: value for key, value in old["source"].items()
                       if key not in ("tracked_inventory", "native_inputs",
                                      "mathematical_inputs", "source_modules_sha256")}
    require(before.get("status") == "ready-for-full-verification"
            and before.get("source") == expected_source
            and before.get("runtime") == config["runtime_key"]
            and before.get("runtime_receipt") ==
                {key: pins["runtime-preparation.json"][key] for key in ("bytes", "sha256")},
            "Original whole current source/runtime guard differs")
    provider = before["provider_context"]
    require(provider.get("GITHUB_SHA") == config["controller_commit"]
            and provider.get("GITHUB_RUN_ID") == config["run_id"]
            and provider.get("GITHUB_RUN_ATTEMPT") == str(config["attempt"])
            and provider.get("GITHUB_REPOSITORY") == "taco-jpg/p196-algorithm"
            and provider.get("GITHUB_JOB") == "native"
            and provider.get("P196_CANDIDATE_COMMIT") == config["candidate"]["commit"]
            and provider.get("P196_CANDIDATE_TREE") == config["candidate"]["tree"],
            "Original strong-donor provider/source identity differs")
    phase, saved = values["canonical-verification.json"], values["cache-save-phase.json"]
    require(phase.get("run") == saved.get("run") == provider
            and phase.get("status") == "timed-out" and phase.get("returncode") == -9
            and phase.get("runner_exit_code") == 124 and phase.get("timeout_seconds") == 18480
            and phase.get("interruption_signal") is None
            and saved.get("status") == "passed" and saved.get("returncode") == 0
            and saved.get("runner_exit_code") == 0 and saved.get("interruption_signal") is None,
            "Original strong FULL timeout and successful cache preservation differ")
    report = values["final-verification.json"]
    require(report.get("status") == "incomplete" and report.get("mode") == "full"
            and report.get("source_commit") == config["candidate"]["commit"]
            and report.get("source_modules_sha256") == old["source"]["source_modules_sha256"]
            and report.get("phases", {}).get("rules", {}).get("status") == "passed",
            "The original timed-out FULL remains incomplete and source-exact")
    require(values["cache-save-guard.json"].get("status") == "source-bound-progress-preserved"
            and values["cache-save-guard.json"].get("marker") == config["marker"]
            and values["cache-save-guard.json"].get("native_acceptance") == "not-asserted"
            and values["job-outcomes.json"].get("steps", {}).get("cache_save", {}).get("outcome") == "success"
            and values["job-outcomes.json"].get("steps", {}).get("canonical_gate", {}).get("outcome") == "failure",
            "Exact successful donor cache-save outcome is required")
    require(runtime.get("status") == "tools-prepared"
            and runtime.get("compiler_policy") == binding["runtime_contract"]["compiler_policy"]
            and runtime.get("replay_cache", {}).get("action") == "fresh-ledger-required"
            and runtime["replay_cache"].get("previous_binding_matches") is False
            and runtime.get("compiler_policy_transition", {}).get("status") ==
                "AUTHORIZED_FRESH_COMPILER_POLICY_RUNTIME_SETUP"
            and runtime["compiler_policy_transition"].get("inherited_replay_acceptance") is False,
            "The donor must be the exact originally fresh strong-policy runtime")
    cache = values["cache-source-check.json"]
    require(cache.get("action") == "fresh-empty-project-cache" and cache.get("previous_marker") is None
            and cache.get("policy_binding") == config["binding"]
            and cache.get("compiler_policy") == runtime["compiler_policy"]
            and cache.get("native_verification") == "not-run",
            "Original donor cache preflight differs from fresh strong execution")
    return values, pins


def derive_strong_binding(original_raw, current_controls, config):
    """Pure bounded constructor; Root DATA/authority and actual source checks stay separate."""
    import copy
    from binding_codec import decode, encode, identity
    config = strong_donor_contract(config)
    require(identity(original_raw) == config["binding"],
            "Only the exact complete original strong-donor wire may be rebound")
    original = decode(original_raw)
    current = copy.deepcopy(original)
    current["control_files"] = copy.deepcopy(current_controls)
    current["compiler_policy_execution"] = strong_execution_contract(current["source"], config)
    require_strong_donor_relation(current, original)
    raw = encode(current)
    require(decode(raw) == current, "Strong continuation whole codec inverse differs")
    return raw


STRONG_RESTORE_STEPS = "      - name: Inspect the exact strong-donor cache key and ref\n        id: cache_metadata\n        timeout-minutes: 1\n        env:\n          P196_CACHE_READ_TOKEN: ${{ github.token }}\n        run: |\n          \"$P196_PYTHON\" -B \"$P196_CONTROL/run_phase.py\" --evidence-dir \"$P196_EVIDENCE\" --timeout 45 cache-metadata-phase -- \\\n            \"$P196_PYTHON\" -I -B \"$P196_CONTROL/cache_metadata_preflight.py\"\n      - name: Restore only the exact source-bound strong compilation progress\n        id: cache_restore\n        uses: actions/cache/restore@v4\n        timeout-minutes: 2\n        with:\n          path: |\n            repository/lean/.lake/build\n            repository/lean/.lake/kernel-replay-ok.json\n            repository/lean/.lake/p196-runtime-binding.json\n            repository/lean/.lake/p196-final-source-cache.json\n          key: p196-final-strong-fresh-810cb3bbcf5e648d385198ff349718b314ae88f20e577bfcb6f385da3c0cf07d-52808440909-1\n          fail-on-cache-miss: true\n"
STRONG_RESTORE_GUARD_ENV = "        timeout-minutes: 4\n        env:\n          P196_RESTORED_CACHE_HIT: ${{ steps.cache_restore.outputs.cache-hit }}\n          P196_RESTORED_CACHE_KEY: ${{ steps.cache_restore.outputs.cache-primary-key }}\n        run: |"

def render_strong_workflow(template, binding, auth):
    config = selected_donor(binding)
    require(binding["compiler_policy_execution"]["mode"] == STRONG_MODE
            and auth.get("schema") == STRONG_AUTHORIZATION_SCHEMA
            and auth.get("status") == STRONG_AUTHORIZATION_STATUS
            and auth.get("mode") == STRONG_MODE
            and auth.get("progress_donor") == config
            and auth.get("donor_DATA") == config["original_DATA"]
            and auth.get("compilation_progress_only") is True
            and auth.get("fresh_official_replays_required") == 7492
            and auth.get("accepted_unchanged_count_required") == 0
            and auth.get("inherited_replay_acceptance") is False,
            "Rendered strong continuation needs its distinct exact Root admission")
    anchor = "      - name: Authenticate complete source and an empty fresh project cache\n"
    require(template.count(anchor) == 1
            and template.count("P196_COMPILER_EXECUTION_MODE: fresh-project-cache") == 1
            and "actions/cache/restore" not in template
            and "restore-keys:" not in template,
            "Only the exact inherited fresh workflow shape can be derived")
    result = template.replace("P196_COMPILER_EXECUTION_MODE: fresh-project-cache",
                              "P196_COMPILER_EXECUTION_MODE: " + STRONG_MODE)
    result = result.replace(anchor, STRONG_RESTORE_STEPS +
                            "      - name: Authenticate exact source and retire all inherited replay metadata\n")
    before = ("        id: cache_guard\n        working-directory: repository\n"
              "        timeout-minutes: 4\n        run: |")
    after = ("        id: cache_guard\n        working-directory: repository\n" +
             STRONG_RESTORE_GUARD_ENV)
    require(result.count(before) == 1, "Exact cache guard workflow insertion is required")
    result = result.replace(before, after)
    old_key = "          key: p196-final-strong-fresh-$"
    require(result.count(old_key) == 1, "The single current progress-save key differs")
    result = result.replace(old_key, "          key: p196-final-strong-progress-$")
    require(result.count("actions/cache/restore@v4") == 1
            and result.count("fail-on-cache-miss: true") == 1
            and "restore-keys:" not in result
            and "    timeout-minutes: 360\n" in result
            and "--timeout 18480 canonical-verification --" in result,
            "Strong continuation changes no native phase or total job cap")
    return result


def require_strong_job_budget(evidence):
    """Stop before native work if preparation has consumed the reserved tail budget."""
    info, raw = read_file(Path(evidence) / "job-started.json", 1024 * 1024, True)
    value = parse(raw)
    require(value.get("schema_version") == 1
            and value.get("status") == "initialized-before-checkout"
            and value.get("native_verification") == "not-run"
            and value.get("main_updated") is False,
            "The original current-job initialization receipt is required")
    for name in ("GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT",
                 "GITHUB_JOB", "P196_CANDIDATE_COMMIT", "P196_CANDIDATE_TREE",
                 "P196_FINAL_BINDING_SHA256"):
        expected = os.environ.get(name)
        require(type(expected) is str and expected and value.get(name) == expected,
                "Strong progress timing receipt has a different provider: " + name)
    started = datetime.datetime.fromisoformat(value["recorded_at"])
    now = datetime.datetime.now(datetime.timezone.utc)
    require(started.tzinfo is not None and 0 <= (now - started).total_seconds() <= 25 * 60,
            "Strong continuation cannot start native work after its bounded preparation window")
    return info
