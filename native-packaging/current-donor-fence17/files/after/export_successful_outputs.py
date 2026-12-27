#!/usr/bin/env python3
"""Export the exact admitted full-current evidence outputs as reusable Git blobs.

The complete original capsule is uploaded and read back before this optional
helper is called. Only a complete required-output export can expose candidate-output leaves.
This helper reads captured evidence and payloads, never a candidate checkout.
It creates no reference, reruns no native work, and grants no proof acceptance.
"""
from pathlib import Path
import base64
import hashlib
import json
import os
import resource
import re
import stat
import time
import urllib.error
import urllib.request

MAX_BODY = 96_000_000
MAX_RESPONSE = 144 * 1024 ** 2
MAX_TOTAL_OUTPUTS = 384 * 1024 ** 2
ADDRESS_SPACE_LIMIT = 1536 * 1024 ** 2
MAX_SECONDS = 600
HTTP_SECONDS = 60
MAX_METADATA = 32 * 1024 ** 2
SCHEMA = "p196.native-evidence-hosted.successful-output-export.v1"
OUTPUTS = ["docs/audit/history/current_evidence_before_full_base_0103_delta_100896/lean_ci_verification.json", "docs/audit/history/current_evidence_before_full_base_0103_delta_100896/lean_input_manifest.json", "docs/audit/history/current_evidence_before_full_base_0103_delta_100896/current_composition_validation.json", "docs/audit/history/full_current_b1e3256.tar", "docs/audit/history/native_delta_one_low_three.json", "docs/audit/current_composition_validation.json", "docs/audit/lean_input_manifest.json", "docs/audit/lean_ci_verification.json"]
CURRENT = {
    "docs/audit/lean_ci_verification.json": {
        "bytes": 294365,
        "sha256": "bc198b907f806f91b075a136b82bfb8dc534163d9e5548fb5eb87b5e1602ffd3",
        "git_blob": "f2fc19a818fd43b34e3aa65e7eadb4c50e9d0e21"
    },
    "docs/audit/lean_input_manifest.json": {
        "bytes": 732031,
        "sha256": "b358a824fd224e271a1ecaf987bdb3384bb93a8857b83eabd3526b025fb5b762",
        "git_blob": "60ae30647c8a060a6199e87a160c237b735ee0a2"
    },
    "docs/audit/current_composition_validation.json": {
        "bytes": 855229,
        "sha256": "1c40fa3cd269edbddaa3bd61181e690ed9f9215263af38ab2b931bab985503ca",
        "git_blob": "2094bf457b0d60e13f61c3cd061981c5ee762fcb"
    }
}
HISTORY = "docs/audit/history/current_evidence_before_full_base_0103_delta_100896/"
BASELINE_TAR = "docs/audit/history/full_current_b1e3256.tar"
EXTENSION_PATH = "docs/audit/history/native_delta_one_low_three.json"
BASE_OUTPUTS = [path for path in OUTPUTS if path != EXTENSION_PATH]
BASE_COMMIT = "b1e3256cd05f573762fefa5334cecea0c20a0251"
BASE_TREE = "b1699d43d2900b2fa13f8a2cc5aea71da4fae7a6"
FULL_INPUTS = 7907
FULL_MODULES = 7250
FULL_PROJECTS = 653
FULL_ENDPOINTS = 13258
MAX_ORIGINAL_INPUT = 256 * 1024 ** 2
COMPILER_POLICY = {
    "schema_version": 1,
    "policy_id": "lean419-compiler-explicit-j1-v1",
    "compiler_argv_prefix": ["-j1"],
    "checker_argv_prefix": [],
    "competing_thread_options": "rejected-before-native",
    "runtime_preparer_sha256": "9f222bf375eba60a203dafec1dcf8ae27b117c89d60783e952eaa5303b9c2087",
    "wrapper_template_sha256": "318e6a103bbbd71907e7fd4078fc8c719248b119312f6a020b82d7e4570a4554"
}
FULL_ORIGINAL_ROLES = set(["job-started.json","compiler-policy-tests-phase.json","compiler-policy-tests-phase.log","compiler-policy-tests.json","cache-preflight.json","cache-preflight.log","cache-source-check.json","literal-audits-before.json","runtime-setup.json","runtime-setup.log","runtime/runtime-preparation.json","source-before-phase.json","source-before-phase.log","source-before.json","canonical-verification.json","canonical-verification.log","one-low-full-type-audit.json","one-low-full-type-audit.log","final-report-binding.json","final-report-binding.log","final-full-gate.json","cache-save-phase.json","cache-save-phase.log","cache-save-guard.json","job-outcomes.json","literal-audit-originals/prior-source-after.json","literal-audit-originals/one-low-contract.json","literal-audit-originals/incoming-phase.json","literal-audit-originals/incoming.log","literal-audit-originals/twelve-phase.json","literal-audit-originals/twelve.log","literal-audit-originals/fourteen-phase.json","literal-audit-originals/fourteen.log","literal-audit-originals/independent-acceptance.json","literal-audit-originals/root-acceptance.json","provider-run","provider-job","original-zip","member-manifest","cache-metadata-request.json","cache-metadata-response.body","cache-metadata-preflight.json","cache-metadata-phase.json","cache-metadata-phase.log","progress-restored-cache-marker.json","progress-restored-census.json","progress-restored-p196-runtime-binding.json","donor/member-inventory.json","donor/cache-save-guard.json","donor/cache-source-check.json","donor/source-before.json","donor/runtime-preparation.json","donor/final-verification.json","donor/canonical-verification.json","donor/cache-save-phase.json","donor/job-outcomes.json","donor/final-binding.json"])
FULL_OPTIONAL_ORIGINAL_ROLE = "progress-restored-kernel-replay-ok.json"
HELPER = {
    "bytes": 172480,
    "sha256": "6b22d520f80179884098e0fda46c0bf662391b2e11f74069bb0f5d91a4746d8a",
    "git_blob": "317707ddbf4dee3dc262784d8b399ae26d4bf331"
}

THREE_PRODUCER_MANIFEST = json.loads(r'''{"bytes":9495,"sha256":"ab5386ae93862f06123cf58640915eb58e5b7b8e0d391d4afcb4687f95e4bcf8","git_blob":"daa74adbbdef01d0cb09a3095acbde9a2dc0c658"}''')
THREE_OUTPUT_CONTRACT = json.loads(r'''{"bytes":13975,"sha256":"a943c949666a7ebf7fdd383315b771dc8c9b0be6c285dbd7cbd96a74a104dc9d","git_blob":"f7a4f39e58fdb29320f339a5a101d43db456ebda"}''')
THREE_TARGET_MANIFEST = json.loads(r'''{"bytes":9495,"sha256":"ab5386ae93862f06123cf58640915eb58e5b7b8e0d391d4afcb4687f95e4bcf8","git_blob":"daa74adbbdef01d0cb09a3095acbde9a2dc0c658"}''')
THREE_SELECTION = json.loads(r'''{"bytes":18463,"sha256":"fc2c5c2309a184dd0106600b2f00ff7bc03c0a16256ddf60173b579f97039015","git_blob":"95886b448170aa7f33695249331b4f181bdaff05"}''')
THREE_CANDIDATE = json.loads(r'''{"commit":"8df2161cb63749e8891d6b88507b427410fda83d","tree":"e36401a77da24d1c9c29af4f13d60964a42970d7"}''')
THREE_SOURCE_COUNTS = json.loads(r'''{"modules":7253,"mathematical_inputs":7913,"projects":656,"endpoints":13267}''')
THREE_MODULES = json.loads(r'''["P196.DigitCarry.CarryProfiles.OneLowTwoBackEightDeparture","P196.DigitCarry.CarryProfiles.OneLowTwoBackNineCorridor","P196.DigitCarry.CarryProfiles.OneLowTwoBackOddDeparture"]''')
THREE_PROJECTS = json.loads(r'''["OneLowTwoBackEightDeparture","OneLowTwoBackNineCorridor","OneLowTwoBackOddDeparture"]''')
THREE_CHANGES = json.loads(r'''[{"path":"lean/P196/DigitCarry/CarryProfiles/OneLowTwoBackEightDeparture.lean","mode":"100644","bytes":25079,"sha256":"3913ae3f49ad2d5d31e038fd174a795fe5526dcec30f0d50434cc1bdbadd33ae","git_blob":"f30d036cd3659f69c5639fa7e060b22f9cf5d6cb"},{"path":"lean/P196/DigitCarry/CarryProfiles/OneLowTwoBackNineCorridor.lean","mode":"100644","bytes":13658,"sha256":"8daf1cdbbec2bc20a2b6c698a4a7f939d6bf2f5420ffdf7308850575a7f2f897","git_blob":"6ccf2f10ae4d9366cb8b452e9933fe0be50da13c"},{"path":"lean/P196/DigitCarry/CarryProfiles/OneLowTwoBackOddDeparture.lean","mode":"100644","bytes":25198,"sha256":"f519063905678992870dcd52be6f3f8e9856de48bc8baa44eeda4512d53734b3","git_blob":"53ce6e9cca657c9c763eee2c1bb001c957bcbbc7"},{"path":"lean/registry.d/digit-carry/carry-profiles/OneLowTwoBackEightDeparture.json","mode":"100644","bytes":2108,"sha256":"475a0ea6ffe671b735c6df3d4cc461cfda6b06b0b1ef85aa60075ef1be5a1ff9","git_blob":"f5e4583ae438aa12ccece4104287bcd7f8db6b7c"},{"path":"lean/registry.d/digit-carry/carry-profiles/OneLowTwoBackNineCorridor.json","mode":"100644","bytes":1945,"sha256":"83a43a62cb1b9a5bf489a1d7de8c7ca59252eea79bba43d0aa39d90b5149ef91","git_blob":"ecf4052ae247e6796577c2307f5ea358897cc189"},{"path":"lean/registry.d/digit-carry/carry-profiles/OneLowTwoBackOddDeparture.json","mode":"100644","bytes":2071,"sha256":"abad1313680fe6fdaa00d202d38b5c58fd0fe5aed83d2af0dd86b32e76eb1497","git_blob":"54fb0c3ba34972c04837d90312e28a7b7fce7682"}]''')
THREE_ARTIFACT_ROLES = json.loads(r'''["job-started.json","delta-admission.json","cache-source-check.json","delta-source-before.json","delta-source-after.json","delta-verification.json","runtime/runtime-preparation.json","step-outcomes.json","control-admission.json","control-admission.log","synthetic-delta-policy-tests.json","synthetic-delta-policy-tests.log","source-cache-preflight.json","source-cache-preflight.log","elan-install.json","elan-install.log","runtime-setup.json","runtime-setup.log","source-before.json","source-before.log","canonical-verification.json","canonical-verification.log","nine-corridor-full-type-audit.json","nine-corridor-full-type-audit.log","eight-departure-full-type-audit.json","eight-departure-full-type-audit.log","odd-departure-full-type-audit.json","odd-departure-full-type-audit.log","source-after.json","source-after.log"]''')
THREE_CONTROLLER_ROLES = json.loads(r'''["binding.json","plan.json","selection.json","source-correspondence.json","source-review.json","input-review.json","authority.json","lease-proof.json","component-review-00.json","candidate-review.json","candidate-adoption.json"]''')

def eligible(T, binding, outcome, terminal):
    return (
        outcome.get("schema") == "p196.native-evidence-hosted.actual-outer-outcome.v1"
        and outcome.get("status") == "ACTUAL_CHILD_EXIT_OBSERVED_NOT_ACCEPTANCE"
        and type(outcome.get("returncode")) is int and outcome["returncode"] == 0
        and type(outcome.get("actual_child_returncode")) is int
        and outcome["actual_child_returncode"] == 0
        and outcome.get("child_creation_attempted") is True
        and outcome.get("process_handle_created") is True
        and outcome.get("process_started") is True
        and outcome.get("direct_child_reaped") is True
        and outcome.get("owned_descendant_cleanup_complete") is True
        and outcome.get("interruption") is None and outcome.get("signal") is None
        and outcome.get("error") is None and outcome.get("native_runs") == 0
        and outcome.get("old_runtime_acceptance_recreated") is False
        and terminal.get("schema") == "p196.native-evidence-packaging.execution-receipt.v1"
        and terminal.get("status") == "PACKAGED_AND_CANONICALLY_VALIDATED"
        and terminal.get("source") == {"commit": binding["candidate"]["commit"],
                                       "tree": binding["candidate"]["tree"]}
        and terminal.get("source_and_git_guards_passed") is True
        and terminal.get("candidate_commit_created") is False
        and terminal.get("refs_updated") is False
        and terminal.get("native_invocations") == 0
        and terminal.get("original_endpoint_calls") == 0
        and terminal.get("index_writes") == 0 and terminal.get("ref_writes") == 0
        and type(terminal.get("single_full_current_run_claimed")) is bool
        and terminal.get("outer_returncode") is None
        and terminal.get("acceptance_requires_actual_outer_exit_zero") is True
        and terminal.get("process_exit_code_intended") == 0
        and terminal.get("actual_outer_exit_record_required") is True
        and terminal.get("stop_signal") is None
        and terminal.get("map_accounting_and_final_publication") is None
    )

def source_identity(T, path, maximum):
    path = T.real(path)
    before = path.lstat()
    T.need(stat.S_ISREG(before.st_mode) and before.st_uid == os.getuid()
           and before.st_nlink == 1 and before.st_size <= maximum,
           "Successful output is not a bounded owned independent regular file")
    raw = T.read(path, maximum)
    T.need(T.stamp(path.lstat()) == T.stamp(before), "Successful output changed")
    mode = "100755" if before.st_mode & 0o111 else "100644"
    return raw, {**T.pin(raw), "mode": mode}, T.stamp(before)


def api(T, method, suffix, token, payload, deadline):
    T.deadline()
    remaining = deadline - time.monotonic()
    T.need(remaining > 0, "Finite complete-output export deadline reached")
    T.need((method == "POST" and suffix == "/git/blobs")
           or (method == "GET" and re.fullmatch(r"/git/blobs/[0-9a-f]{40}", suffix)),
           "Large response route is restricted to immutable Git blobs")
    body = None if payload is None else T.encoded(payload)
    T.need(body is None or len(body) <= 4 * ((MAX_BODY + 2) // 3) + 4096,
           "Complete-output request-body bound exceeded")
    request = urllib.request.Request("https://api.github.com/repos/" + T.REPOSITORY + suffix,
        data=body, method=method,
        headers={"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
                 "Content-Type": "application/json", "X-GitHub-Api-Version": "2022-11-28"})
    pieces, length = [], 0
    try:
        with urllib.request.build_opener(T.NoRedirect()).open(
                request, timeout=min(HTTP_SECONDS, remaining)) as response:
            while True:
                T.deadline()
                T.need(time.monotonic() < deadline, "Complete-output response deadline")
                block = response.read(1024 * 1024)
                if not block:
                    break
                length += len(block)
                T.need(length <= MAX_RESPONSE, "Complete-output response bound exceeded")
                pieces.append(block)
    except urllib.error.HTTPError as error:
        raise RuntimeError("Successful-output Git blob HTTP status " + str(error.code)) from None
    result = T.parse(b"".join(pieces))
    T.need(time.monotonic() < deadline, "Complete-output API deadline")
    return result


def upload(T, raw, token, expected, deadline, attempts):
    T.need(0 < len(raw) <= MAX_BODY and T.pin(raw) == T.triple(expected),
           "Complete-output upload identity or body bound differs")
    attempt = {"path": expected["path"], "identity": T.triple(expected),
               "created": False, "full_remote_readback": False}
    attempts.append(attempt)
    created = api(T, "POST", "/git/blobs", token,
                  {"encoding": "base64", "content": base64.b64encode(raw).decode("ascii")}, deadline)
    T.need(created.get("sha") == expected["git_blob"], "Complete server Git blob differs")
    attempt["created"] = True
    observed = api(T, "GET", "/git/blobs/" + expected["git_blob"], token, None, deadline)
    T.need(observed.get("sha") == expected["git_blob"]
           and observed.get("encoding") == "base64", "Complete server blob response differs")
    value = observed.get("content")
    T.need(isinstance(value, str) and len(value) <= MAX_RESPONSE,
           "Bounded complete base64 blob content required")
    decoded = base64.b64decode(value.replace("\n", ""), validate=True)
    T.need(decoded == raw and T.pin(decoded) == T.triple(expected),
           "Full server byte readback differs from the actual output")
    attempt["full_remote_readback"] = True
    return {"path": expected["path"], "mode": expected["mode"], "type": "blob",
            "sha": expected["git_blob"], "identity": T.triple(expected),
            "complete_runner_byte_readback": True}



class Captured:
    """Read only exact regular-file entries already present in the sealed capsule."""

    def __init__(self, T, entries, deadline):
        T.need(isinstance(entries, list) and len(entries) <= T.MAX_FILES,
               "Bounded captured-original inventory required")
        self.T, self.deadline, self.entries, self.used = T, deadline, {}, {}
        for entry in entries:
            name = entry["source_path"]
            T.need(isinstance(name, str) and name not in self.entries,
                   "Duplicate captured original path")
            self.entries[name] = entry

    def clock(self):
        self.T.deadline()
        self.T.need(time.monotonic() < self.deadline,
                    "Finite captured-output export deadline reached")

    def read(self, path, maximum=MAX_METADATA):
        self.clock()
        path = self.T.real(path)
        name = str(path)
        entry = self.entries.get(name)
        self.T.need(isinstance(entry, dict) and type(entry["bytes"]) is int
                    and 0 <= entry["bytes"] <= maximum,
                    "Required original was not captured within the finite read bound")
        raw, actual, observed = source_identity(self.T, path, maximum)
        self.T.need(self.T.triple(actual) == self.T.triple(entry)
                    and stat.S_IMODE(observed[2]) == entry["mode"],
                    "Current retained bytes or mode differ from the complete capsule")
        record = {"identity": self.T.pin(raw), "filesystem_mode": entry["mode"],
                  "capsule_member": entry["member"], "stamp": observed,
                  "maximum": maximum}
        if name in self.used:
            self.T.need(self.used[name] == record, "Captured original changed between reads")
        self.used[name] = record
        return raw

    def json(self, path, maximum=MAX_METADATA):
        return self.T.parse(self.read(path, maximum))

    def recheck(self):
        for name in list(self.used):
            self.read(name, self.used[name]["maximum"])

    def pins(self):
        return {name: {k: v for k, v in item.items() if k not in ("stamp", "maximum")}
                for name, item in sorted(self.used.items())}


def parent_set(T, paths):
    result = set()
    for name in paths:
        current = Path(T.relative(name)).parent
        while current != Path("."):
            result.add(current.as_posix())
            current = current.parent
    return sorted(result)


def tree_identities(T, files):
    root = {}
    for name, item in files.items():
        parts = Path(T.relative(name)).parts
        node = root
        for part in parts[:-1]:
            existing = node.setdefault(part, {})
            T.need(isinstance(existing, dict), "Tree file/directory collision")
            node = existing
        T.need(parts[-1] not in node, "Duplicate tree entry")
        node[parts[-1]] = (item["mode"], item["git_blob"])
    trees = {}
    def tree(node, prefix):
        entries = []
        for name, item in node.items():
            if isinstance(item, dict):
                mode, oid = "40000", tree(item, prefix + name + "/")
                order = (name + "/").encode()
            else:
                mode, oid = item
                order = name.encode()
            entries.append((order, mode.encode() + b" " + name.encode()
                            + b"\0" + bytes.fromhex(oid)))
        raw = b"".join(body for _, body in sorted(entries))
        oid = hashlib.sha1(b"tree " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        trees[prefix.rstrip("/")] = oid
        return oid
    return tree(root, ""), trees


def validate_census(T, census):
    T.need(isinstance(census, dict) and set(census) == {"files", "directories", "bytes"}
           and isinstance(census["files"], dict) and 0 < len(census["files"]) <= 50000,
           "Complete captured source census required")
    total = 0
    for name, row in census["files"].items():
        T.relative(name)
        T.need(".git" not in Path(name).parts and ".lake" not in Path(name).parts
               and "__pycache__" not in Path(name).parts
               and not name.endswith((".pyc", ".pyo"))
               and isinstance(row, dict) and set(row) == {"bytes", "sha256", "git_blob", "mode"}
               and type(row["bytes"]) is int and 0 <= row["bytes"] <= 1024 ** 3
               and isinstance(row["sha256"], str)
               and re.fullmatch(r"[0-9a-f]{64}", row["sha256"])
               and isinstance(row["git_blob"], str)
               and re.fullmatch(r"[0-9a-f]{40}", row["git_blob"])
               and row["mode"] in ("100644", "100755"), "Captured source tuple differs")
        total += row["bytes"]
    T.need(type(census["bytes"]) is int and census["bytes"] == total <= 16 * 1024 ** 3
           and census["directories"] == parent_set(T, census["files"]),
           "Captured complete source byte/directory census differs")


def math_map(census):
    return {path: item["git_blob"] for path, item in sorted(census["files"].items())
            if path.startswith("lean/") and ".lake" not in Path(path).parts
            and (path.endswith((".lean", ".json", ".toml"))
                 or Path(path).name == "lean-toolchain")}


def extension_evidence(T, native, terminal, actual_input, captured, base_inputs):
    extension = native["binding"].get("extension")
    if extension is None:
        T.need(actual_input.get("admitted_extensions") == []
               and terminal.get("extension_admission") is None
               and terminal.get("ordered_original_delta_reports") == [],
               "Unexpected extension acceptance without an original extension")
        return base_inputs, BASE_OUTPUTS, None
    T.need(extension.get("producer_manifest") == THREE_PRODUCER_MANIFEST
           and T.triple(extension["producer_contract"]) == THREE_OUTPUT_CONTRACT
           and T.triple(extension["target_manifest"]) == THREE_TARGET_MANIFEST
           and T.triple(extension["selection"]) == THREE_SELECTION
           and {"commit": extension["source_commit"], "tree": extension["source_tree"]}
               == THREE_CANDIDATE,
           "Captured new-three producer and exact target contract differ")
    for field in ("selection", "source_binding", "producer_contract",
                  "target_manifest", "independent_acceptance", "report"):
        raw = captured.read(extension[field]["path"], MAX_METADATA)
        T.need(T.pin(raw) == T.triple(extension[field]),
               "Captured extension input identity differs: " + field)
    originals = extension["original_evidence"]
    required = set(THREE_ARTIFACT_ROLES) | {
        "provider-run", "provider-job", "original-zip", "member-manifest"}
    required |= {"controller/" + name for name in THREE_CONTROLLER_ROLES}
    T.need(isinstance(originals, dict) and required <= set(originals)
           and sum(T.triple(value)["bytes"] for value in originals.values()) <= MAX_ORIGINAL_INPUT,
           "Complete extension original custody roles or bounds differ")
    runtime_raw = captured.read(originals["runtime/runtime-preparation.json"]["path"], MAX_METADATA)
    T.need(T.pin(runtime_raw) == T.triple(originals["runtime/runtime-preparation.json"]),
           "Captured original extension runtime differs")
    runtime = T.parse(runtime_raw)
    commands = runtime.get("commands")
    T.need(isinstance(commands, list) and 0 < len(commands) <= 64,
           "Captured finite runtime command population differs")
    command_roles = {"runtime/runtime-command-" + format(i, "03d") + ".log"
                     for i in range(1, len(commands) + 1)}
    T.need(set(originals) == required | command_roles,
           "Captured extension roles differ from its original runtime")
    for role, descriptor in sorted(originals.items()):
        body = captured.read(descriptor["path"],
                             MAX_ORIGINAL_INPUT if role == "original-zip" else MAX_METADATA)
        T.need(T.pin(body) == T.triple(descriptor),
               "Captured original extension identity differs: " + role)
        del body
    for number, command in enumerate(commands, 1):
        role = "runtime/runtime-command-" + format(number, "03d") + ".log"
        pin = T.triple(originals[role])
        T.need(command.get("log") == Path(role).name
               and command.get("status") == "passed" and command.get("returncode") == 0
               and command.get("log_bytes") == pin["bytes"]
               and command.get("log_sha256") == pin["sha256"],
               "Captured original runtime command/log correspondence differs")
    source_binding = captured.json(extension["source_binding"]["path"])
    T.need(source_binding["candidate"] == THREE_CANDIDATE
           and source_binding["base"] == {"commit": BASE_COMMIT, "tree": BASE_TREE}
           and T.triple(originals["controller/binding.json"]) == T.triple(extension["source_binding"])
           and T.triple(originals["delta-verification.json"]) == T.triple(extension["report"]),
           "Captured controller binding or raw extension report differs")
    after = captured.json(originals["delta-source-after.json"]["path"])
    report = captured.json(extension["report"]["path"])
    current_inputs = dict(base_inputs)
    T.need(not set(current_inputs) & {row["path"] for row in THREE_CHANGES},
           "New extension paths overlap the baseline")
    current_inputs.update({row["path"]: row["git_blob"] for row in THREE_CHANGES})
    T.need(len(current_inputs) == THREE_SOURCE_COUNTS["mathematical_inputs"]
           and after.get("schema") == "p196.migrated-native-delta.check.v1"
           and after.get("status") == "changed-native-passed" and after.get("action") == "after"
           and after.get("candidate") == THREE_CANDIDATE
           and after.get("base") == source_binding["base"]
           and after.get("binding") == T.triple(extension["source_binding"])
           and after.get("report") == T.triple(extension["report"])
           and after["source"]["input_git_blob_sha1"] == current_inputs
           and after.get("full_union_acceptance") is False
           and after.get("base_modules_accepted_by_this_run") == 0
           and after.get("successful_full_base_acceptance") is None
           and after.get("composition_required") is True
           and after.get("independent_native_acceptance") is None,
           "Captured extension scope or original complete input map differs")
    replay = report["phases"]["kernel_replay"]
    T.need(report.get("schema") == 1 and report.get("status") == "passed"
           and report.get("errors") == [] and report.get("mode") == "changed"
           and report.get("base") == BASE_COMMIT
           and report.get("source_commit") == THREE_CANDIDATE["commit"]
           and report.get("requested_build_modules") == THREE_MODULES
           and report.get("requested_audit_projects") == THREE_PROJECTS
           and report.get("registered_projects") == THREE_SOURCE_COUNTS["projects"]
           and report.get("registered_endpoint_entries") == THREE_SOURCE_COUNTS["endpoints"]
           and replay.get("module_count") == replay.get("requested_replay_count") == 3
           and replay.get("accepted_unchanged_count") == replay.get("incomplete_count") == 0
           and report["phases"]["axioms"].get("endpoint_entries_checked") == 9
           and len(after["full_type_audits"]) == 3,
           "Captured exact original changed verification did not pass")
    ci = extension["ci"]
    T.need(ci["mode"] == "changed" and ci["run_id"] == extension["run_id"]
           and ci["attempt"] == extension["attempt"] == 1
           and ci["conclusion"] == ci["job_conclusion"] == "success",
           "Captured actual successful extension provider is absent")
    admitted = {
        "run_id": extension["run_id"], "source_commit": THREE_CANDIDATE["commit"],
        "source_tree": THREE_CANDIDATE["tree"], "base": BASE_COMMIT,
        "producer_manifest": THREE_PRODUCER_MANIFEST,
        "producer_contract": THREE_OUTPUT_CONTRACT, "target_manifest": THREE_TARGET_MANIFEST,
        "selection": THREE_SELECTION, "source_binding": T.triple(extension["source_binding"]),
        "report": T.triple(extension["report"]), "ci": ci,
        "original_evidence": {name: T.triple(value) for name, value in originals.items()},
        "independent_acceptance": T.triple(extension["independent_acceptance"]),
        "native_evidence_accepted": True, "fresh_official_replays": 3,
        "accepted_unchanged_replays": 0, "audited_projects": 3, "audited_endpoints": 9,
        "literal_full_type_audits": 3, "compiler_policy": COMPILER_POLICY,
        "full_baseline_acceptance_transferred": False}
    T.need(actual_input.get("admitted_extensions") == [admitted]
           and terminal.get("extension_admission") == admitted
           and terminal.get("ordered_original_delta_reports") == [T.triple(extension["report"])],
           "Distinct actual Root extension acceptance differs")
    return current_inputs, OUTPUTS, {"request": extension, "report": report, "after": after}


def validate_evidence(T, binding, request_raw, outcome, terminal, captured):
    worker = Path(binding["paths"]["output"])
    outer = Path(binding["paths"]["outer"])
    source = Path(binding["paths"]["source_root"])
    native_descriptor = binding["native_request"]
    native_path = Path(binding["paths"]["input_root"]) / "native-request.json"
    T.need(native_descriptor["path"] == str(native_path)
           and outcome["request_sha256"] == hashlib.sha256(request_raw).hexdigest()
           and outcome["native_request"] == T.triple(native_descriptor)
           and captured.json(outer / "outcome.json") == outcome,
           "Actual caller outcome does not bind the exact hosted and native requests")
    native_raw = captured.read(native_path, 1024 * 1024)
    T.need(T.pin(native_raw) == T.triple(native_descriptor), "Captured native request differs")
    native = T.parse(native_raw)
    T.need(native.get("schema") == "p196.native-evidence-packaging.request.v1",
           "Actual native request schema differs")
    b = native["binding"]
    T.need(b["helper_source"] == HELPER
           and b["action"] == "PACKAGE_ADMITTED_FRESH_B1E_FULL_AND_BOUND_ORDERED_EXTENSION"
           and b["scope"] == "FRESH_ISOLATED_CANDIDATE_ONLY"
           and b["candidate_commit"] == binding["candidate"]["commit"]
           and b["candidate_tree"] == binding["candidate"]["tree"]
           and b["repository"] == binding["paths"]["repository"]
           and b["output"] == str(worker)
           and b["private_runtime_root"] == binding["paths"]["private_runtime_root"]
           and b["current_preimages"] == CURRENT
           and b["authority"]["executor"] == binding["owner"]
           and b["authority"]["fence"] == binding["fence"]
           and b["authority"]["expires_at"] == binding["expires_at"],
           "Actual helper action, source, scope, authority or candidate differs")
    manifest_raw = captured.read(source / "source-manifest.json")
    T.need(T.pin(manifest_raw) == T.triple(binding["source_manifest"]),
           "Captured executable source manifest differs")
    manifest = T.parse(manifest_raw)
    for name, pin in manifest["files"].items():
        body = captured.read(source / T.relative(name))
        T.need(T.pin(body) == T.triple(pin)
               and captured.used[str(source / name)]["filesystem_mode"] == pin["filesystem_mode"],
               "Captured executable source bytes or mode differ")
    T.need(T.triple(manifest["files"]["package_native_evidence.py"]) == HELPER,
           "Captured packager is not the exact independently admitted helper")
    full = b["full"]
    T.need(full["source_commit"] == BASE_COMMIT and full["source_tree"] == BASE_TREE
           and full["ci"]["mode"] == "full"
           and full["ci"]["run_id"] == full["run_id"]
           and full["ci"]["conclusion"] == full["ci"]["job_conclusion"] == "success",
           "Captured genuine fresh full identity is incomplete")
    original_binding_raw = captured.read(full["source_binding"]["path"], MAX_METADATA)
    T.need(T.pin(original_binding_raw) == T.triple(full["source_binding"]),
           "Captured original full source binding differs")
    original_binding = T.parse(original_binding_raw)
    T.need(original_binding["candidate_commit"] == BASE_COMMIT
           and original_binding["candidate_tree"] == BASE_TREE,
           "Captured original full candidate differs")
    base_inputs = original_binding["source"]["mathematical_inputs"]
    T.need(isinstance(base_inputs, dict) and len(base_inputs) == FULL_INPUTS,
           "Complete original baseline input map required")
    report_raw = captured.read(full["report"]["path"], MAX_METADATA)
    T.need(T.pin(report_raw) == T.triple(full["report"]),
           "Captured original complete full report differs")
    report = T.parse(report_raw)
    T.need(report.get("status") == "passed" and report.get("mode") == "full"
           and report.get("source_commit") == BASE_COMMIT and report.get("errors") == []
           and len(report["requested_build_modules"]) == FULL_MODULES
           and report["registered_projects"] == FULL_PROJECTS
           and report["registered_endpoint_entries"] == FULL_ENDPOINTS
           and report["phases"]["kernel_replay"]["accepted_unchanged_count"] == 0
           and report["phases"]["kernel_replay"]["requested_replay_count"] == FULL_MODULES,
           "Captured original full scope is not complete fresh verification")
    del report_raw
    originals = full["original_evidence"]
    T.need(isinstance(originals, dict) and set(originals) in (
               FULL_ORIGINAL_ROLES, FULL_ORIGINAL_ROLES | {FULL_OPTIONAL_ORIGINAL_ROLE})
           and sum(T.triple(value)["bytes"] for value in originals.values()) <= MAX_ORIGINAL_INPUT,
           "Complete original FULL evidence roles/bounds differ")
    for role, descriptor in sorted(originals.items()):
        body = captured.read(descriptor["path"],
                             MAX_ORIGINAL_INPUT if role == "original-zip" else MAX_METADATA)
        T.need(T.pin(body) == T.triple(descriptor),
               "Captured original FULL evidence identity differs: " + role)
        del body
    census = T.parse(captured.read(
        originals["progress-restored-census.json"]["path"], 16 * 1024 * 1024))
    T.need(isinstance(census.get("files"), dict)
           and (FULL_OPTIONAL_ORIGINAL_ROLE in originals) ==
               ("kernel-replay-ok.json" in census["files"]),
           "Captured optional ledger role differs from the complete original census")
    actual_input_raw = captured.read(native["input_review"]["path"], MAX_METADATA)
    T.need(T.pin(actual_input_raw) == T.triple(native["input_review"]),
           "Captured genuine Root native INPUT review differs")
    actual_input = T.parse(actual_input_raw)
    T.need(actual_input.get("status") == "PASS"
           and actual_input.get("purpose") == "NATIVE_EVIDENCE_PACKAGING_INPUT"
           and actual_input.get("reviewer_task") == "/root"
           and actual_input.get("binding_sha256") == hashlib.sha256(json.dumps(
               b, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()).hexdigest()
           and actual_input.get("source_review") == T.triple(native["source_review"])
           and actual_input.get("admitted_full") == terminal["full_admission"]
           and terminal["full_admission"]["native_evidence_accepted"] is True
           and terminal["full_admission"]["report"] == T.triple(full["report"])
           and terminal["full_admission"]["source_binding"] == T.triple(full["source_binding"])
           and terminal["full_admission"]["source_commit"] == BASE_COMMIT
           and terminal["full_admission"]["source_tree"] == BASE_TREE
           and terminal["full_admission"]["compiler_policy"] == COMPILER_POLICY
           and terminal["full_admission"]["fresh_official_replays"] == FULL_MODULES
           and terminal["full_admission"]["accepted_unchanged_replays"] == 0,
           "Actual Root full original-evidence acceptance is missing or different")
    current_inputs, required_outputs, extension = extension_evidence(
        T, native, terminal, actual_input, captured, base_inputs)
    T.need(terminal.get("compiler_policy") == COMPILER_POLICY
           and terminal.get("historical_0103_or_delta_acceptance_transferred") is False
           and terminal.get("fresh_full_source") == {
               "commit": BASE_COMMIT, "tree": BASE_TREE, "run_id": full["run_id"]}
           and terminal.get("single_full_current_run_claimed") ==
               (extension is None and binding["candidate"]["commit"] == BASE_COMMIT),
           "Full-current provenance or physical-checkout qualification differs")
    cleanup_path = outer / "owned-process-custody.json"
    cleanup_raw = captured.read(cleanup_path)
    T.need(outcome["owned_process_custody"]["path"] == str(cleanup_path)
           and T.pin(cleanup_raw) == T.triple(outcome["owned_process_custody"]),
           "Actual owned-descendant custody descriptor differs")
    cleanup = T.parse(cleanup_raw)
    T.need(cleanup.get("schema") == "p196.native-evidence-hosted.owned-process-custody.v1"
           and cleanup.get("complete") is True and cleanup.get("direct_child_reaped") is True
           and cleanup.get("errors") == [] and cleanup.get("foreign_process_signals") == 0
           and cleanup.get("cleanup_deadline_reached") is False,
           "Actual caller cleanup is incomplete")
    phase = captured.json(outer / "phases/native-evidence-package.json")
    argv = outcome["argv"]
    command_record = captured.json(outer / "command.json")
    T.need(command_record.get("argv") == argv
           and command_record.get("cwd") == binding["paths"]["repository"]
           and command_record.get("request_sha256") == outcome["request_sha256"]
           and command_record.get("native_request") == T.triple(native_descriptor)
           and command_record.get("phase_seconds") == 1800
           and command_record.get("outer_timeout_seconds") == 1830
           and command_record.get("outer_kill_after_seconds") == 10
           and command_record.get("watchdog_seconds") == 1860
           and command_record.get("term_grace_seconds") == 60
           and command_record.get("kill_reap_seconds") == 10
           and command_record.get("native_execution") is False,
           "Original actual command receipt differs")
    T.need(isinstance(argv, list) and len(argv) == 22
           and isinstance(argv[0], str) and Path(argv[0]).is_absolute()
           and isinstance(argv[4], str) and Path(argv[4]).is_absolute()
           and argv[1:4] == ["--signal=TERM", "--kill-after=10s", "1830s"]
           and argv[5:14] == ["-I", "-B", str(source / "run_phase.py"),
                              "--evidence-dir", str(outer / "phases"), "--timeout",
                              "1800", "native-evidence-package", "--"]
           and argv[14:] == [argv[4], "-I", "-B", str(source / "package_native_evidence.py"),
                              "--request", str(native_path), "--request-sha256",
                              native_descriptor["sha256"]]
           and phase.get("schema_version") == 1 and phase.get("phase") == "native-evidence-package"
           and phase.get("status") == "passed"
           and type(phase.get("returncode")) is int and phase["returncode"] == 0
           and type(phase.get("runner_exit_code")) is int and phase["runner_exit_code"] == 0
           and phase.get("argv_exact") is True and phase.get("argv") == argv[14:]
           and phase.get("cwd") == outcome["cwd"] == binding["paths"]["repository"]
           and phase.get("timeout_seconds") == 1800
           and phase.get("interruption_signal") is None
           and not phase.get("terminated_remaining_descendants")
           and not phase.get("evidence_finalization_errors"),
           "Original phase, command, budget or actual exit differs")
    phase_log = captured.read(outer / "phases/native-evidence-package.log", MAX_BODY)
    log = phase["log"]
    T.need(log.get("path") == "native-evidence-package.log"
           and log.get("finalization") == "completed" and log.get("file_fsync_succeeded") is True
           and log.get("bytes") == len(phase_log)
           and log.get("sha256") == hashlib.sha256(phase_log).hexdigest()
           and log.get("stream_bytes") == len(phase_log)
           and log.get("stream_sha256") == hashlib.sha256(phase_log).hexdigest(),
           "Complete original phase log differs")
    del phase_log
    correspondence = captured.json(worker / "file-correspondence.json")
    T.need(correspondence.get("schema") == "p196.native-packaging.complete-file-correspondence.v1"
           and correspondence.get("source_commit") == binding["candidate"]["commit"]
           and correspondence.get("source_tree") == binding["candidate"]["tree"]
           and correspondence.get("isolated_result_tree") == terminal["isolated_result_tree"]
           and correspondence.get("counts") == {"replacements": 3, "additions": len(required_outputs) - 3, "removals": 0}
           and correspondence.get("all_other_source_bytes_and_modes_unchanged") is True
           and correspondence.get("git_index_refs_controls_unchanged") is True
           and correspondence.get("complete_inverse_bodies_retained") is True
           and correspondence.get("physical_map_application") is None
           and correspondence.get("current_owner_binding_required") is True
           and correspondence.get("native_execution") is False
           and correspondence.get("publication") is None, "Actual complete output correspondence differs")
    before, after = (captured.json(worker / name) for name in ("source-before.json", "source-after.json"))
    validate_census(T, before)
    validate_census(T, after)
    T.need(len(before["files"]) == binding["candidate"]["tracked_files"],
           "Captured source count differs from the exact candidate")
    before_tree, before_subtrees = tree_identities(T, before["files"])
    after_tree, after_subtrees = tree_identities(T, after["files"])
    T.need(before_tree == binding["candidate"]["tree"]
           and after_tree == terminal["isolated_result_tree"]
           and before_subtrees.get("lean") == after_subtrees.get("lean")
           and math_map(before) == math_map(after) == current_inputs
           and len(current_inputs) == (FULL_INPUTS if extension is None else
                                      THREE_SOURCE_COUNTS["mathematical_inputs"]),
           "Captured source trees or exact mathematical input invariance differ")
    full_native = original_binding["source"]["native_inputs"]
    T.need(set(full_native) == set(base_inputs) | {
               ".gitattributes", "tools/verify.py", "tools/lean_source.py",
               "tools/registry_fragments.py"}
           and all(before["files"].get(path) == {
               "mode": row["mode"], "bytes": row["bytes"],
               "sha256": row["sha256"], "git_blob": row["blob"]}
               for path, row in full_native.items()),
           "A baseline mathematical or native side-input tuple differs")
    if extension is not None:
        T.need(all(before["files"].get(path) == row
                   for path, row in extension["after"]["source"]["native_files"].items()),
               "A captured extension native input tuple differs")
    git_before, git_after = (captured.json(worker / name) for name in ("git-before.json", "git-after.json"))
    T.need(isinstance(git_before, dict) and git_before == git_after
           and all(k in git_before for k in ("HEAD", "index", "config", "packed-refs", "shallow")),
           "Captured raw Git controls changed")
    operations = correspondence["operations"]
    T.need(isinstance(operations, list) and len(operations) == len(required_outputs)
           and all(isinstance(op, dict) for op in operations)
           and {op["path"] for op in operations} == set(required_outputs),
           "Exactly the admitted output paths are required")
    expected, seen_payloads = {}, set()
    model = dict(before["files"])
    for op in operations:
        name = op["path"]
        row = after["files"][name]
        T.need(op["mode"] == row["mode"] == "100644"
               and T.triple(row) == op["after"] and 0 < row["bytes"] <= MAX_BODY
               and op["before"] == before["files"].get(name)
               and op.get("published") is True and op.get("native_execution") is False
               and op.get("map_operation") is None
               and op.get("accounting_status") == "EXACT_FILE_CORRESPONDENCE_REQUIRES_CURRENT_OWNER_BINDING",
               "Published output identity, mode or accounting boundary differs")
        descriptor = op["complete_payload"]
        payload = Path(descriptor["path"])
        T.need(payload.parent == worker / "payloads"
               and re.fullmatch(r"[0-9]{2}\.bin", payload.name)
               and str(payload) not in seen_payloads and descriptor.get("filesystem_mode") == 0o600
               and T.triple(descriptor) == op["after"],
               "Genuine distinct retained payload mapping required")
        seen_payloads.add(str(payload))
        if name in CURRENT:
            T.need(op["action"] == "replace"
                   and T.triple(op["before"]) == CURRENT[name],
                   "Current-record replacement preimage differs")
            original = op["complete_original"]
            original_path = Path(original["path"])
            T.need(original_path.parent == worker / "preimages"
                   and re.fullmatch(r"[0-9]{2}\.bin", original_path.name)
                   and original.get("filesystem_mode") == 0o600
                   and T.triple(original) == CURRENT[name],
                   "Complete current preimage descriptor differs")
        else:
            T.need(op["action"] == "add" and op["before"] is None
                   and op["complete_original"] is None and op["content_edits"] == []
                   and op.get("inverse") == {"action": "remove_only_exact_added_path",
                                             "expected": op["after"]},
                   "Historical addition or exact inverse differs")
        model[name] = row
        expected[name] = {"path": name, **row, "payload": str(payload), "operation": op}
    T.need(model == after["files"] and set(after["files"]) - set(before["files"]) == set(required_outputs) - set(CURRENT)
           and sum(item["bytes"] for item in expected.values()) <= MAX_TOTAL_OUTPUTS,
           "Only the exact three replacements and declared additions may differ")
    for name, original in CURRENT.items():
        history = HISTORY + Path(name).name
        T.need(T.triple(expected[history]) == original
               and terminal["current_records"][name] == after["files"][name],
               "Historical copy or terminal current-record tuple differs")
    T.need({item["path"] for item in terminal["preserved_current_history"]}
           == {HISTORY + Path(name).name for name in CURRENT}
           and len(terminal["preserved_current_history"]) == 3,
           "Exactly three complete former-current records must be retained")
    for item in terminal["preserved_current_history"]:
        name = item["former_current_path"]
        T.need(name in CURRENT and item["path"] == HISTORY + Path(name).name
               and item["mode"] == "100644" and T.triple(item) == CURRENT[name],
               "Original current history record differs")
    T.need(terminal["baseline_archive"]["path"] == BASELINE_TAR
           and T.triple(terminal["baseline_archive"]) == T.triple(expected[BASELINE_TAR])
           and terminal["original_full_report"] == T.triple(full["report"])
           and terminal["original_full_source_binding"] == T.triple(full["source_binding"])
           and terminal["canonical_result"] == T.triple(expected["docs/audit/current_composition_validation.json"]),
           "Original full report, binary TAR or canonical stdout correspondence differs")
    commands = terminal["commands"]
    T.need(isinstance(commands, list) and len(commands) == 7
           and [row["name"] for row in commands] ==
               ["git-head", "git-commit", "git-tree", "git-index",
                "baseline-full", "compose", "input-identity"],
           "All seven original source and read-only canonical commands are required")
    for command in commands:
        name = command["name"]
        T.need(captured.json(worker / ("commands/" + name + ".json")) == command
               and type(command["returncode"]) is int and command["returncode"] == 0
               and command.get("process_started") is True and command.get("direct_child_reaped") is True
               and command.get("owned_gate_cleanup_complete") is True
               and command.get("timed_out") is False and command.get("native_execution") is False
               and command.get("termination_reason") is None
               and command.get("stop_signal_observed") is None
               and not command.get("output_limit_exceeded") and not command.get("cleanup_error"),
               "Actual canonical command status differs")
        for stream in ("stdout", "stderr"):
            path = worker / ("commands/" + name + "." + stream)
            data = captured.read(path, MAX_METADATA)
            T.need(command[stream]["path"] == str(path)
                   and command[stream]["identity"] == T.pin(data), "Canonical original stream differs")
            del data
    projection_before = captured.json(worker / "baseline/projection-before.json")
    projection_after = captured.json(worker / "baseline/projection-after.json")
    projection = captured.json(worker / "baseline/projection-correspondence.json")
    validate_census(T, projection_before)
    validate_census(T, projection_after)
    support_paths = {"tools/verify.py", "tools/lean_source.py", "tools/registry_fragments.py"}
    wanted = set(base_inputs) | support_paths
    T.need(projection_before == projection_after
           and set(projection_before["files"]) == wanted
           and math_map(projection_before) == base_inputs
           and all(projection_before["files"][path] == before["files"][path] for path in wanted)
           and projection.get("schema") == "p196.native-packaging.exact-baseline-projection.v1"
           and projection.get("classification") == "IDENTITY_PROJECTION_NOT_NEW_NATIVE_VERIFICATION"
           and projection.get("root") ==
               str(Path(binding["paths"]["private_runtime_root"]) / "baseline-input-projection")
           and projection.get("original_source_commit") == BASE_COMMIT
           and projection.get("original_source_tree") == BASE_TREE
           and projection.get("original_source_binding") == T.triple(full["source_binding"])
           and projection.get("complete_projection_tuples") == projection_before["files"]
           and projection.get("mathematical_input_count") == FULL_INPUTS
           and projection.get("read_only_identity_support") ==
               {path: projection_before["files"][path] for path in sorted(support_paths)}
           and projection.get("omitted_original_mathematical_inputs") == []
           and projection.get("extra_current_mathematical_inputs_excluded") == [
               {"path": path, **before["files"][path]}
               for path in sorted(set(current_inputs) - set(base_inputs))]
           and projection.get("extra_input_acceptance_from_projection") is False
           and projection.get("original_checkout_reconstruction_claimed") is False
           and projection.get("projected_tools_executed") is False
           and projection.get("git_metadata_copied") is False
           and projection.get("native_execution") is False,
           "Complete exact read-only baseline projection custody differs")
    expected_coverage = {
        "active_modules": FULL_MODULES, "mathematical_inputs": FULL_INPUTS,
        "registered_projects": FULL_PROJECTS, "endpoint_entries": FULL_ENDPOINTS,
        "unchanged_baseline_modules": FULL_MODULES, "new_modules": [],
        "extension_overlap_modules": [], "changed_registry_projects": [],
        "checked_extension_modules": 0, "extension_audited_projects": 0,
        "extension_audited_endpoint_entries": 0, "baseline_only_projects": FULL_PROJECTS,
        "baseline_only_endpoint_entries": FULL_ENDPOINTS}
    for name, inputs in (("baseline-full", base_inputs), ("compose", current_inputs)):
        value = captured.json(worker / ("commands/" + name + ".stdout"))
        pin = captured.used[str(worker / ("commands/" + name + ".stdout"))]["identity"]
        coverage, cohorts, mode = expected_coverage, [], "full-evidence"
        if name == "compose" and extension is not None:
            coverage = {
                "active_modules": THREE_SOURCE_COUNTS["modules"],
                "mathematical_inputs": THREE_SOURCE_COUNTS["mathematical_inputs"],
                "registered_projects": THREE_SOURCE_COUNTS["projects"],
                "endpoint_entries": THREE_SOURCE_COUNTS["endpoints"],
                "unchanged_baseline_modules": FULL_MODULES, "new_modules": THREE_MODULES,
                "extension_overlap_modules": [], "changed_registry_projects": THREE_PROJECTS,
                "checked_extension_modules": 3, "extension_audited_projects": 3,
                "extension_audited_endpoint_entries": 9, "baseline_only_projects": FULL_PROJECTS,
                "baseline_only_endpoint_entries": FULL_ENDPOINTS}
            cohorts = [{
                "source_commit": THREE_CANDIDATE["commit"], "base": BASE_COMMIT,
                "mode": "changed", "report_path": EXTENSION_PATH,
                "report_sha256": extension["request"]["report"]["sha256"],
                "selected_modules": 3, "audited_projects": 3, "endpoint_entries": 9,
                "accepted_unchanged_replay_keys": 0, "fresh_replays": 3,
                "new_modules": THREE_MODULES, "overlap_modules": [],
                "new_or_changed_contracts": THREE_PROJECTS,
                "source_tree_sha256": extension["report"]["source_tree_sha256"],
                "registry_sha256": extension["report"]["registry_sha256"],
                "base_context": {"kind": "exact-previous-source",
                                 "source_commit": BASE_COMMIT, "base_commit": BASE_COMMIT}}]
            mode = "composed"
            T.need(value.get("extension") == cohorts[0],
                   "Canonical singular extension alias differs")
        T.need(value.get("schema") == 2 and value.get("status") == "passed"
               and value.get("mode") == mode and value.get("errors") == []
               and value.get("extensions") == cohorts
               and value.get("input_git_blob_sha1") == inputs
               and value.get("coverage") == coverage
               and value["baseline"]["source_commit"] == BASE_COMMIT
               and value["baseline"]["audited_commit"] == BASE_COMMIT
               and value["baseline"]["ci"] == full["ci"]
               and value["baseline"]["archive_sha256"] == expected[BASELINE_TAR]["sha256"]
               and value["baseline"]["report_sha256"] == full["report"]["sha256"]
               and "postprocessing_recovery" not in value["baseline"],
               "Whole canonical full-evidence scope/provenance differs")
        if name == "baseline-full":
            T.need(terminal.get("baseline_projection_result") == pin
                   and terminal.get("baseline_projection_later_input_acceptance") is False,
                   "Projection canonical stdout identity/scope differs")
        else:
            T.need(pin == T.triple(expected["docs/audit/current_composition_validation.json"])
                   and value["coverage"] == terminal["coverage"]
                   and value["identity"] == terminal["identity"],
                   "Current validation is not the complete original canonical stdout")
    return expected


def check_payload(T, captured, item):
    raw = captured.read(item["payload"], MAX_BODY)
    T.need(T.pin(raw) == T.triple(item)
           and captured.used[item["payload"]]["filesystem_mode"] == 0o600,
           "Complete captured payload differs from its canonical output tuple")
    op = item["operation"]
    if item["path"] in CURRENT:
        old = captured.read(op["complete_original"]["path"], MAX_BODY)
        T.need(T.pin(old) == CURRENT[item["path"]]
               and captured.used[op["complete_original"]["path"]]["filesystem_mode"] == 0o600,
               "Captured complete replacement preimage differs")
        old_text, text = old.decode("utf-8"), raw.decode("utf-8")
        T.need(op["content_edits"] == [{"offset": 0, "old": old_text, "new": text}]
               and op["inverse_content_edits"] == [{"offset": 0, "old": text, "new": old_text}],
               "Complete current-record forward and inverse correspondence differs")
    return raw


def run(T, binding, request_raw, outcome, token, captured_entries, capsule_pin):
    """Return export eligibility separately from existing capsule custody and child status."""
    started = time.monotonic()
    deadline = min(started + MAX_SECONDS, T.START + 1200 - 180)
    attempts, exported = [], []
    expected = {}
    captured = None
    applied_limit = False
    old_limit = actual_limit = None
    status = "NOT_APPLICABLE_WITHOUT_ACTUAL_SUCCESS"
    failure = None
    terminal_pin = None
    try:
        T.need(time.monotonic() < deadline, "No optional export time remains after reserving custody")
        captured = Captured(T, captured_entries, deadline)
        worker = Path(binding["paths"]["output"])
        terminal_path = worker / "execution-receipt.json"
        if str(terminal_path) not in captured.entries:
            return {"schema": SCHEMA, "status": status, "capsule": capsule_pin,
                    "actual_worker_terminal": None, "actual_outer_returncode": outcome.get("returncode"),
                    "actual_child_returncode": outcome.get("actual_child_returncode"),
                    "candidate_adoption_allowed": False, "files": [], "attempts": [],
                    "native_or_publication_acceptance_inferred": False}
        terminal_raw = captured.read(terminal_path)
        terminal = T.parse(terminal_raw)
        terminal_pin = T.pin(terminal_raw)
        if not eligible(T, binding, outcome, terminal):
            return {"schema": SCHEMA, "status": status, "capsule": capsule_pin,
                    "actual_worker_terminal": terminal_pin,
                    "actual_outer_returncode": outcome.get("returncode"),
                    "actual_child_returncode": outcome.get("actual_child_returncode"),
                    "candidate_adoption_allowed": False, "files": [], "attempts": [],
                    "native_or_publication_acceptance_inferred": False}
        status = "FAILED_SUCCESSFUL_OUTPUT_EXPORT_CUSTODY_REMAINS_VALID"
        old_limit = resource.getrlimit(resource.RLIMIT_AS)
        soft, hard = old_limit
        target = ADDRESS_SPACE_LIMIT
        if soft != resource.RLIM_INFINITY:
            target = min(target, soft)
        if hard != resource.RLIM_INFINITY:
            target = min(target, hard)
        T.need(target > 0, "Actual address-space bound is unavailable")
        resource.setrlimit(resource.RLIMIT_AS, (target, hard))
        actual_limit = target
        applied_limit = True
        expected = validate_evidence(T, binding, request_raw, outcome, terminal, captured)
        for name in [path for path in OUTPUTS if path in expected]:
            captured.clock()
            item = expected[name]
            raw = check_payload(T, captured, item)
            result = upload(T, raw, token, item, deadline, attempts)
            T.need(T.stamp(Path(item["payload"]).lstat()) == captured.used[item["payload"]]["stamp"],
                   "Retained output changed during complete server readback")
            result["retained_payload"] = {"path": item["payload"], **T.pin(raw), "filesystem_mode": 0o600}
            result["repository_mode"] = item["mode"]
            exported.append(result)
            del raw
        captured.recheck()
        T.need(len(exported) == len(attempts) == len(expected)
               and len(expected) in (7, 8)
               and {item["path"] for item in exported} == set(expected)
               and all(item["full_remote_readback"] for item in attempts),
               "All required complete reusable server objects are required")
        T.need(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * 1024 <= ADDRESS_SPACE_LIMIT,
               "Observed complete-output peak RSS exceeded the reviewed bound")
        captured.clock()
        status = "COMPLETE_REQUIRED_SERVER_OBJECTS_NOT_ADOPTED"
    except BaseException as error:
        status = "FAILED_SUCCESSFUL_OUTPUT_EXPORT_CUSTODY_REMAINS_VALID"
        failure = {"type": type(error).__name__, "message": str(error)}
    finally:
        if applied_limit:
            try:
                resource.setrlimit(resource.RLIMIT_AS, old_limit)
            except BaseException as error:
                status = "FAILED_SUCCESSFUL_OUTPUT_EXPORT_CUSTODY_REMAINS_VALID"
                failure = {"type": type(error).__name__, "message": str(error),
                           "phase": "restore_address_space_limit", "prior_failure": failure}
    return {
        "schema": SCHEMA, "status": status, "capsule": capsule_pin,
        "request": T.pin(request_raw), "candidate": binding["candidate"],
        "native_request": T.triple(binding["native_request"]),
        "actual_worker_terminal": terminal_pin,
        "actual_input_evidence": captured.pins() if captured is not None else {},
        "actual_outer_returncode": outcome.get("returncode"),
        "actual_child_returncode": outcome.get("actual_child_returncode"),
        "files": exported, "attempts": attempts, "failure": failure,
        "required_output_paths": [path for path in OUTPUTS if path in expected],
        "candidate_adoption_allowed": status == "COMPLETE_REQUIRED_SERVER_OBJECTS_NOT_ADOPTED",
        "independent_root_adoption_still_required": True,
        "maximum_one_body_bytes": MAX_BODY, "maximum_response_bytes": MAX_RESPONSE,
        "maximum_total_output_bytes": MAX_TOTAL_OUTPUTS,
        "reserved_remaining_custody_seconds": 180,
        "one_inflight_http_read_seconds": HTTP_SECONDS,
        "address_space_limit_bytes": ADDRESS_SPACE_LIMIT,
        "actual_applied_address_space_limit_bytes": actual_limit,
        "observed_peak_rss_kib": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        "elapsed_seconds": time.monotonic() - started,
        "source_invariance_scope": "Exact captured before/after source censuses, mathematical inputs and Git controls",
        "candidate_checkout_read_by_helper": False,
        "binary_baseline_tar_rebuilt": False,
        "new_reference_created_by_helper": False, "candidate_writes": 0,
        "native_or_publication_acceptance_inferred": False}
