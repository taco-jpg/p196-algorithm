#!/usr/bin/env python3
"""Named-equality Positive repair then FourReturn using49 exact accepted objects; no provider replay, repository build, ref write, or credential use."""
import argparse
import base64
import gzip
import io
import hashlib
import json
import os
import re
import resource
import signal
import stat
import subprocess
import sys
import tarfile
import time
import traceback
import urllib.request
from decimal import Decimal
from pathlib import Path, PurePosixPath

REPOSITORY = "taco-jpg/p196-algorithm"
BRANCH = "p196-custody/f86-v163-recovery"
PACKET = "research/checkpoints/positive-four-return-hosted-verification206"
PHYSICAL_CUSTODY = (47650, "30a08fbc53e5a845ab45f1bc5f1e826015ff0af14244add46f733ce04340fd99")
PHYSICAL_CUSTODY_GIT = "b4766beda25cca68b80ef062b0bc215b938edc2c"
TARGETS = [
  {
    "module": "OneEightLow111ZeroPositiveMatchedReturn",
    "source_origin_commit": "7287f72fc816dfc846db58bb029eac94256100f1",
    "source_origin_readback": "0436d05cbecf5d036c4282da3090208aea5d0803",
    "peer_commit": "886d981bc33fe33514e3e668d6ca1855667f197c",
    "peer_readback": "4d118bb44156a6eafc4ec68312b81e696cfbc763",
    "source_pin": [
      84933,
      "abc7c2151bc41507b9a1a198a4c26610b2af0be6b840163f1a64f69d8df5c8dd"
    ],
    "source_git_sha1": "30bae596464f0cb366471958612091d619487428",
    "source_imports": [
      "OneEightLow111ZeroNineFutureEntry",
      "ComplementaryFutureNineStep"
    ],
    "source_commands": [],
    "source_queries": [],
    "audit_pin": [
      171640,
      "c569dfc33b00eb163d12e4f2231a5f04f445cf81b38aad31ec2a17fee95eab20"
    ],
    "audit_git_sha1": "bf76b1dbd4bff076a20397c0b85c5f53a96a2305",
    "audit_imports": [
      "OneEightLow111ZeroPositiveMatchedReturn"
    ],
    "audit_commands": [
      "#print axioms P196.Research.OneEightLow111ZeroPositiveMatchedReturn.same_canonical_nine_future_complete_step",
      "#print axioms P196.Research.OneEightLow111ZeroPositiveMatchedReturnLiteral.literal_same_canonical_nine_future_complete_step",
      "#print axioms P196.Research.OneEightLow111ZeroPositiveMatchedReturn.same_lower_nine_triple_transition",
      "#print axioms P196.Research.OneEightLow111ZeroPositiveMatchedReturnLiteral.literal_same_lower_nine_triple_transition",
      "#print axioms P196.Research.OneEightLow111ZeroPositiveMatchedReturn.same_lower_nine_first_positive_matched_return",
      "#print axioms P196.Research.OneEightLow111ZeroPositiveMatchedReturnLiteral.literal_same_lower_nine_first_positive_matched_return",
      "#print axioms P196.Research.OneEightLow111ZeroPositiveMatchedReturn.same_complete_phase_b_zero_positive_matched_return",
      "#print axioms P196.Research.OneEightLow111ZeroPositiveMatchedReturnLiteral.literal_same_complete_phase_b_zero_positive_matched_return"
    ],
    "audit_queries": [
      [
        "axioms",
        "P196.Research.OneEightLow111ZeroPositiveMatchedReturn.same_canonical_nine_future_complete_step"
      ],
      [
        "axioms",
        "P196.Research.OneEightLow111ZeroPositiveMatchedReturnLiteral.literal_same_canonical_nine_future_complete_step"
      ],
      [
        "axioms",
        "P196.Research.OneEightLow111ZeroPositiveMatchedReturn.same_lower_nine_triple_transition"
      ],
      [
        "axioms",
        "P196.Research.OneEightLow111ZeroPositiveMatchedReturnLiteral.literal_same_lower_nine_triple_transition"
      ],
      [
        "axioms",
        "P196.Research.OneEightLow111ZeroPositiveMatchedReturn.same_lower_nine_first_positive_matched_return"
      ],
      [
        "axioms",
        "P196.Research.OneEightLow111ZeroPositiveMatchedReturnLiteral.literal_same_lower_nine_first_positive_matched_return"
      ],
      [
        "axioms",
        "P196.Research.OneEightLow111ZeroPositiveMatchedReturn.same_complete_phase_b_zero_positive_matched_return"
      ],
      [
        "axioms",
        "P196.Research.OneEightLow111ZeroPositiveMatchedReturnLiteral.literal_same_complete_phase_b_zero_positive_matched_return"
      ]
    ],
    "literal_declarations": 4,
    "original_failed_source_origin_commit": "ee26ab1a5feb3601a41199886b546a3339bf107e",
    "original_failed_source_git_sha1": "9db33b38cb6f989a7db23b82e130cef6d2d77fba",
    "source_origin_path": "research/checkpoints/zero-positive-nextb-named-equality-source204/source/OneEightLow111ZeroPositiveMatchedReturn.lean.txt",
    "peer_scope": "The inherited peer_commit/readback cover the unchanged whole mathematical source. The current proof-local named-equality repair has the separate genuine source review below.",
    "current_named_equality_repair_review_commit": "6a97cef20c5b6325d2749dfe410447f2e9d293e2",
    "current_named_equality_repair_review_main_blob": "bff88bd15d7ba04e7f89ce6f78349ad576380784",
    "current_named_equality_repair_review_descriptor_blob": "d3beba6b605371fbd40ac358e6e0066fe6ae7839",
    "current_named_equality_repair_review_readback_blob": "7d17d9e13c5b16133ee6c8862e50ff132d3e2fae",
    "current_named_equality_repair_status": "GENUINE_SOURCE_ONLY_REVIEW_PASSED_NATIVE_UNCOMPILED",
    "prior_rejected_ascription_source": {
      "source_origin_commit": "6239702cf62c47d390852c710fdea155940cfe39",
      "source_origin_readback": "d378b2535796281be96a99e1fdc9b52341e2b9cd",
      "source_pin": [
        84895,
        "29eb8c7ce0d00a0ba7fd1eae4d5587aabe1e7a6a18c1323fd2678aaac1b9f31b"
      ],
      "source_git_sha1": "12ad6f3eb08be2ba347948392583f4992a63c3c1",
      "author_review": "2f0971170aa6798177f0900fdfed8d2050e3870b",
      "root_review": "6ad0e758fb234f7c540d01bdd4933da697edc373",
      "actual_failure_log_blob": "a6bbc42bbb69e19e60cc14925b323739e371c9aa",
      "qualification": "Historical source-only approval; actual202 compilation rejected the unchanged remainder at the same line. No acceptance is inferred."
    }
  },
  {
    "module": "OneEightLow111FourReturn",
    "source_origin_commit": "be879a4d62e1b4dc4b6852dc64a1689bd9877966",
    "source_origin_readback": "9d0d9d797f8b9a27aafcb53e26d0a85f0d77d7cb",
    "peer_commit": "7abc9969b6cb050aa495fd47d71daf635b05ac7f",
    "peer_readback": "a24185021785f2d7b6463e85a5f150fe4e1dcd8a",
    "source_pin": [
      39057,
      "03f14ca3878a22bcb2b38088e11b8ccbb3bdb9c7154dc677ae2b3de1e9400220"
    ],
    "source_git_sha1": "352479efb3edb6348aa9751cee12e296bb248e42",
    "source_imports": [
      "OneEightLow111Corridor",
      "ThreeTwelveCarryBalanceReturn"
    ],
    "source_commands": [
      "#print axioms same_four_boundary_return",
      "#print axioms same_four_complete_return",
      "#print axioms same_complete_phase_b_one_eight_four_return"
    ],
    "source_queries": [
      [
        "axioms",
        "P196.Research.OneEightLow111FourReturn.same_four_boundary_return"
      ],
      [
        "axioms",
        "P196.Research.OneEightLow111FourReturn.same_four_complete_return"
      ],
      [
        "axioms",
        "P196.Research.OneEightLow111FourReturn.same_complete_phase_b_one_eight_four_return"
      ]
    ],
    "audit_pin": [
      71021,
      "9a74b499da80541f512cbed689a6ba7dde55f6513696e174958d066c94f13b8b"
    ],
    "audit_git_sha1": "3047510cdedef555447bf096aa5551faa9c06c91",
    "audit_imports": [
      "OneEightLow111FourReturn"
    ],
    "audit_commands": [
      "#check P196.Research.OneEightLow111FourReturn.same_four_boundary_return",
      "#print axioms P196.Research.OneEightLow111FourReturn.same_four_boundary_return",
      "#check literal_same_four_boundary_return",
      "#print axioms literal_same_four_boundary_return",
      "#check P196.Research.OneEightLow111FourReturn.same_four_complete_return",
      "#print axioms P196.Research.OneEightLow111FourReturn.same_four_complete_return",
      "#check literal_same_four_complete_return",
      "#print axioms literal_same_four_complete_return",
      "#check P196.Research.OneEightLow111FourReturn.same_complete_phase_b_one_eight_four_return",
      "#print axioms P196.Research.OneEightLow111FourReturn.same_complete_phase_b_one_eight_four_return",
      "#check literal_same_complete_phase_b_one_eight_four_return",
      "#print axioms literal_same_complete_phase_b_one_eight_four_return"
    ],
    "audit_queries": [
      [
        "check",
        "P196.Research.OneEightLow111FourReturn.same_four_boundary_return"
      ],
      [
        "axioms",
        "P196.Research.OneEightLow111FourReturn.same_four_boundary_return"
      ],
      [
        "check",
        "P196.Research.OneEightLow111FourReturnLiteral.literal_same_four_boundary_return"
      ],
      [
        "axioms",
        "P196.Research.OneEightLow111FourReturnLiteral.literal_same_four_boundary_return"
      ],
      [
        "check",
        "P196.Research.OneEightLow111FourReturn.same_four_complete_return"
      ],
      [
        "axioms",
        "P196.Research.OneEightLow111FourReturn.same_four_complete_return"
      ],
      [
        "check",
        "P196.Research.OneEightLow111FourReturnLiteral.literal_same_four_complete_return"
      ],
      [
        "axioms",
        "P196.Research.OneEightLow111FourReturnLiteral.literal_same_four_complete_return"
      ],
      [
        "check",
        "P196.Research.OneEightLow111FourReturn.same_complete_phase_b_one_eight_four_return"
      ],
      [
        "axioms",
        "P196.Research.OneEightLow111FourReturn.same_complete_phase_b_one_eight_four_return"
      ],
      [
        "check",
        "P196.Research.OneEightLow111FourReturnLiteral.literal_same_complete_phase_b_one_eight_four_return"
      ],
      [
        "axioms",
        "P196.Research.OneEightLow111FourReturnLiteral.literal_same_complete_phase_b_one_eight_four_return"
      ]
    ],
    "literal_declarations": 3
  }
]
STANDARD_PINS = (298950, "3ed3dbdaa60c313d25c44331f1cb4bb492d0053ae7ec79406fa106b2e7bae124")
LEAN_SHA = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_REF = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LIMITS = {"memory_bytes": 8 * 1024**3, "cpu_seconds": 600,
          "wall_seconds": 600, "stack_bytes": 64 * 1024**2,
          "output_file_bytes": 64 * 1024**2,
          "tooling_file_bytes": 512 * 1024**2, "cpu_count": 1}
RUNNER_BUDGET_NS = 750 * 10**9
FINAL_RESERVE_NS = 30 * 10**9
CHUNK = 1024 * 1024

class VerificationError(RuntimeError):
    pass

class StoppedBySignal(VerificationError):
    pass

def require(ok, message):
    if not ok:
        raise VerificationError(message)

def sha_bytes(raw):
    return hashlib.sha256(raw).hexdigest()

def fingerprint(path):
    require(path.is_file() and not path.is_symlink(), "Expected regular file: " + str(path))
    before = path.stat()
    h = hashlib.sha256()
    count = 0
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(CHUNK), b""):
            h.update(chunk)
            count += len(chunk)
    after = path.stat()
    require((before.st_size, before.st_mtime_ns, before.st_ino) ==
            (after.st_size, after.st_mtime_ns, after.st_ino), "File changed during read")
    return {"bytes": count, "sha256": h.hexdigest(),
            "permissions": stat.S_IMODE(after.st_mode)}

def bind_raw(raw, pin, label):
    require(len(raw) == pin[0] and sha_bytes(raw) == pin[1], "Wrong exact bytes: " + label)

def bind_file(path, pin):
    got = fingerprint(path)
    require((got["bytes"], got["sha256"]) == pin, "Wrong file: " + str(path))
    return got

def atomic_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()
    temporary = path.with_name(path.name + ".partial")
    with temporary.open("wb") as f:
        f.write(raw)
        f.flush()
        os.fsync(f.fileno())
    os.replace(temporary, path)

def exact_write(path, raw, mode=0o644):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as f:
        f.write(raw)
        f.flush()
        os.fsync(f.fileno())
    os.chmod(path, mode)

def unique_json(raw):
    def hook(items):
        result = {}
        for key, value in items:
            require(key not in result, "Duplicate JSON key")
            result[key] = value
        return result
    return json.loads(raw, object_pairs_hook=hook)

def seconds(ns):
    return format(Decimal(ns) / Decimal(10**9), ".9f")

def safe_member(name):
    p = PurePosixPath(name)
    require(not p.is_absolute() and ".." not in p.parts, "Unsafe archive member")
    return p

def git_blob_sha1(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()

def module_path(name, suffix):
    require(isinstance(name, str) and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*", name),
            "Unsafe module identity")
    return Path(*name.split(".")).with_suffix(suffix)

def validate_closed_manifest(closure, custody):
    names = [row["module"] for row in TARGETS]
    require(closure.get("schema") == "p196-closed-accepted-object-carriers-v1" and
            closure.get("complete") is True and closure.get("unresolved") == [],
            "Accepted remote object closure is incomplete")
    require(closure.get("physical_custody_sha256") == PHYSICAL_CUSTODY[1] and
            closure.get("target_order") == names, "Wrong original custody or target order")
    recorded = custody["objects"]
    require(len(recorded) == 49 and len({row["module"] for row in recorded}) == 49,
            "Wrong exact accepted-provider count")
    expected = {row["module"]: row for row in recorded}
    require(not set(names) & set(expected), "A selected new target was supplied as an accepted provider")
    carriers = closure["objects"]
    require(len(carriers) == 49 and len({row["module"] for row in carriers}) == 49 and
            {row["module"] for row in carriers} == set(expected), "Carrier provider union changed")
    for row in carriers:
        name = row["module"]
        module_path(name, ".olean")
        old = expected[name]
        require(old["binding_match"] is True and old["symlink"] is False and
                isinstance(old["bytes"], int) and 0 < old["bytes"] <= LIMITS["output_file_bytes"],
                "Original provider binding is not exact")
        require(row["encoding"] in ("gzip", "base64", "base64-gzip"),
                "Unsupported or unresolved carrier encoding")
        require(isinstance(row.get("admission"), dict) and row["admission"],
                "Missing retained provider admission locator")
        parts = row["parts"]
        require(isinstance(parts, list) and 1 <= len(parts) <= 128,
                "Missing ordered carrier parts")
        if row["encoding"] == "gzip":
            require(1 <= len(parts) <= 128, "Ordered raw gzip parts require a bounded nonempty list")
        for part in parts:
            require(isinstance(part.get("commit"), str) and
                    re.fullmatch(r"[0-9a-f]{40}", part["commit"]), "Unpinned carrier commit")
            require(isinstance(part.get("path"), str) and
                    re.fullmatch(r"[A-Za-z0-9_./-]+", part["path"]) and
                    ".." not in PurePosixPath(part["path"]).parts and
                    not PurePosixPath(part["path"]).is_absolute(), "Unsafe carrier path")
            require(isinstance(part.get("bytes"), int) and not isinstance(part["bytes"], bool) and
                    0 < part["bytes"] <= 128 * CHUNK, "Invalid encoded carrier size")
            require(re.fullmatch(r"[0-9a-f]{64}", part["sha256"]) and
                    re.fullmatch(r"[0-9a-f]{40}", part["git_blob_sha1"]), "Missing encoded carrier pins")
        require(sum(part["bytes"] for part in parts) <= 256 * CHUNK,
                "Encoded provider exceeds bounded restoration envelope")
    graph = closure["accepted_imports"]
    require(isinstance(graph, dict) and set(graph) == set(expected), "Accepted import graph is incomplete")
    for name, imports in graph.items():
        require(isinstance(imports, list) and len(imports) == len(set(imports)) and
                all(isinstance(dep, str) and dep in set(expected) | {"Std"} for dep in imports),
                "Unresolved accepted-provider import: " + name)
    target_map = {row["module"]: row for row in TARGETS}
    available = set(expected)
    for target in TARGETS:
        require(set(target["source_imports"]) <= available, "New target is ordered before its dependency")
        available.add(target["module"])
    visited, active = set(), set()
    def visit(name):
        if name == "Std":
            return
        require(name not in active, "Cyclic project import graph")
        if name in visited:
            return
        active.add(name)
        imports = graph[name] if name in graph else target_map[name]["source_imports"]
        for dependency in imports:
            visit(dependency)
        active.remove(name)
        visited.add(name)
    for name in names:
        visit(name)
    require(visited - set(names) == set(expected), "Provider union is not exactly the selected import closure")
    return expected

def parse_queries(raw, expected):
    text = raw.decode("utf-8", errors="strict")
    require("\x00" not in text, "NUL in Lean output")
    require(not re.search(r"(?m)^.*\b(?:error|warning):", text),
            "Unexpected Lean diagnostic in successful query stage")
    expected = [tuple(item) for item in expected]
    aliases = {}
    for _, full in expected:
        for alias in (full, full.rsplit(".", 1)[-1]):
            require(alias not in aliases or aliases[alias] == full, "Ambiguous expected query spelling")
            aliases[alias] = full
    def canonical(name):
        return aliases.get(name, name)
    events = []
    ax = re.compile(r"(?m)^'([A-Za-z0-9_.]+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$")
    for match in ax.finditer(text):
        values = [x.strip() for x in (match.group(2) or "").split(",") if x.strip()]
        require(set(values) <= ALLOWED_AXIOMS, "Unapproved axiom in actual output")
        events.append({"kind": "axioms", "name": canonical(match.group(1)),
                       "axioms": values, "start": match.start(), "end": match.end()})
    check_names = []
    for kind, full in expected:
        if kind == "check":
            check_names.extend((full, full.rsplit(".", 1)[-1]))
    if check_names:
        check = re.compile(r"(?m)^(" + "|".join(re.escape(x) for x in sorted(set(check_names), key=len, reverse=True)) + r")(?=\s|:|\()")
        for match in check.finditer(text):
            events.append({"kind": "check", "name": canonical(match.group(1)),
                           "start": match.start(), "end": match.end()})
    events.sort(key=lambda row: row["start"])
    observed = [(row["kind"], row["name"]) for row in events]
    require(observed == expected, "Ordered full-query output mismatch: " + repr(observed))
    for index, row in enumerate(events):
        if row["kind"] == "check":
            end = events[index + 1]["start"] if index + 1 < len(events) else len(text)
            body = text[row["start"]:end].strip()
            require(":" in body and len(body) > len(row["name"].rsplit(".", 1)[-1]),
                    "Incomplete #check output")
            row["complete_type_output"] = body
    return {"status": "PASS_ALL_ORDERED_QUERIES", "events": events,
            "expected_output_count": len(expected),
            "raw_log_bytes": len(raw), "raw_log_sha256": sha_bytes(raw)}

class Run:
    def __init__(self, root, activation, bootstrap, closure, custody):
        self.root, self.evidence = root, root / "evidence"
        self.work = root / "work"
        self.work.mkdir(exist_ok=False)
        self.start_ns = bootstrap["started_monotonic_ns"]
        require(isinstance(self.start_ns, int) and self.start_ns <= time.monotonic_ns(),
                "Invalid bootstrap monotonic origin")
        self.activation, self.closure, self.custody = activation, closure, custody
        self.expected_providers = validate_closed_manifest(closure, custody)
        self.provider_paths, self.source_paths, self.runtime_records = [], [], []
        self.active_pid = None
        self.allowed_cpus = sorted(os.sched_getaffinity(0))
        require(self.allowed_cpus, "No allowed CPU")
        self.cpu = self.allowed_cpus[0]
        self.report = {
            "schema": "p196-positive-four-named-equality-hosted-native-result-v1", "status": "RUNNING",
            "target_order": [row["module"] for row in TARGETS],
            "modules": [{"module": row["module"], "status": "UNRUN", "accepted": False,
                         "source_query_count": len(row["source_queries"]),
                         "full_audit_query_count": len(row["audit_queries"]),
                         "full_literal_declarations": row["literal_declarations"]}
                        for row in TARGETS],
            "component_verified_prefix": [], "accepted_modules": [],
            "canonical_pool_admission": False,
            "github": {k: os.environ.get(k) for k in
                       ("GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_REF_NAME",
                        "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT")},
            "activation_id": activation["activation_id"], "task": activation["task"],
            "prior_accounting": activation["prior_accounting"],
            "closed_manifest_pin": activation["closed_manifest_pin"],
            "limits": LIMITS, "job_timeout_minutes": 14,
            "runner_budget_seconds": 750, "finalization_reserve_seconds": 30,
            "allowed_cpu_list_before": self.allowed_cpus, "selected_cpu": self.cpu,
            "stages": [], "downloads": [], "restored_accepted_objects": [],
            "provider_mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY",
            "provider_reconstruction_attempts": 0,
            "provider_verification_is_repeated": False,
            "provider_mathematical_credit": 0,
            "old70705_status": "INTERRUPTED_UNKNOWN",
            "unknown_historical_remainder": "UNQUANTIFIED",
            "runner_started_unix_ns": time.time_ns()}
        self.save()

    def save(self):
        rows = self.report["stages"]
        self.report["controlled_subprocesses_started"] = sum(bool(r.get("started")) for r in rows)
        self.report["p196_verification_subprocesses_started"] = sum(
            bool(r.get("started")) and r["role"] in ("provider", "leaf") for r in rows)
        self.report["accepted_provider_stage_reruns_started"] = sum(
            bool(r.get("started")) and r["role"] == "provider" for r in rows)
        self.report["accepted_source_recompilations_started"] = sum(
            bool(r.get("started")) and r["role"] == "provider" and r["kind"] == "compile" for r in rows)
        self.report["accepted_provider_replays_started"] = sum(
            bool(r.get("started")) and r["role"] == "provider" and r["kind"] == "default_replay" for r in rows)
        self.report["process_count_scope"] = "Direct controlled subprocesses only; no historical or descendant process count inferred"
        self.report["current_runner_charge_ns"] = time.monotonic_ns() - self.start_ns
        self.report["current_runner_charge_seconds"] = seconds(self.report["current_runner_charge_ns"])
        self.report["charge_scope"] = "From bootstrap monotonic start to this observation; final JSON write and artifact upload excluded"
        prior = self.activation["prior_accounting"]
        self.report["prior_consumed_seconds"] = None
        self.report["all_column50_seconds"] = None
        self.report["all_column50_known_lower_bound_seconds"] = format(
            Decimal(prior["all_column50_known_lower_bound_seconds"]) +
            Decimal(self.report["current_runner_charge_ns"]) / Decimal(10**9), "f")
        atomic_json(self.evidence / "LEAN_VERIFICATION.json", self.report)

    def remaining(self):
        return self.start_ns + RUNNER_BUDGET_NS - time.monotonic_ns()

    def check_lease(self):
        require(int(time.time() * 1000) < self.activation["task"]["expiresAt"],
                "Current supplied lease expired before subprocess launch")

    def download(self, url, destination, max_bytes):
        require(url.startswith(("https://raw.githubusercontent.com/",
                                "https://github.com/leanprover/",
                                "https://codeload.github.com/leanprover/")),
                "Unexpected download origin")
        require(self.remaining() > FINAL_RESERVE_NS + 5 * 10**9, "No setup time remains")
        destination.parent.mkdir(parents=True, exist_ok=True)
        begin, wall = time.monotonic_ns(), time.time_ns()
        row = {"url": url, "destination": str(destination),
               "started_unix_ns": wall, "status": "INCOMPLETE"}
        self.report["downloads"].append(row)
        try:
            timeout = max(1, min(60, int((self.remaining() - FINAL_RESERVE_NS) / 10**9)))
            request = urllib.request.Request(url, headers={"User-Agent": "P196-pinned-public-verification"})
            h, count = hashlib.sha256(), 0
            with urllib.request.urlopen(request, timeout=timeout) as response, destination.open("xb") as out:
                row["resolved_url"] = response.geturl()
                while True:
                    require(self.remaining() > FINAL_RESERVE_NS, "Setup cumulative deadline reached")
                    chunk = response.read(CHUNK)
                    if not chunk:
                        break
                    count += len(chunk)
                    require(count <= max_bytes, "Download exceeds declared size envelope")
                    out.write(chunk)
                    h.update(chunk)
                out.flush()
                os.fsync(out.fileno())
            row.update({"status": "COMPLETE", "bytes": count, "sha256": h.hexdigest()})
        finally:
            row["ended_unix_ns"] = time.time_ns()
            row["elapsed_ns"] = time.monotonic_ns() - begin
            self.save()
        return destination.read_bytes() if max_bytes <= 2 * CHUNK else None

    def native_environment(self, toolchain, objects):
        env = {key: os.environ[key] for key in ("HOME", "LANG", "LC_ALL", "TMPDIR", "TZ")
               if key in os.environ}
        env.update({"PATH": str(toolchain / "bin") + ":/usr/bin:/bin",
                    "LEAN_PATH": str(objects) + ":" + str(toolchain / "lib/lean"),
                    "LEAN_SYSROOT": str(toolchain),
                    "LD_LIBRARY_PATH": str(toolchain / "lib/lean"),
                    "LEAN_NUM_THREADS": "1", "NO_COLOR": "1", "TERM": "dumb",
                    "MAKEFLAGS": "-j1", "CMAKE_BUILD_PARALLEL_LEVEL": "1"})
        return env

    def stop_group(self, pid, sig):
        try:
            os.killpg(pid, sig)
            return True
        except ProcessLookupError:
            return False

    def stage(self, label, role, kind, command, cwd, env, queries=None, protected=None):
        self.check_lease()
        available = self.remaining() - FINAL_RESERVE_NS
        require(available >= 2 * 10**9, "Insufficient cumulative budget for another subprocess")
        wall_ns = min(LIMITS["wall_seconds"] * 10**9, available)
        before = {str(p): fingerprint(p) for p in (protected or [])}
        row = {
            "label": label, "role": role, "kind": kind, "command": command,
            "cwd": str(cwd), "environment": {k: env.get(k) for k in
                ("PATH", "LEAN_PATH", "LEAN_SYSROOT", "LD_LIBRARY_PATH", "LEAN_NUM_THREADS",
                 "NO_COLOR", "TERM", "MAKEFLAGS", "CMAKE_BUILD_PARALLEL_LEVEL")},
            "effective_limits": {**LIMITS, "wall_seconds": seconds(wall_ns)},
            "selected_cpu": self.cpu, "started": False, "status": "INCOMPLETE",
            "protected_before": before, "returncode": None, "timed_out": False,
            "measured_wall_overrun": False, "output_limit_exceeded": False,
            "query_status": "NOT_EVALUATED",
            "effective_file_limit_bytes": (LIMITS["tooling_file_bytes"] if role == "tooling"
                                           else LIMITS["output_file_bytes"])}
        self.report["stages"].append(row)
        log = self.evidence / "logs" / (label + ".log")
        log.parent.mkdir(parents=True, exist_ok=True)
        begin, unix = time.monotonic_ns(), time.time_ns()
        row["launch_unix_ns"], row["launch_monotonic_ns"] = unix, begin
        self.save()
        def limits():
            os.setsid()
            os.sched_setaffinity(0, {self.cpu})
            resource.setrlimit(resource.RLIMIT_AS, (LIMITS["memory_bytes"], LIMITS["memory_bytes"]))
            resource.setrlimit(resource.RLIMIT_CPU, (600, 600))
            resource.setrlimit(resource.RLIMIT_STACK, (LIMITS["stack_bytes"], LIMITS["stack_bytes"]))
            resource.setrlimit(resource.RLIMIT_FSIZE,
                               (row["effective_file_limit_bytes"], row["effective_file_limit_bytes"]))
        proc, usage, status = None, None, None
        cleanup = []
        try:
            with log.open("xb") as output:
                proc = subprocess.Popen(command, cwd=cwd, env=env, stdout=output,
                                        stderr=subprocess.STDOUT, preexec_fn=limits)
                self.active_pid = proc.pid
                row["started"], row["pid"] = True, proc.pid
                self.save()
                deadline = begin + wall_ns
                while True:
                    pid, observed, measured = os.wait4(proc.pid, os.WNOHANG)
                    if pid:
                        status, usage = observed, measured
                        break
                    output_overrun = log.stat().st_size > LIMITS["output_file_bytes"]
                    if time.monotonic_ns() >= deadline or output_overrun:
                        row["timed_out"] = time.monotonic_ns() >= deadline
                        row["output_limit_exceeded"] = output_overrun
                        cleanup.append({"signal": "SIGTERM", "unix_ns": time.time_ns(),
                                        "sent": self.stop_group(proc.pid, signal.SIGTERM)})
                        grace = time.monotonic_ns() + 2 * 10**9
                        while time.monotonic_ns() < grace:
                            pid, observed, measured = os.wait4(proc.pid, os.WNOHANG)
                            if pid:
                                status, usage = observed, measured
                                break
                            time.sleep(0.02)
                        if status is None:
                            cleanup.append({"signal": "SIGKILL", "unix_ns": time.time_ns(),
                                            "sent": self.stop_group(proc.pid, signal.SIGKILL)})
                            _, status, usage = os.wait4(proc.pid, 0)
                        break
                    time.sleep(0.02)
                proc.returncode = os.waitstatus_to_exitcode(status)
                row["returncode"] = proc.returncode
                row["process_end_monotonic_ns"] = time.monotonic_ns()
                row["process_end_unix_ns"] = time.time_ns()
                row["wait_elapsed_ns"] = row["process_end_monotonic_ns"] - begin
                row["wait_elapsed_seconds"] = seconds(row["wait_elapsed_ns"])
                row["measured_wall_overrun"] = row["wait_elapsed_ns"] > wall_ns
                row["child_user_seconds"] = usage.ru_utime
                row["child_system_seconds"] = usage.ru_stime
                row["child_maxrss_kib"] = usage.ru_maxrss
                row["measured_cpu_overrun"] = usage.ru_utime + usage.ru_stime > 600
                output.flush()
                os.fsync(output.fileno())
        except BaseException as error:
            row["status"] = "FAILED_SUBPROCESS_EXCEPTION"
            row["exception_type"], row["exception"] = type(error).__name__, str(error)
            if proc is not None and proc.returncode is None:
                cleanup.append({"signal": "SIGKILL", "unix_ns": time.time_ns(),
                                "sent": self.stop_group(proc.pid, signal.SIGKILL)})
                try:
                    _, status, usage = os.wait4(proc.pid, 0)
                    proc.returncode = os.waitstatus_to_exitcode(status)
                    row["returncode"] = proc.returncode
                except ChildProcessError:
                    row["wait_recovery"] = "No waitable child; result not inferred"
            raise
        finally:
            if proc is not None:
                cleanup.append({"signal": "SIGKILL_REMAINING_GROUP", "unix_ns": time.time_ns(),
                                "sent": self.stop_group(proc.pid, signal.SIGKILL)})
            self.active_pid = None
            row["cleanup"] = cleanup
            row["terminal_observed_unix_ns"] = time.time_ns()
            row["stage_elapsed_ns"] = time.monotonic_ns() - begin
            row["stage_elapsed_seconds"] = seconds(row["stage_elapsed_ns"])
            if log.exists():
                row["log"] = {"path": str(log.relative_to(self.evidence)), **fingerprint(log)}
            row["protected_after"] = {str(p): fingerprint(p) for p in (protected or [])}
            row["protected_unchanged"] = row["protected_after"] == before
            atomic_json(self.evidence / "resources" / (label + ".json"), row)
            self.save()
        row["output_limit_exceeded"] = (row["output_limit_exceeded"] or
                                        log.stat().st_size > LIMITS["output_file_bytes"])
        rejection = []
        if row["returncode"] != 0:
            rejection.append("actual_nonzero_returncode")
        for key in ("timed_out", "measured_wall_overrun", "measured_cpu_overrun", "output_limit_exceeded"):
            if row[key]:
                rejection.append(key)
        if not row["protected_unchanged"]:
            rejection.append("protected_input_changed")
        if rejection:
            row["status"], row["rejection_reasons"] = "FAILED_ACTUAL_STAGE", rejection
            atomic_json(self.evidence / "resources" / (label + ".json"), row)
            self.save()
            raise VerificationError("Subprocess rejected; actual process result retained: " + label)
        if queries is not None:
            try:
                result = parse_queries(log.read_bytes(), queries)
            except BaseException as error:
                row["status"], row["query_status"] = "FAILED_QUERY_VALIDATION", "FAILED"
                row["query_error"] = str(error)
                atomic_json(self.evidence / "resources" / (label + ".json"), row)
                self.save()
                raise
            atomic_json(self.evidence / "queries" / (label + ".json"), result)
            row["query_status"] = result["status"]
            row["query_outputs"] = len(result["events"])
        row["status"] = "PASS"
        atomic_json(self.evidence / "resources" / (label + ".json"), row)
        self.save()
        return row

    def fetch_source(self, ref, path, destination, pin):
        require(re.fullmatch(r"[0-9a-f]{40}", ref), "Unpinned source commit")
        require(re.fullmatch(r"[A-Za-z0-9_./-]+", path) and ".." not in path,
                "Invalid source path")
        raw = self.download("https://raw.githubusercontent.com/" + REPOSITORY + "/" +
                            ref + "/" + path, destination, max(2 * CHUNK, pin[0]))
        if raw is None:
            raw = destination.read_bytes()
        bind_raw(raw, pin, path)
        return raw

    def restore_providers(self, objects):
        cache = {}
        for record in self.closure["objects"]:
            module = record["module"]
            expected = self.expected_providers[module]
            part_paths = []
            for index, part in enumerate(record["parts"]):
                identity = (part["bytes"], part["sha256"], part["git_blob_sha1"])
                if identity not in cache:
                    path = self.work / "carriers" / (part["sha256"] + ".encoded")
                    raw = self.fetch_source(part["commit"], part["path"], path,
                                            (part["bytes"], part["sha256"]))
                    require(git_blob_sha1(raw) == part["git_blob_sha1"],
                            "Encoded carrier Git binding differs: " + module)
                    cache[identity] = path
                part_paths.append(cache[identity])
            encoded = b"".join(path.read_bytes() for path in part_paths)
            if record["encoding"] in ("base64", "base64-gzip"):
                encoded = base64.b64decode(b"".join(encoded.split()), validate=True)
            if record["encoding"] in ("gzip", "base64-gzip"):
                with gzip.GzipFile(fileobj=io.BytesIO(encoded), mode="rb") as stream:
                    raw = stream.read(expected["bytes"] + 1)
                    require(len(raw) == expected["bytes"] and stream.read(1) == b"",
                            "Decoded gzip exceeds or misses exact provider size")
            else:
                raw = encoded
            bind_raw(raw, (expected["bytes"], expected["sha256"]), module)
            require(git_blob_sha1(raw) == expected["git_blob_sha1"],
                    "Decoded accepted object Git binding differs: " + module)
            destination = objects / module_path(module, ".olean")
            exact_write(destination, raw, expected["permissions"])
            got = bind_file(destination, (expected["bytes"], expected["sha256"]))
            require(got["permissions"] == expected["permissions"], "Restored provider mode changed")
            self.provider_paths.append(destination)
            self.report["restored_accepted_objects"].append({
                "module": module, "object_path": str(destination), **got,
                "git_blob_sha1": expected["git_blob_sha1"],
                "encoding": record["encoding"], "parts": record["parts"],
                "admission": record["admission"], "provider_compile_or_replay": False})
            self.save()
        require(len(self.provider_paths) == 49, "Accepted providers did not all restore")
        atomic_json(self.evidence / "RESTORED_ACCEPTED_OBJECTS.json",
                    self.report["restored_accepted_objects"])

    def execute(self):
        commit = os.environ["GITHUB_SHA"]
        source_root = self.work / "source"
        objects = self.work / "objects"
        source_root.mkdir()
        objects.mkdir()
        for spec in TARGETS:
            for kind, suffix in (("source", ".lean"), ("audit", "Audit.lean")):
                destination = source_root / (spec["module"] + suffix)
                raw = self.fetch_source(commit, PACKET + "/source/" + destination.name + ".txt",
                                        destination, tuple(spec[kind + "_pin"]))
                require(git_blob_sha1(raw) == spec[kind + "_git_sha1"], "Source Git pin changed")
                text = raw.decode("utf-8", errors="strict")
                require([line for line in text.splitlines() if line.lstrip().startswith("#")] ==
                        spec[kind + "_commands"], "Changed exact query-command inventory")
                require(re.findall(r"(?m)^import\s+([A-Za-z0-9_.]+)\s*$", text) ==
                        spec[kind + "_imports"], "Changed source or literal-audit imports")
                if kind == "audit":
                    require(len(re.findall(r"(?m)^(?:theorem|example)\s+(?:literal_[A-Za-z0-9_]+)?", text)) ==
                            spec["literal_declarations"], "Changed full literal declaration count")
                os.chmod(destination, 0o444)
                exact_write(self.evidence / "source" / destination.name, raw)
                self.source_paths.append(destination)
        pins_path = self.work / "STANDARD_LIBRARY_PINS.json"
        pins_raw = self.fetch_source(commit, PACKET + "/STANDARD_LIBRARY_PINS.json",
                                    pins_path, STANDARD_PINS)
        exact_write(self.evidence / "source/STANDARD_LIBRARY_PINS.json", pins_raw)
        self.restore_providers(objects)
        toolchain, checker_root = self.work / "toolchain", self.work / "checker"
        toolchain.mkdir()
        checker_root.mkdir()
        lean_archive = self.work / "lean-4.19.0-linux.tar.zst"
        self.download("https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst",
                      lean_archive, 700 * CHUNK)
        env = self.native_environment(toolchain, objects)
        self.stage("setup01_unpack_lean", "tooling", "unpack",
                   ["/usr/bin/tar", "--zstd", "-xf", str(lean_archive),
                    "--strip-components=1", "-C", str(toolchain)],
                   self.work, env)
        lean = toolchain / "bin/lean"
        require(fingerprint(lean)["sha256"] == LEAN_SHA, "Pinned Lean executable mismatch")
        for library, size, sha in [
            ("libleanshared.so", 153918616, "2ab605c74c78f9ba4431a7b5305a4b28a9071d8a826f223eb14fe5530f78e14d"),
            ("libleanshared_1.so", 6120, "44bc5837306f8e24a5db0db56d56ca3114415bd65e3b107426d3c93e21d20098"),
            ("libInit_shared.so", 6120, "44bc5837306f8e24a5db0db56d56ca3114415bd65e3b107426d3c93e21d20098")]:
            bind_file(toolchain / "lib/lean" / library, (size, sha))
        checker_archive = self.work / "lean4checker.tar.gz"
        self.download("https://codeload.github.com/leanprover/lean4checker/tar.gz/" + CHECKER_REF,
                      checker_archive, 64 * CHUNK)
        with tarfile.open(checker_archive, "r:gz") as tar:
            for member in tar:
                parts = safe_member(member.name).parts
                require(parts and parts[0] == "lean4checker-" + CHECKER_REF,
                        "Checker source archive prefix differs from pinned commit")
                require(not member.issym() and not member.islnk() and
                        (member.isdir() or member.isfile()), "Unexpected checker source member")
                if len(parts) == 1:
                    continue
                dst = checker_root.joinpath(*parts[1:])
                if member.isdir():
                    dst.mkdir(parents=True, exist_ok=True)
                else:
                    inp = tar.extractfile(member)
                    require(inp is not None, "Missing checker source bytes")
                    with inp:
                        exact_write(dst, inp.read(), member.mode & 0o777)
        require((checker_root / "lean-toolchain").read_text().strip() ==
                "leanprover/lean4:v4.19.0", "Checker toolchain mismatch")
        self.stage("setup02_build_official_checker", "tooling", "build_checker",
                   [str(toolchain / "bin/lake"), "build", "Lean4Checker", "lean4checker"],
                   checker_root, env)
        checker = checker_root / ".lake/build/bin/lean4checker"
        require(checker.is_file(), "Official checker did not build")
        standard_pins = unique_json(pins_raw)["files"]
        require(len(standard_pins) == 1471, "Wrong standard-library inventory size")
        observed_runtime = []
        for row in standard_pins:
            safe_member(row["path"])
            path = toolchain / row["path"]
            got = bind_file(path, (row["bytes"], row["sha256"]))
            require(got["permissions"] == row["permissions"], "Standard input permissions changed")
            observed_runtime.append({"path": str(path), **got})
        require(len({row["path"] for row in observed_runtime}) == 1471,
                "Duplicate standard input")
        for path in (lean, checker, toolchain / "lib/lean/libleanshared.so",
                     toolchain / "lib/lean/libleanshared_1.so", toolchain / "lib/lean/libInit_shared.so"):
            observed_runtime.append({"path": str(path), **fingerprint(path)})
        atomic_json(self.evidence / "RUNTIME_BINDINGS.json", {
            "toolchain": "leanprover/lean4:v4.19.0", "checker_source_commit": CHECKER_REF,
            "checker_build_status": "PASS_OFFICIAL_SOURCE_BUILD",
            "historical_checker_binary_equality_required": False,
            "records": observed_runtime})
        self.report["runtime_inputs"] = len(observed_runtime)
        self.report["checker_object"] = fingerprint(checker)
        self.runtime_records = observed_runtime
        common = [str(lean), "-j1", "-s65536", "-DElab.async=false"]
        strict = [*common, "-DwarningAsError=true", "-DautoImplicit=false"]
        native_paths = [lean, checker, toolchain / "lib/lean/libleanshared.so",
                        toolchain / "lib/lean/libleanshared_1.so",
                        toolchain / "lib/lean/libInit_shared.so"]
        verified_paths = []
        for index, spec in enumerate(TARGETS):
            module = spec["module"]
            component = self.report["modules"][index]
            component["status"] = "RUNNING"
            component["stage_offset"] = len(self.report["stages"])
            target = objects / module_path(module, ".olean")
            base = f"{index + 1:02d}_" + module
            protected = [*self.source_paths, *self.provider_paths, *native_paths, *verified_paths]
            self.save()
            try:
                self.stage(base + "_compile", "leaf", "compile",
                           [*strict, "-o", str(target), module + ".lean"],
                           source_root, env, spec["source_queries"], protected)
                require(target.is_file() and not target.is_symlink(),
                        "New target compilation produced no regular object")
                pin = fingerprint(target)
                component["compiled_object"] = pin
                self.stage(base + "_default_same_object_replay", "leaf", "default_replay",
                           [str(checker), module], source_root, env,
                           protected=[*protected, target])
                require(fingerprint(target) == pin, "New object changed after default replay")
                self.stage(base + "_full_literal_audit", "leaf", "full_literal_audit",
                           [*strict, module + "Audit.lean"], source_root, env,
                           spec["audit_queries"], [*protected, target])
                require(fingerprint(target) == pin, "New object changed after full literal audit")
                component["status"] = "THREEPASS_PENDING_FINAL_INPUT_BINDINGS"
                component["source_query_outputs"] = len(spec["source_queries"])
                component["audit_query_outputs"] = len(spec["audit_queries"])
                self.report["component_verified_prefix"].append(module)
                verified_paths.append(target)
                exact_write(self.evidence / "objects" / module_path(module, ".olean"),
                            target.read_bytes(), pin["permissions"])
                self.save()
            except BaseException as error:
                component["status"] = "FAILED_PARTIAL_COMPONENT_NOT_ACCEPTED"
                component["failure_type"], component["failure"] = type(error).__name__, str(error)
                self.save()
                raise
        self.report["status"] = "BOTH_REMAINING_COMPONENTS_VERIFIED_PENDING_FINAL_BINDINGS"
        self.save()

    def finalize(self):
        integrity_errors = []
        try:
            if self.runtime_records:
                for row in self.runtime_records:
                    got = fingerprint(Path(row["path"]))
                    if got != {key: row[key] for key in ("bytes", "sha256", "permissions")}:
                        integrity_errors.append("runtime_changed:" + row["path"])
                self.report["runtime_inputs_unchanged"] = not integrity_errors
            else:
                self.report["runtime_inputs_unchanged"] = None
            for row in self.report["restored_accepted_objects"]:
                got = fingerprint(Path(row["object_path"]))
                if got != {key: row[key] for key in ("bytes", "sha256", "permissions")}:
                    integrity_errors.append("provider_changed:" + row["module"])
            for spec in TARGETS:
                for kind, suffix in (("source", ".lean"), ("audit", "Audit.lean")):
                    got = bind_file(self.work / "source" / (spec["module"] + suffix),
                                    tuple(spec[kind + "_pin"]))
                    if got["permissions"] != 0o444:
                        integrity_errors.append("source_mode_changed:" + spec["module"] + suffix)
            generated = []
            for spec in TARGETS:
                module = spec["module"]
                source = self.work / "objects" / module_path(module, ".olean")
                if source.exists():
                    target = self.evidence / "objects" / module_path(module, ".olean")
                    pin = fingerprint(source)
                    if target.exists():
                        if fingerprint(target) != pin:
                            integrity_errors.append("archived_new_object_changed:" + module)
                    else:
                        exact_write(target, source.read_bytes(), pin["permissions"])
                    generated.append({"module": module, "path": str(target.relative_to(self.evidence)),
                                      **fingerprint(target)})
            self.report["generated_objects_preserved"] = generated
        except BaseException as error:
            integrity_errors.append(type(error).__name__ + ":" + str(error))
        self.report["final_input_integrity_errors"] = integrity_errors
        prefix = self.report["component_verified_prefix"]
        final_ok = (not integrity_errors and self.report["runtime_inputs_unchanged"] is True and
                    len(self.report["restored_accepted_objects"]) == 49)
        self.report["accepted_modules"] = list(prefix) if final_ok else []
        admitted = set(self.report["accepted_modules"])
        for component in self.report["modules"]:
            component["accepted"] = component["module"] in admitted
            if component["accepted"]:
                component["status"] = "PASS_COMPILE_DEFAULT_REPLAY_FULL_LITERAL_AUDIT"
            elif component["module"] in prefix:
                component["status"] = "THREEPASS_REJECTED_FINAL_INPUT_BINDINGS"
        for record in self.report.get("generated_objects_preserved", []):
            record["component_accepted"] = record["module"] in admitted
        self.report["status"] = ("PASS_BOTH_REMAINING_COMPONENTS" if len(admitted) == 2 else
                                 "FAILED_PARTIAL_" + str(len(admitted)) + "_ADMITTED")
        self.report["canonical_pool_admission"] = False
        self.report["terminal_observed_unix_ns"] = time.time_ns()
        self.save()
        return len(admitted) == 2

def validate_activation(activation, script_path):
    require(activation["enabled"] is True and activation["status"] ==
            "ROOT_APPROVED_POSITIVE_FOUR_NAMED_EQUALITY_ACCEPTED_OBJECTS_ONLY", "Activation is disabled")
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "Wrong repository")
    require(os.environ.get("GITHUB_REF_NAME") == BRANCH == activation["expected_branch"],
            "Wrong existing custody branch")
    require(os.environ.get("GITHUB_EVENT_NAME") == "push", "Only the reviewed push route is allowed")
    require(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Automatic reruns are not authorized")
    require(re.fullmatch(r"[0-9a-f]{40}", os.environ["GITHUB_SHA"]), "No actual commit identity")
    require(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]{7,100}", activation["activation_id"]),
            "Invalid unique activation identifier")
    require(re.fullmatch(r"[0-9a-f]{40}", activation["approved_preparation_commit"]),
            "Missing already-existing reviewed preparation commit")
    require(activation["approved_runner_sha256"] == fingerprint(script_path)["sha256"],
            "Current runner is not the approved runner")
    require(activation["target_order"] == [row["module"] for row in TARGETS] and
            activation["maximum_new_targets"] == 2, "Broadened native scope")
    require(activation["physical_custody_sha256"] == PHYSICAL_CUSTODY[1] and
            activation["standard_pins_sha256"] == STANDARD_PINS[1],
            "Wrong accepted-provider or runtime pins")
    require(activation["limits"] == LIMITS and activation["runner_budget_seconds"] == 750,
            "Resource envelope differs from approved proposal")
    require(activation["provider_restoration"] == {
        "mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": 49,
        "provider_compile_count": 0, "provider_replay_count": 0,
        "new_provider_mathematical_credit": 0}, "Provider rebuilding or replay was requested")
    for key in ("closed_manifest_pin", "current_control_review_pin"):
        pin = activation[key]
        require(isinstance(pin, list) and len(pin) == 2 and
                isinstance(pin[0], int) and not isinstance(pin[0], bool) and 0 < pin[0] <= 2 * CHUNK and
                isinstance(pin[1], str) and re.fullmatch(r"[0-9a-f]{64}", pin[1]),
                "Missing complete current closure or control-review binding")
    task = activation["task"]
    require(isinstance(task, dict) and isinstance(task.get("taskId"), str) and
            bool(task["taskId"].strip()) and isinstance(activation.get("approved_task_id"), str) and
            bool(activation["approved_task_id"].strip()), "Missing actual nonempty task identity")
    require(task["owner"] == "bowen" and task["agentNumber"] == 516 and
            isinstance(task["fence"], int) and not isinstance(task["fence"], bool) and task["fence"] >= 1 and
            task["taskId"] == activation["approved_task_id"] and task["status"] == "active" and
            task["resultEventId"] is None, "Wrong current Root claim")
    require(isinstance(task["expiresAt"], int) and int(time.time() * 1000) < task["expiresAt"],
            "Current Root lease has expired")
    dedup = activation["deduplication"]
    require(dedup["worker639_checked"] is True and
            dedup["no_other_selected_target_launch_active"] is True and
            dedup["no_observed_selected_target_acceptance"] is True and
            dedup["old70705_unknown_not_reinterpreted"] is True,
            "Current native ownership or interrupted history has not been preserved")
    prior = activation["prior_accounting"]
    require(isinstance(prior, dict) and prior["prior_consumed_seconds"] is None and
            prior["all_column50_seconds"] is None and
            prior["old70705_status"] == "INTERRUPTED_UNKNOWN" and
            prior["unknown_historical_remainder"] == "UNQUANTIFIED",
            "Historical unknown cost was replaced by an exact total")
    known = prior["all_column50_known_lower_bound_seconds"]
    require(isinstance(known, str) and re.fullmatch(r"[0-9]+(?:\.[0-9]+)?", known) and
            Decimal(known).is_finite(), "Missing current known lower bound")
    require(isinstance(prior.get("historical_evidence"), list) and prior["historical_evidence"],
            "Missing retained historical receipt locators")

def emit_leaf_failure_excerpt(report, evidence):
    """Best-effort Actions visibility only; original full logs remain mandatory."""
    try:
        statuses = {"FAILED_ACTUAL_STAGE", "FAILED_QUERY_VALIDATION",
                    "FAILED_SUBPROCESS_EXCEPTION"}
        for row in report.get("stages", []):
            label, status = row.get("label"), row.get("status")
            if row.get("role") != "leaf" or status not in statuses:
                continue
            if not isinstance(label, str) or not re.fullmatch(r"[A-Za-z0-9_.-]{1,200}", label):
                continue
            code = row.get("returncode")
            if not isinstance(code, int) or isinstance(code, bool):
                code = None
            ns = row.get("stage_elapsed_ns")
            if not isinstance(ns, int) or isinstance(ns, bool) or ns < 0:
                ns = None
            charge = row.get("stage_elapsed_seconds")
            if not isinstance(charge, str) or not re.fullmatch(r"[0-9]+(?:\.[0-9]+)?", charge):
                charge = None
            log = evidence / "logs" / (label + ".log")
            try:
                with log.open("rb") as stream:
                    raw = stream.read(16 * 1024)
                text = raw.decode("utf-8", errors="replace")
            except OSError:
                raw, text = b"", "[LEAF_LOG_UNAVAILABLE]"
            safe_lines = []
            for line in text.splitlines():
                if re.search(r"(?i)(authorization|bearer|BEGIN .*PRIVATE KEY|"
                             r"(?:password|passwd|credentials?|secret|token|cookie|"
                             r"access[_ -]?key|private[_ -]?key)\s*[:=]|"
                             r"gh[pousr]_[A-Za-z0-9]|github_pat_|AKIA[0-9A-Z]{16})", line):
                    safe_lines.append("[REDACTED_SENSITIVE_LINE]")
                else:
                    safe_lines.append(re.sub(r"(?i)[a-z][a-z0-9+.-]*://\S+",
                                             "[REDACTED_URL]", line))
            safe_text = "\n".join(safe_lines)
            total = row.get("log", {}).get("bytes")
            if not isinstance(total, int) or isinstance(total, bool) or total < 0:
                total = None
            summary = {"status": status, "label": label, "returncode": code,
                       "charge_scope": "closed_leaf_stage",
                       "stage_elapsed_ns": ns, "stage_elapsed_seconds": charge,
                       "source_log_bytes_read": len(raw), "source_log_bytes_total": total}
            def rendered(count):
                item = {**summary, "log_excerpt": safe_text[:count],
                        "excerpt_truncated": count < len(safe_text) or
                        (total is not None and total > len(raw))}
                return "P196_LEAF_FAILURE " + json.dumps(
                    item, ensure_ascii=True, sort_keys=True).replace("::", "\\u003a\\u003a")
            low, high = 0, len(safe_text)
            while low < high:
                middle = (low + high + 1) // 2
                if len(rendered(middle).encode("ascii")) + 1 <= 16 * 1024:
                    low = middle
                else:
                    high = middle - 1
            message = rendered(low)
            if len(message.encode("ascii")) + 1 <= 16 * 1024:
                print(message, flush=True)
            return
    except Exception:
        # Visibility cannot change gate results, cleanup, original logs or admission.
        return

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, required=True)
    args = parser.parse_args()
    root = args.root.resolve(strict=True)
    evidence = root / "evidence"
    run = None
    try:
        activation_raw = (evidence / "control/ACTIVATION.json").read_bytes()
        bootstrap_raw = (evidence / "control/BOOTSTRAP.json").read_bytes()
        activation, bootstrap = unique_json(activation_raw), unique_json(bootstrap_raw)
        validate_activation(activation, Path(__file__).resolve())
        closure_raw = (evidence / "control/CLOSED_ACCEPTED_OBJECT_MANIFEST.json").read_bytes()
        custody_raw = (evidence / "control/ACCEPTED_OBJECT_IDENTITIES_49.json").read_bytes()
        review_raw = (evidence / "control/CURRENT_CONTROL_REVIEW.json").read_bytes()
        bind_raw(closure_raw, tuple(activation["closed_manifest_pin"]), "Closed accepted-object manifest")
        bind_raw(custody_raw, PHYSICAL_CUSTODY, "Exact original48 plus verified native200 accepted object identities")
        require(git_blob_sha1(custody_raw) == PHYSICAL_CUSTODY_GIT, "Physical custody Git pin changed")
        bind_raw(review_raw, tuple(activation["current_control_review_pin"]), "Current genuine control review")
        closure, custody = unique_json(closure_raw), unique_json(custody_raw)
        validate_closed_manifest(closure, custody)
        exact_write(evidence / "control/ACTIVATION_CONSUMED.json",
                    (json.dumps({"activation_id": activation["activation_id"],
                                 "actual_commit": os.environ["GITHUB_SHA"],
                                 "run_id": os.environ["GITHUB_RUN_ID"],
                                 "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
                                 "consumed_unix_ns": time.time_ns(),
                                 "activation_sha256": sha_bytes(activation_raw)},
                                indent=2) + "\n").encode())
        run = Run(root, activation, bootstrap, closure, custody)
        def interrupted(signum, _frame):
            if run.active_pid is not None:
                run.stop_group(run.active_pid, signal.SIGKILL)
            raise StoppedBySignal("Parent received signal " + str(signum))
        signal.signal(signal.SIGTERM, interrupted)
        signal.signal(signal.SIGINT, interrupted)
        run.execute()
    except BaseException as error:
        failure = {"status": "FAILED_ATTEMPT_PREFIX_REQUIRES_FINAL_BINDINGS",
                   "error_type": type(error).__name__, "error": str(error),
                   "traceback": traceback.format_exc(), "observed_unix_ns": time.time_ns()}
        atomic_json(evidence / "FAILURE.json", failure)
        if run is not None:
            run.report["failure"] = failure
            run.save()
        else:
            failure["status"] = "FAILED_PREACTIVATION_NO_NATIVE"
            atomic_json(evidence / "PREACTIVATION_FAILURE.json", failure)
        raise
    finally:
        if run is not None:
            emit_leaf_failure_excerpt(run.report, evidence)
            complete = run.finalize()
            if not complete and "failure" not in run.report:
                raise VerificationError("Final input binding rejected complete component admission")

if __name__ == "__main__":
    main()
