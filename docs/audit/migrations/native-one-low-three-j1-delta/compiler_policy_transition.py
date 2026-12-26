#!/usr/bin/env python3
"""Changed-mode admission for the unchanged explicit-j1 runtime preparer.

The complete FULL-only policy source is retained as compiler_policy_primitives.py.
Only its regular-file, empty-cache and fresh-replay primitives are reused here.
Its FULL authorization, source-count and command admission are not transferred.
"""
from pathlib import Path
import os

from compiler_policy_primitives import (
    parse, read_file, require, require_empty_cache, require_fresh_replay_start,
)


def authorize(binding_path, *, minimum_remaining_seconds=0):
    binding_path = Path(binding_path)
    control = Path(__file__).resolve().parent
    require(binding_path.resolve() == control / "binding.json",
            "Changed-mode runtime requires its exact controller binding")
    binding_pin, raw = read_file(binding_path, 2 * 1024 * 1024, True)
    require(binding_pin["sha256"] == os.environ.get("P196_BINDING_SHA256"),
            "Changed-mode binding differs from the actual workflow")
    binding = parse(raw)
    import native_delta_gate as delta
    delta.admission(control, binding, raw,
                    minimum_remaining_seconds=minimum_remaining_seconds)
    return binding, binding_pin, binding["authority"]

def runtime_preflight(root, binding_path, evidence, policy):
    root, evidence = Path(root).resolve(), Path(evidence).resolve()
    binding, binding_pin, auth_pin = authorize(binding_path)
    require(not evidence.is_relative_to(root)
            and evidence.is_relative_to(Path(os.environ["RUNNER_TEMP"]).resolve()),
            "Runtime evidence must remain external in RUNNER_TEMP")
    require(binding["runtime_contract"]["compiler_policy"] == policy,
            "Prepared compiler policy differs from the sealed contract")
    info, raw = read_file(evidence / "cache-source-check.json", 1024 * 1024, True)
    receipt = parse(raw)
    require(receipt.get("schema_version") == 1
            and receipt.get("action") == "fresh-empty-project-cache"
            and receipt.get("previous_marker") is None
            and receipt.get("native_verification") == "not-run"
            and receipt.get("main_updated") is False
            and receipt.get("compiler_policy") == policy
            and receipt.get("policy_binding") == binding_pin
            and receipt.get("root_policy_authorization") == auth_pin,
            "Actual fresh source/cache authorization did not pass")
    require_empty_cache(root)
    return {"status": "AUTHORIZED_FRESH_COMPILER_POLICY_RUNTIME_SETUP",
            "binding": binding_pin, "preflight": info, "root_authorization": auth_pin,
            "compiler_policy": policy, "inherited_replay_acceptance": False,
            "native_acceptance": False}


