#!/usr/bin/env python3
"""Adapt exact Manager365 original evidence; never execute Lean or providers.
Missing canonical inputs fail closed. A prepared extension is not adoption:
the unchanged composition validator must accept the authentic ordered chain.
"""
from __future__ import annotations
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import sys

FIXED = {
    "authorities": ("AUTHORITIES19_AND_GATES21.json", "52a02e24493aef3e91e8440a2fa7a0b21bae5f73", "9e8d95ea377ed313cb5f6d7e6cf2d8a4b0d08feeb03f8b06398a883fe7865653"),
    "reports": ("ORIGINAL_REPORTS_AND_LOGS.json", "8a61cad2f076c655a5ba1bce80f2355f633e2999", "d25ddb66ce8823d34bb76060977defae17ac86d1af6edc1332378abd931bd75b"),
    "bindings": ("FULL41_393_BINDINGS.json", "1a1148ff78fad6edfcf2b626079348f93423db9e", "a80c831d972355342493fabca71a97d128f3fbd95e01d73631e9e50f8f309f80"),
    "fragment": ("Direct196NongrowthCarryCores.json", "ad4b62207d6641db01275040ba4e8cd506f3a900", "1a95efdc6ecce508720055ef2215da08da2e9f102a50fe8aac3a77dc32cd8ab2"),
}
VALIDATOR = {"git_blob": "6721bb70970a3eebf0bf39855e12a4f2e7be3b80",
             "sha256": "e0f772d7d7ece8a73b8db756004f6856d0aa0724104aeaf13c937ddc1cd00dea"}
VERIFY_SHA256 = "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
SUPPORT = {"lean_source.py": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"}
TOOLCHAIN = "leanprover/lean4:v4.19.0"
COMPILER_VERSION = "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)"
FOUNDATION = "P196.Foundations.LychrelDigitSums"
PROJECT = "Direct196NongrowthCarryCores"
ALLOWED = {"Classical.choice", "Quot.sound", "propext"}
AX = re.compile(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", re.M)


class AdapterError(ValueError):
    def __init__(self, field, condition, missing_value=None):
        super().__init__(condition)
        self.field, self.condition, self.missing_value = field, condition, missing_value

    def as_dict(self):
        return {"field": self.field, "validator_condition": self.condition,
                "required_authoritative_value": self.missing_value}


def require(ok, field, condition, missing_value=None):
    if not ok:
        raise AdapterError(field, condition, missing_value)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def identity(data):
    return {"git_blob": blob(data), "sha256": sha(data), "bytes": len(data)}


def check_identity(data, expected, field):
    got = identity(data)
    for key in ("git_blob", "sha256", "bytes"):
        if key in expected:
            require(got[key] == expected[key], field + "/" + key, "Exact original byte identity mismatch")
    return got


def pointer(value, path):
    if not path:
        return value
    require(path.startswith("/"), path, "JSON pointer must be absolute or empty")
    for key in path[1:].split("/"):
        key = key.replace("~1", "/").replace("~0", "~")
        value = value[int(key)] if isinstance(value, list) else value[key]
    return value


def read_bound(base, descriptor, field):
    require(isinstance(descriptor, dict) and "path" in descriptor and "identity" in descriptor,
            field, "Missing pinned input descriptor", {"path": "owner-supplied file", "identity": "full byte identity"})
    require(isinstance(descriptor["identity"], dict)
            and {"git_blob", "sha256", "bytes"} <= set(descriptor["identity"]),
            field, "Context inputs require all three exact byte-identity fields")
    path = Path(descriptor["path"])
    if not path.is_absolute():
        path = Path(base) / path
    require(path.is_file(), field, "Required immutable input file is missing", str(path))
    raw = path.read_bytes()
    check_identity(raw, descriptor["identity"], field)
    return json.loads(raw), raw


def originals(evidence_dir):
    inputs = {}
    for role, (name, git_sha, sha256) in FIXED.items():
        path = Path(evidence_dir) / name
        require(path.is_file(), role, "Missing fixed original input", {"file": name, "git_blob": git_sha})
        raw = path.read_bytes()
        check_identity(raw, {"git_blob": git_sha, "sha256": sha256}, role)
        inputs[role] = json.loads(raw)
    authority, carrier, bindings, fragment = (inputs[k] for k in ("authorities", "reports", "bindings", "fragment"))
    require(len(authority["targets"]) == 7 and len(authority["providers"]) == 12,
            "authorities", "Fixed seven-target/twelve-provider boundary changed")
    members = {}
    for member in carrier["members"]:
        raw = member["body"].encode("utf-8")
        check_identity(raw, member["identity"], "reports/members")
        key = member["identity"]["git_blob"]
        require(key not in members, "reports/members", "Duplicate original member")
        members[key] = member
    require(len(members) == 69, "reports/members", "Original 69-member carrier changed")
    require(bindings["declarations"] == 41 and bindings["explicit_arguments"] == 393,
            "bindings", "Full 41-declaration/393-argument contract changed")
    by_module = {x["module"]: x for x in bindings["modules"]}
    nodes = {x["module"]: x for x in authority["providers"] + authority["targets"]}
    require(len(nodes) == 19, "authorities", "Nineteen-node closure changed")
    got, receipts = {}, []
    for target in authority["targets"]:
        module = target["module"]
        for kind, gate in target["gates"].items():
            member = members[gate["record"]["git_blob"]]
            check_identity(member["body"].encode(), gate["record"], module + "/" + kind)
            value = pointer(json.loads(member["body"]), gate["json_pointer"])
            require(value["status"] == gate["status"] and value.get("returncode", value.get("exit_code")) == 0,
                    module + "/" + kind, "Original gate status/exit differs")
            log = members[gate["original_log"]["git_blob"]]
            check_identity(log["body"].encode(), gate["original_log"], module + "/" + kind + "/log")
            require(value["log_identity"]["sha256"] == log["identity"]["sha256"],
                    module + "/" + kind + "/log", "Original stream/receipt join changed")
            receipts.append({"module": module, "gate": kind, "record": gate["record"],
                             "json_pointer": gate["json_pointer"], "literal_status": value["status"],
                             "returncode": 0, "log": log["identity"]})
        audit = members[target["gates"]["audit"]["original_log"]["git_blob"]]["body"]
        audit = re.sub(r"\n\s+", " ", audit)
        rows = [(m.group(1), [a.strip() for a in (m.group(2) or "").split(",") if a.strip()])
                for m in AX.finditer(audit)]
        expected = [x["endpoint"] for x in by_module[module]["bindings"]]
        require([x[0] for x in rows] == expected, module + "/endpoint_audits",
                "Exact ordered original imported-audit declarations differ")
        for name, axioms in rows:
            require(name not in got and set(axioms) <= ALLOWED, name, "Duplicate or forbidden original axiom report")
            got[name] = axioms
    project = fragment[PROJECT]
    require(set(got) == set(project["endpoints"]) and len(got) == 41,
            "endpoint_audits", "Registry/full-original-audit contract mismatch")
    selected = sorted(set(nodes) - {FOUNDATION})
    require(len(selected) == 18, "requested_build_modules", "Fixed candidate must add exactly 18 active modules")
    return {"nodes": nodes, "selected": selected, "project": project, "members": members,
            "receipts": receipts, "audits": {PROJECT: {"requested": project["endpoints"], "observed_axioms": got}},
            "bindings": bindings, "authority": authority}


def context_diagnostics(original, context):
    out = []
    def missing(field, condition, value):
        out.append({"field": field, "validator_condition": condition, "required_authoritative_value": value})
    if not context.get("prospective_integration_base"):
        missing("prospective_integration_base", "Preserve current-main integration parent independently of changed-mode evidence base",
                "Root-selected commit/tree capture; a native registry is not a full-baseline report")
    if not context.get("previous_report"):
        missing("base/previous_report", "context_binding(previous, base, snap, known_projects)",
                "Exact last canonical report and authentic ordered full-baseline/extension chain")
    if not context.get("rules_report"):
        missing("phases.rules", 'all(p.get("status") == "passed" and not p.get("errors") for p in phases.values())',
                "Actual current rules-only report from pinned tools/verify.py; no Lean/replay/audit phases")
    if not context.get("snapshot_binding"):
        missing("source_modules_sha256/input_git_blob_sha1",
                'current["source_modules_sha256"] == snap["source_modules_sha256"]',
                "Complete integrated-checkout snapshot bound to an exact commit/tree and all active inputs")
        missing("source_tree_sha256", 'source_fingerprint(report) == report["source_tree_sha256"]',
                "SHA256 of Python json.dumps({modules: complete source map, registry: complete registry digest, toolchain}, sort_keys=True)")
    materials = context.get("key_material", {})
    absent = [m for m in original["selected"] if m not in materials]
    if absent:
        missing("phases.kernel_replay.accepted_module_keys",
                "set(keys) == set(selected) and all(re.fullmatch(r'[0-9a-f]{64}', value) for value in keys.values())",
                {"modules": absent, "formula": "SHA256(UTF8(toolchain) || original object bytes || optional original trace bytes)",
                 "alternative": "Authentic stored key bound to exact source/object/toolchain/trace",
                 "trace_warning": "An omitted trace field is not evidence of original trace absence."})
    return out


def accepted_key(material, node, base):
    """Read original key material; never execute or regenerate an object/trace."""
    mode = material.get("mode")
    binding, _ = read_bound(base, material.get("binding"), node["module"] + "/original_key_binding")
    require(binding.get("module") == node["module"] and binding.get("source_sha256") == node["source"]["sha256"]
            and binding.get("object_sha256") == node["object"]["sha256"] and binding.get("toolchain") == TOOLCHAIN,
            node["module"] + "/key_binding", "Original source/object/toolchain key binding differs")
    require("trace_sha256" in binding, node["module"] + "/trace_sha256",
            "Original trace presence/absence is unresolved", "Authentic trace digest or explicit original absence evidence")
    trace_digest = binding["trace_sha256"]
    require((trace_digest is None and binding.get("trace_absence_explicitly_documented") is True)
            or (isinstance(trace_digest, str) and re.fullmatch(r"[0-9a-f]{64}", trace_digest)),
            node["module"] + "/trace_sha256", "Original trace digest or explicit absence is not bound")
    if mode == "original_stored_key":
        key = binding.get("replay_key")
        require(isinstance(key, str) and re.fullmatch(r"[0-9a-f]{64}", key),
                node["module"] + "/replay_key", "Missing authentic stored original key")
        require(binding.get("replay_key_formula") == "SHA256(UTF8(toolchain) || object_bytes || trace_bytes)",
                node["module"] + "/replay_key_formula", "Original key uses an unqualified formula")
        return key
    require(mode == "original_bytes", node["module"] + "/key_material", "Unsupported original key-material mode")
    object_path = Path(material["object_path"])
    if not object_path.is_absolute():
        object_path = Path(base) / object_path
    size = object_path.stat().st_size
    object_sha, object_git, key = hashlib.sha256(), hashlib.sha1(), hashlib.sha256(TOOLCHAIN.encode())
    object_git.update(b"blob " + str(size).encode() + b"\0")
    with object_path.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            object_sha.update(block); object_git.update(block); key.update(block)
    require(size == node["object"]["bytes"] and object_sha.hexdigest() == node["object"]["sha256"]
            and object_git.hexdigest() == node["object"]["git_blob"],
            node["module"] + "/object", "Original object bytes differ from the admitted object")
    if binding["trace_sha256"] is None:
        require(binding.get("trace_absence_explicitly_documented") is True and not material.get("trace_path"),
                node["module"] + "/trace", "Absent original trace is not explicitly qualified")
    else:
        trace_path = Path(material["trace_path"])
        if not trace_path.is_absolute():
            trace_path = Path(base) / trace_path
        trace_sha = hashlib.sha256()
        with trace_path.open("rb") as stream:
            for block in iter(lambda: stream.read(1 << 20), b""):
                trace_sha.update(block); key.update(block)
        require(trace_sha.hexdigest() == binding["trace_sha256"], node["module"] + "/trace",
                "Original trace bytes differ")
    return key.hexdigest()


def prepare(original, context, context_base, root):
    diagnostics = context_diagnostics(original, context)
    if diagnostics:
        return None, diagnostics
    prospective = context["prospective_integration_base"]
    require(isinstance(prospective, dict)
            and all(re.fullmatch(r"[0-9a-f]{40}", prospective.get(k, "")) for k in ("commit", "tree")),
            "prospective_integration_base", "Exact owner-selected commit/tree are required")
    validator_path = Path(root) / "tools/check_composed_evidence.py"
    check_identity(validator_path.read_bytes(), VALIDATOR, "validator")
    spec = importlib.util.spec_from_file_location("_p196_existing_composition_validator", validator_path)
    canonical = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(canonical)
    previous, previous_raw = read_bound(context_base, context["previous_report"], "previous_report")
    canonical.validate_phases(previous, "exact previous canonical report")
    rules, rules_raw = read_bound(context_base, context["rules_report"], "rules_report")
    snap = canonical.snapshot(root)
    snapshot_binding, _ = read_bound(context_base, context["snapshot_binding"], "snapshot_binding")
    require(snapshot_binding.get("input_git_blob_sha1") == snap["input_git_blob_sha1"],
            "input_git_blob_sha1", "Complete input manifest differs from the integrated checkout")
    require(re.fullmatch(r"[0-9a-f]{40}", snapshot_binding.get("source_commit", "")),
            "source_commit", "Missing owner-authenticated integrated commit")
    require(rules.get("mode") == "rules-only" and rules.get("status") == "passed"
            and not rules.get("errors") and rules.get("phases", {}).get("rules", {}).get("status") == "passed"
            and not rules["phases"]["rules"].get("errors"),
            "phases.rules", "The supplied current whole-tree rules gate has not passed")
    require(set(rules["phases"]) == {"rules", "build", "kernel_replay", "axioms"}
            and all(rules["phases"][p]["status"] == "not-run" for p in ("build", "kernel_replay", "axioms")),
            "rules_report", "Required rules-only gate must not run Lean, replay, or imported audits")
    require(rules.get("source_commit") == snapshot_binding["source_commit"]
            and rules.get("source_modules_sha256") == snap["source_modules_sha256"],
            "rules_report/source_modules_sha256", "Rules report does not bind the exact current source universe")
    require(snap["toolchain"] == rules["toolchain"] == previous["toolchain"] == TOOLCHAIN,
            "toolchain", "Exact original/canonical toolchain differs")
    require(previous["compiler_version"] == COMPILER_VERSION, "compiler_version",
            "Canonical compiler version differs from original version records", COMPILER_VERSION)
    require(previous["verification_script_sha256"] == rules["verification_script_sha256"] == VERIFY_SHA256
            and sha((Path(root) / "tools/verify.py").read_bytes()) == VERIFY_SHA256,
            "verification_script_sha256", "Canonical verifier contract identity differs")
    require(previous["verification_support_sha256"] == rules["verification_support_sha256"] == SUPPORT,
            "verification_support_sha256", "Canonical support identity differs")
    for name, digest in SUPPORT.items():
        require(sha((Path(root) / "tools" / name).read_bytes()) == digest,
                "verification_support_sha256/" + name, "Current support source differs")
    registry = snap["registry"]
    require(set(registry["allowed_axioms"]) == ALLOWED and registry["projects"].get(PROJECT) == original["project"],
            "registry", "Current fixed7 registry contract or axiom policy differs")
    prior_sources, sources = previous["source_modules_sha256"], snap["source_modules_sha256"]
    require(set(sources) - set(prior_sources) == set(original["selected"])
            and all(sources.get(m) == digest for m, digest in prior_sources.items()),
            "source_modules_sha256", "New current module universe is not the fixed18 additive cohort")
    for module, node in original["nodes"].items():
        require(sources.get(module) == node["source"]["sha256"], module + "/source", "Exact original source differs")
    registry_digest = sha(json.dumps(registry, sort_keys=True).encode())
    require(rules["registry_sha256"] == registry_digest,
            "registry_sha256", "Rules gate does not bind the complete current registry")
    require(rules["source_tree_sha256"] == canonical.source_fingerprint(rules),
            "source_tree_sha256", "Rules report fingerprint is internally inconsistent")
    keys = {m: accepted_key(context["key_material"][m], dict(original["nodes"][m], module=m), context_base)
            for m in original["selected"]}
    report = {
        "schema": 1, "status": "passed", "errors": [], "mode": "changed",
        "base": previous["source_commit"], "source_commit": snapshot_binding["source_commit"],
        "toolchain": TOOLCHAIN, "compiler_version": COMPILER_VERSION,
        "verification_script_sha256": VERIFY_SHA256, "verification_support_sha256": SUPPORT,
        "source_modules_sha256": sources, "registry_sha256": registry_digest,
        "registered_projects": len(registry["projects"]),
        "registered_endpoint_entries": sum(len(p["endpoints"]) for p in registry["projects"].values()),
        "allowed_axioms": sorted(ALLOWED), "requested_build_modules": original["selected"],
        "requested_audit_projects": [PROJECT], "endpoint_audits": original["audits"],
        "phases": {
            "rules": rules["phases"]["rules"],
            "build": {"status": "passed", "returncode": 0, "selected_module_count": 18,
                      "method": "exact-original-strict-compile-receipts"},
            "kernel_replay": {"status": "passed", "module_count": 18, "accepted_unchanged_count": 18,
                              "requested_replay_count": 0, "incomplete_count": 0, "errors": [],
                              "accepted_module_keys": keys, "method": "exact-original-same-object-replay-reuse"},
            "axioms": {"status": "passed", "endpoint_entries_checked": 41, "errors": [],
                       "method": "exact-original-imported-full-type-and-axiom-audits"},
        },
        "producer": {
            "kind": "reviewed-original-evidence-schema-adapter",
            "canonical_verifier_script_executed_for_build_replay_audits": False,
            "original_target_gates": original["receipts"],
            "prior_provider_authorities": original["authority"]["providers"],
            "original_authorities": FIXED["authorities"][1],
            "original_reports": FIXED["reports"][1], "full41_393": FIXED["bindings"][1],
            "rules_report_identity": identity(rules_raw), "previous_report_identity": identity(previous_raw),
            "prospective_integration_base": context["prospective_integration_base"],
            "source_provider_compiler_invocations_by_adapter": 0,
            "native1073_registry_is_not_the_canonical_full_baseline": True,
            "canonical_adoption": False,
        },
    }
    report["source_tree_sha256"] = canonical.source_fingerprint(report)
    canonical.validate_phases(report, "original-evidence adapter candidate")
    return report, []


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence-dir", type=Path, required=True)
    parser.add_argument("--context", type=Path)
    parser.add_argument("--root", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--candidate-report", type=Path)
    args = parser.parse_args(argv)
    result = {"schema": "P196_MANAGER365_SCHEMA_ADAPTER_RESULT_V1",
              "canonical_adoption": False, "source_provider_compiler_invocations": 0}
    try:
        original = originals(args.evidence_dir)
        context = json.loads(args.context.read_bytes()) if args.context else {}
        diagnostics = context_diagnostics(original, context)
        report = None
        if not diagnostics:
            require(args.root is not None, "root", "Missing actual integrated repository checkout")
            report, diagnostics = prepare(original, context, args.context.parent, args.root)
        result.update({"status": "BLOCKED_EXACT_REQUIRED_FIELDS" if diagnostics else "CANDIDATE_PREPARED_CANONICAL_COMPOSITION_PENDING",
                       "diagnostics": diagnostics, "original_target_gates": original["receipts"],
                       "endpoint_audits": original["audits"], "selected_candidate_modules": original["selected"],
                       "unmodified_original_records": True})
        if report is not None:
            require(args.candidate_report is not None, "candidate_report", "Explicit candidate output path required")
            require(not args.candidate_report.exists(), "candidate_report", "Refuse to overwrite existing report")
            args.candidate_report.parent.mkdir(parents=True, exist_ok=True)
            raw = (json.dumps(report, indent=2, sort_keys=True) + "\n").encode()
            args.candidate_report.write_bytes(raw)
            result["candidate_report"] = {"path": str(args.candidate_report), **identity(raw)}
            result["next_gate"] = {
                "validator": VALIDATOR,
                "function": "validate_composition(root, authentic_full_baseline, ordered_original_extensions_plus_candidate, True)",
                "requires": "Root-selected authentic baseline and complete ordered extension list; no original receipt replacement",
                "executed_by_this_adapter": False,
            }
        code = 2 if diagnostics else 0
    except (AdapterError, OSError, KeyError, TypeError, ValueError, AttributeError) as error:
        result["status"] = "BLOCKED_EXACT_REQUIRED_FIELDS"
        result["diagnostics"] = [error.as_dict() if isinstance(error, AdapterError)
                                 else {"field": "input_schema", "validator_condition": str(error),
                                       "required_authoritative_value": "Correct exact pinned input, without modifying originals"}]
        code = 2
    require(not args.output.exists(), "output", "Refuse to overwrite existing output")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return code


if __name__ == "__main__":
    sys.exit(main())
