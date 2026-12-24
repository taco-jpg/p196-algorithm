"""Bind the inherited 5/35 gate and four new 2/9 + 1/7 + 1/11 proofs.

This reader invokes no compiler, kernel checker, solver, or semantic controls.
A compile exit code alone never suffices: exact nonempty object bytes, a passed
same-object official replay, and fresh endpoint audit evidence are all required.
"""
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import types

PROJECT = "IncomingProfileClosureNormalization"
SCHEMA = "p196-incoming-profile-proof-pin-v1"
PROOF_DIRECTORY = "dfa196_search/incoming_profile_proof"
IDENTITY_FILE = "incoming_profile_gate_identity.json"
MODULE_PREFIX = "P196.FoldedDFAMonitor.NativeEncodingCompleteness."
ENDPOINT_PREFIX = "Agent104.DFASafety.NativeVendor."
ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
COMPILER_SHA = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_SHA = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
OLD_GUARD_SHA = "b47f8d2f9c165de9958e45b27947c5e4c1099198d254e5728e7c7e7577e33726"
ENCODER_SHA = "0407e5e0a8458385f7749b93b2d844f3f5a4b48c04dc663af56c40eb021c85c0"
ORIGINAL_ROWS_SHA = "f4f8e86f83b5dbd830b4776f8aa30a6d3738b88662aa48f621dc272c29dda990"
QUOTIENT_ROWS_SHA = "51dcfea1f013e4a60d84c58d892455e56612ab1c708feedcfe507bebca5a6ba4"
QUOTIENT_TABLE_SHA = "5e9c14b492a16b80a4c7d0986a521830fd4db3e810a9035dfaefc9bdb64aff86"
ACCEPTED_IMPORTS_SHA = "fbac0a62f72febacb3a81aad664be4f3d880ed52f1af044f81fbd96acc32fbcd"
NORMALIZATION_REPORT_SHA = "61bf934c1912eff582795ce34e77f713dce197f78cbfd8a6f54f37b6fca501a4"
QUOTIENT_REPORT_SHA = "2cca98927f5b6c1d8499e61e52d010cf6c20b092f17f285446c8e05351d1934d"
MEMORY_LIMIT = 8 * 1024**3
EMPTY_SHA = hashlib.sha256(b"").hexdigest()
OLD_PIN = json.loads("{\"status\":\"CANONICAL_PASS\",\"project\":\"NativeClosureFactoring\",\"source_commit\":\"2ad2c8b410ea7ea0a1948ad1230347da7089112c\",\"verification_script_sha256\":\"825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9\",\"source_sha256\":{\"P196.FoldedDFAMonitor.NativeEncodingCompleteness.FactoredNativeClosure\":\"3f8acff1b7fd3563f848f9f115cd2a24f38c2f24aae1adae0ef1b41ef65bbf02\",\"P196.FoldedDFAMonitor.NativeEncodingCompleteness.OutputFirstNativeClosure\":\"5d8e6d206d3e83e940aac68554bbbec296c364e2a4678830f6c301483c318687\",\"P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeClosureFactorTable\":\"dbba2da966570b085b4e029a71e1caf5daf5d0eb7f2154ee31702e69ba1bbea7\",\"P196.FoldedDFAMonitor.NativeEncodingCompleteness.SourceUnionNativeClosure\":\"e747447613ea7e16d10c2dfd61c489e4c27d4bfd90792613be2e90a6b2bcb3bd\",\"P196.FoldedDFAMonitor.NativeEncodingCompleteness.SourceUnionFactorTable\":\"45a63dedaeef0b10efb62cf6df505cafbe16724845e014261612f8b425c1cf1d\"},\"encoder_sha256\":\"6ef2e1453d4e4bbc6eb651d506782861c9e46bbe0017608ec832cc17f47b8ea9\",\"primary_report\":{\"path\":\"dfa196_search/source_union_lean_gate.json\",\"bytes\":808526,\"sha256\":\"ebf278d043ec46d3600922adecdcb6023be58ec4f66afeb1f6da14a63ba1d7ea\"},\"semantic_audit\":{\"path\":\"dfa196_search/source_union_semantic_logged_summary.json\",\"bytes\":775,\"sha256\":\"b6c1e988391e37daa83e06d211501bab28cf09185f459c2cfa6cc7a0a490d9e2\",\"kind\":\"EXACT_JSON_LINE_FROM_PASSED_JOB_LOG\",\"run_id\":51621386073,\"job_id\":159557820350}}")
SPECS = json.loads("[{\"short\":\"IncomingProfileNormalization\",\"space\":\"IncomingProfile\",\"source\":\"0df3323451cec78afd40bcc37fcf0eee78c0d3bd25d6f0548f7d0fafc9805eb8\",\"object\":\"6a9828ca8ce3f8f19a7fcc672a3a1b2d8f2cd7aeb88d5b7d204498b426d2ee57\",\"harness\":\"792a1fe78f4a80ff0cf7abe1e7fa5c5d82713d4856f0191009d764e26ba7b0d6\",\"endpoints\":[\"direct_of_source_union\",\"source_union_of_direct\",\"meet_subset\",\"meet_uniform\",\"normalize_direct\",\"closed_uniform_witness\"]},{\"short\":\"IncomingProfileTable\",\"space\":\"IncomingProfile.Table\",\"source\":\"496281febf2dd3c097deab777301f94484470413650463ae4a813bed561573a7\",\"object\":\"0a182d9fb5230821eea2e9d38bff9e9bfc99ccee21865cbfb31ebf30aebafa50\",\"harness\":\"792a1fe78f4a80ff0cf7abe1e7fa5c5d82713d4856f0191009d764e26ba7b0d6\",\"endpoints\":[\"compatible\",\"representatives_exact\",\"representatives_count\"]},{\"short\":\"IncomingProfileQuotient\",\"space\":\"IncomingProfile.Quotient\",\"source\":\"25e6510bb30d7b2e78355b7887fc5f94ce5faa13e3027e3384b98a0895e5bdb7\",\"object\":\"58262220a6c106e11ab53670b95ca4c7d85dd1b9422ab277c5b4f7fc1b68c44c\",\"harness\":\"35a7218aa6c016c899a40ff52bd4791d9e8fe60964e2392acff716346973226d\",\"endpoints\":[\"qSourceSet_mem_iff\",\"direct_of_rows\",\"source_union_of_rows\",\"rows_of_direct\",\"canonical_collectors\",\"normalized_rows\",\"closed_witness\"]},{\"short\":\"IncomingProfileQuotientTable\",\"space\":\"IncomingProfile.Quotient.Table\",\"source\":\"5488dac52446d75605d858cee80424b331e347d966a4c4f725e098abbd6b76c4\",\"object\":\"1bac0de7b41834fcef4df5dce86d10033a1de70df6c5f33f584f6032cf8bab31\",\"harness\":\"3fa7e2477b3d090d394409283376ede02e2d045c4194151c73e73a6ad45f2d13\",\"endpoints\":[\"triples_mem_iff\",\"routeRows_mem_iff\",\"applications_mem_iff\",\"sourceGroups_mem_iff\",\"targetInputPairs_mem_iff\",\"targetApplications_mem_iff\",\"collectedRoute_iff\",\"route_singleton_eq\",\"rep_retraction\",\"exact_profile_counts\",\"profile_clause_count\"]}]")
PROOF_FIELDS = ("source", "object", "compile_receipt", "compile_log",
                "official_receipt", "replay_log", "audit_source", "audit_log")
COUNTS = {"triples":314, "applications":248, "source_groups":38,
          "target_inputs":62, "source_singletons":26, "source_collect_links":25,
          "route_singletons":4, "route_collect_links":310, "short_finishes":46,
          "long_finishes":205, "long_targets":19, "quotient_arcs":503}
FINISH_RETENTION = {"original_sources":45, "short_rows":46,
                    "long_rows":205, "long_targets":19}


def need(ok, message):
    if not ok:
        raise ValueError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def _path(root, relative):
    need(isinstance(relative, str) and "\\" not in relative,
         "A literal relative proof path is required")
    p = PurePosixPath(relative)
    need(relative == p.as_posix() and not p.is_absolute() and
         p.parts and all(part not in ("", ".", "..") for part in p.parts),
         "Unsafe proof path")
    result = root.joinpath(*p.parts)
    need(result.resolve().is_relative_to(root.resolve()),
         "Proof evidence leaves its owned directory")
    return result


def _raw(root, entry, expected=None, proof=False):
    need(isinstance(entry, dict) and set(entry) == {"path", "bytes", "sha256"},
         "Exact raw-file binding is required")
    need(type(entry["bytes"]) is int and entry["bytes"] > 0 and
         isinstance(entry["sha256"], str) and
         re.fullmatch(r"[0-9a-f]{64}", entry["sha256"]) and
         entry["sha256"] != EMPTY_SHA, "Empty or malformed evidence binding")
    if proof:
        need(entry["path"].startswith(PROOF_DIRECTORY + "/"),
             "New evidence must remain in the owned proof directory")
    if expected is not None:
        need(entry["sha256"] == expected, "Reviewed evidence identity changed")
    path = _path(root, entry["path"])
    need(path.is_file() and path.stat().st_size == entry["bytes"],
         "Bound evidence is absent or has another size: " + entry["path"])
    raw = path.read_bytes()
    need(len(raw) == entry["bytes"] and digest(raw) == entry["sha256"],
         "Bound evidence bytes changed: " + entry["path"])
    return raw


def _json(root, entry, expected=None, proof=False):
    return json.loads(_raw(root, entry, expected, proof))


def _old_guard(root, pin):
    entry = pin["original_guard"]
    need(entry["path"] == "dfa196_search/source_union_gate.py",
         "Inherited guard path changed")
    raw = _raw(root, entry, OLD_GUARD_SHA)
    module = types.ModuleType("_p196_exact_inherited_source_union_gate")
    module.__file__ = str(_path(root, entry["path"]))
    exec(compile(raw, module.__file__, "exec"), module.__dict__)
    return module


def _endpoints(spec):
    return [ENDPOINT_PREFIX + spec["space"] + "." + x for x in spec["endpoints"]]


def _audit(raw, endpoints):
    observed = {}
    order = []
    text = raw.decode("utf-8")
    position = 0
    pattern = re.compile(
        r"\s*'([^'\r\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*")
    while position < len(text):
        match = pattern.match(text, position)
        need(match is not None, "Unexpected fresh axiom-audit output")
        name, values = match.groups()
        need(name not in observed, "Duplicate axiom-audit endpoint")
        axioms = [] if values is None else [v.strip() for v in values.split(",") if v.strip()]
        need(len(axioms) == len(set(axioms)) and set(axioms) <= ALLOWED_AXIOMS,
             "Unapproved or duplicate axiom")
        observed[name] = axioms
        order.append(name)
        position = match.end()
    need(order == endpoints, "Fresh axiom audit does not cover the exact ordered endpoints")
    return observed

def _closure(imports, short, proofs):
    full = dict(imports)
    if short != "IncomingProfileQuotientTable":
        full.pop(MODULE_PREFIX + "NativeClosureFactorTable")
        full.pop(MODULE_PREFIX + "SourceUnionFactorTable")
        if short != "IncomingProfileTable":
            full.pop(MODULE_PREFIX + "IncomingProfileTable")
    for name in ("IncomingProfileQuotient", "IncomingProfileQuotientTable"):
        if name == short or (name == "IncomingProfileQuotient" and
                             short == "IncomingProfileQuotientTable"):
            full[MODULE_PREFIX + name] = {
                "source": proofs[name]["source"]["sha256"],
                "object": proofs[name]["object"]["sha256"]}
    return full


def _module(root, spec, proof, imports, proofs):
    need(set(proof) == {"module", "endpoints", *PROOF_FIELDS},
         "Unexpected or missing proof component")
    module = MODULE_PREFIX + spec["short"]
    endpoints = _endpoints(spec)
    need(proof["module"] == module and proof["endpoints"] == endpoints,
         "New module or endpoint scope changed")
    raw = {key: _raw(root, proof[key], proof=True) for key in PROOF_FIELDS}
    need(proof["source"]["sha256"] == spec["source"], "Reviewed new source changed")
    if spec["object"] is not None:
        need(proof["object"]["sha256"] == spec["object"], "Accepted object changed")
    need(len(raw["object"]) >= 64 and raw["object"].startswith(b"olean"),
         "The compiled object is empty or lacks the official olean header")
    compile_receipt = json.loads(raw["compile_receipt"])
    need(compile_receipt["schema"] == "p196-owned-new-module-local-compile-v2" and
         compile_receipt["status"] == "COMPILER_SUCCESS" and
         type(compile_receipt["returncode"]) is int and compile_receipt["returncode"] == 0 and
         compile_receipt["module"] == module and
         compile_receipt["source_sha256"] == proof["source"]["sha256"] and
         compile_receipt["object_sha256"] == proof["object"]["sha256"] and
         type(compile_receipt["object_bytes"]) is int and
         compile_receipt["object_bytes"] == len(raw["object"]) and
         compile_receipt["object_bytes"] >= 64 and
         compile_receipt["compiler_log_sha256"] == proof["compile_log"]["sha256"] and
         compile_receipt["harness_sha256"] == spec["harness"] and
         compile_receipt["official_replay"] is False and
         compile_receipt["old_import_build"] is False and
         compile_receipt["virtual_memory_limit_bytes"] == MEMORY_LIMIT and
         0 < compile_receipt["timeout_seconds"] <= 1200,
         "Successful source-bound compilation with a real object is required")
    command = compile_receipt["command"]
    need(len(command) == 7 and Path(command[0]).name == "lean" and
         command[1:5] == ["-j1", "-s262144", "-DwarningAsError=true", "-o"] and
         Path(command[-1]).name == spec["short"] + ".lean",
         "Strict original compile command differs")
    receipt = json.loads(raw["official_receipt"])
    need(receipt["schema"] == "p196-new-transport-first-official-replay-v1" and
         receipt["status"] == "PASS" and receipt["module"] == module and
         receipt["endpoints"] == endpoints and receipt["source_recompile"] is False and
         receipt["checker_sha256"] == CHECKER_SHA and
         receipt["compiler_sha256"] == COMPILER_SHA and
         receipt["address_space_limit_bytes"] == MEMORY_LIMIT and
         receipt["timeout_per_step"] == 1200 and
         receipt["environment"]["LEAN_NUM_THREADS"] == "1",
         "Missing complete official replay and fresh audit")
    closure = _closure(imports, spec["short"], proofs)
    need(receipt["before"] == closure and receipt["after"] == closure,
         "Exact transitive source/object closure changed during verification")
    steps = receipt["steps"]
    need(len(steps) == 2 and
         [x["stage"] for x in steps] == ["official_kernel_replay", "imported_axiom_audit"] and
         all(type(x["returncode"]) is int and x["returncode"] == 0 for x in steps),
         "Both official stages must complete successfully")
    replay, audit = steps
    need(replay["command"][1:] == ["--verbose", module] and
         Path(replay["command"][0]).name == "lean4checker" and
         replay["log_sha256"] == proof["replay_log"]["sha256"],
         "Same-object replay command or exact log differs")
    need(len(audit["command"]) == 5 and Path(audit["command"][0]).name == "lean" and
         audit["command"][1:4] == ["-j1", "-s65536", "-DwarningAsError=true"] and
         Path(audit["command"][-1]).name == "AxiomAudit.lean" and
         audit["log_sha256"] == proof["audit_log"]["sha256"],
         "Fresh imported-audit command or exact log differs")
    query = "import " + module + "\n" + "".join("#print axioms " + e + "\n" for e in endpoints)
    need(raw["audit_source"] == query.encode(), "Fresh audit query changed")
    observed = _audit(raw["audit_log"], endpoints)
    return {"source_sha256":proof["source"]["sha256"],
            "object_sha256":proof["object"]["sha256"],
            "object_bytes":len(raw["object"]),
            "compile_receipt_sha256":proof["compile_receipt"]["sha256"],
            "official_receipt_sha256":proof["official_receipt"]["sha256"],
            "endpoints":endpoints, "observed_axioms":observed,
            "closure_modules":len(closure)}


def _primary_reports(root, pin, summaries):
    reports = pin["reports"]
    need(set(reports) == {"normalization", "quotient", "finite"}, "Wrong primary-report scope")
    normalization = _json(root, reports["normalization"], NORMALIZATION_REPORT_SHA, True)
    need(normalization["status"] == "PASS_TWO_NEW_MODULES_NINE_ENDPOINTS" and
         normalization["official_replays"] == normalization["axiom_audit_commands"] == 2 and
         normalization["audit_endpoints"] == 9 and
         normalization["old_dependency_compiles"] == normalization["old_official_replays"] ==
         normalization["ledger_writes"] == 0 and
         normalization["whole_repository_verification"] is False,
         "The accepted two-module normalization report differs")
    for short, key in (("IncomingProfileNormalization", "generic_stage"),
                       ("IncomingProfileTable", "finite_stage")):
        stage = normalization[key]
        summary = summaries[short]
        need(stage["status"] == "PASS_NEW_OWNED_STAGE" and
             stage["module"] == MODULE_PREFIX + short and
             stage["new_official_replays"] == 1 and
             stage["old_dependency_compiles"] == stage["old_official_replays"] == 0 and
             stage["protected_imports_unchanged"] is True and
             all(stage[field] == summary[field] for field in
                 ("source_sha256", "object_sha256", "endpoints",
                  "compile_receipt_sha256", "official_receipt_sha256")),
             "Normalization summary is not bound to its actual proof receipts")
    quotient = _json(root, reports["quotient"], QUOTIENT_REPORT_SHA, True)
    summary = summaries["IncomingProfileQuotient"]
    need(quotient["status"] == "PASS_QUOTIENT_ONE_MODULE_SEVEN_ENDPOINTS" and
         quotient["module"] == MODULE_PREFIX + "IncomingProfileQuotient" and
         quotient["new_same_object_official_replays"] == quotient["fresh_imported_axiom_audits"] == 1 and
         quotient["audit_endpoints"] == 7 and quotient["new_compilations_in_this_stage"] == 0 and
         quotient["old_dependency_compiles"] == quotient["old_proof_replays"] == 0 and
         quotient["whole_repository_verification"] is False and
         all(quotient[field] == summary[field] for field in
             ("source_sha256", "object_sha256", "endpoints",
              "compile_receipt_sha256", "official_receipt_sha256")),
         "Quotient summary is not bound to its actual proof receipts")
    # The finite primary report is the actual official receipt itself, not a
    # predicted status summary. Its two completed stages were checked above.
    need(reports["finite"] == pin["proofs"]["IncomingProfileQuotientTable"]["official_receipt"],
         "Finite primary must be its actual completed official receipt")
    _json(root, reports["finite"], proof=True)


def check_gate(root, pin):
    root = Path(root).resolve()
    need(isinstance(pin, dict) and pin.get("schema") == SCHEMA and
         pin.get("status") == "CANONICAL_PASS" and pin.get("project") == PROJECT and
         pin.get("module_count") == 9 and pin.get("endpoint_count") == 62,
         "The complete nine-module/62-endpoint proof pin is required")
    need(pin["source_union_gate"] == OLD_PIN, "Inherited accepted 5/35 pin changed")
    old = _old_guard(root, pin)
    inherited = old.check_gate(root, pin["source_union_gate"])
    _raw(root, pin["encoder"], ENCODER_SHA)
    need(pin["encoder"]["path"] == "dfa196_search/incoming_profile_adapter.py",
         "Actual constructor encoder path differs")
    table = _json(root, pin["quotient_table"], QUOTIENT_TABLE_SHA, True)
    need(table["canonical_quotient_rows_sha256"] == QUOTIENT_ROWS_SHA and
         table["source_table_sha256"] == OLD_PIN["source_sha256"][MODULE_PREFIX + "SourceUnionFactorTable"] and
         table["counts"] == COUNTS and table["old_source_table_replayed"] is False and
         table["native_queries"] == 0 and
         pin["original_rows_sha256"] == ORIGINAL_ROWS_SHA and
         pin["quotient_rows_sha256"] == QUOTIENT_ROWS_SHA and
         pin["full_finish_retention"] == FINISH_RETENTION,
         "Reviewed quotient data or complete original finish retention differs")
    imports = _json(root, pin["accepted_imports"], ACCEPTED_IMPORTS_SHA, True)
    need(len(imports) == 27, "Exact accepted import set is required")
    proofs = pin["proofs"]
    need(set(proofs) == {spec["short"] for spec in SPECS}, "Wrong new proof scope")
    summaries = {spec["short"]:_module(root, spec, proofs[spec["short"]], imports, proofs)
                 for spec in SPECS}
    _primary_reports(root, pin, summaries)
    sources = dict(OLD_PIN["source_sha256"])
    sources.update({MODULE_PREFIX + short:row["source_sha256"] for short, row in summaries.items()})
    return {"status":"PASS_BOUND_INCOMING_PROFILE_NORMALIZATION_AND_FINITE_TABLE",
            "project":PROJECT, "modules":9, "endpoints":62,
            "source_sha256":sources,
            "primary_report_sha256":{k:v["sha256"] for k,v in pin["reports"].items()},
            "official_receipt_sha256":{k:v["official_receipt_sha256"] for k,v in summaries.items()},
            "object_sha256":{k:v["object_sha256"] for k,v in summaries.items()},
            "encoder_sha256":ENCODER_SHA, "original_rows_sha256":ORIGINAL_ROWS_SHA,
            "quotient_rows_sha256":QUOTIENT_ROWS_SHA,
            "full_finish_retention":dict(FINISH_RETENTION),
            "clause_polynomial":{"constant":1,"cubic":310,"quadratic":605},
            "inherited_source_union":inherited,
            "lean_replayed_here":False,"constructor_queries":0,
            "whole_repository_verification":False}


def _entries(pin):
    entries = [pin[key] for key in ("original_guard", "encoder", "quotient_table", "accepted_imports")]
    entries += [{field:pin["source_union_gate"][key][field] for field in ("path", "bytes", "sha256")}
                for key in ("primary_report", "semantic_audit")]
    entries += list(pin["reports"].values())
    for spec in SPECS:
        entries += [pin["proofs"][spec["short"]][key] for key in PROOF_FIELDS]
    unique = {}
    for entry in entries:
        path = entry["path"]
        need(path not in unique or unique[path] == entry, "Conflicting proof evidence paths")
        unique[path] = entry
    return list(unique.values())


def _write_new(root, relative, raw):
    target = _path(root, relative)
    target.parent.mkdir(parents=True, exist_ok=True)
    need(target.resolve().is_relative_to(root.resolve()), "Copy target leaves owned run directory")
    with target.open("xb") as handle:
        handle.write(raw)
        handle.flush()
        os.fsync(handle.fileno())


def copy_gate_receipts(root, run_dir, pin):
    root, run_dir = Path(root).resolve(), Path(run_dir).resolve()
    identity = check_gate(root, pin)
    for entry in _entries(pin):
        _write_new(run_dir, entry["path"], _raw(root, entry))
    # This completion marker is written only after every exact evidence byte.
    _write_new(run_dir, IDENTITY_FILE, (json.dumps(identity, sort_keys=True, indent=2) + "\n").encode())
    return identity


def check_run_gate(run_dir, pin):
    run_dir = Path(run_dir).resolve()
    identity = check_gate(run_dir, pin)
    saved = json.loads(_path(run_dir, IDENTITY_FILE).read_bytes())
    need(saved == identity, "Copied proof identity is absent or differs")
    return identity

