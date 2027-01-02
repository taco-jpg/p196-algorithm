"""Passive qualification of one already-acquired bounded native run.

No network, Lean execution, artifact extraction, source edits or inherited replay credit.
The unchanged sealed contract supplies its original acceptance predicates.
"""
import hashlib
import importlib.util
import json
import pathlib
import stat
import sys
import zipfile

sys.dont_write_bytecode = True
ROOT = pathlib.Path(__file__).resolve().parent
CONTROLS = ROOT / "root-controls"
PREFIX = ".github/public-p196-later-eight-delta/"
EVIDENCE = "p196-later-eight-delta-evidence/"
checks = 0


def need(value, label):
    global checks
    checks += 1
    if not value:
        raise ValueError(label)


def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def strict(raw):
    def pairs(rows):
        result = {}
        for k, v in rows:
            need(k not in result, "Duplicate JSON key")
            result[k] = v
        return result
    return json.loads(raw, object_pairs_hook=pairs,
                      parse_constant=lambda value: (_ for _ in ()).throw(ValueError(value)))


def archive(row):
    raw = (ROOT / ("p196-fresh21-run2-%d.zip" % row["id"])).read_bytes()
    identity = pin(raw)
    need(identity["bytes"] == row["bytes"] and "sha256:" + identity["sha256"] == row["digest"],
         "Exact selected original archive")
    members = {}
    with zipfile.ZipFile(ROOT / ("p196-fresh21-run2-%d.zip" % row["id"])) as z:
        for item in z.infolist():
            name = item.filename
            need(name and not name.startswith("/") and "\\" not in name and "\0" not in name
                 and all(p not in ("", ".", "..") for p in name.split("/"))
                 and name not in members and not item.is_dir() and not item.flag_bits & 1
                 and stat.S_IFMT(item.external_attr >> 16) in (0, stat.S_IFREG),
                 "Exact unique regular ZIP member")
            data = z.read(item)
            need(len(data) == item.file_size, "Complete CRC-checked member")
            members[name] = data
    return identity, members


def main():
    review = strict((CONTROLS / "review-input.json").read_bytes())
    need(pin((CONTROLS / "review-input.json").read_bytes())["git_blob"] ==
         "43cb034d095526b516ca7f92f1932382938abf20", "Sealed review controls")
    for name in ("canonical_delta_contract.py", "public_common.py", "selection.json"):
        need(pin((CONTROLS / name).read_bytes()) == review["control_pins"][PREFIX + name],
             "Literal authenticated control " + name)
    root_raw = (CONTROLS / "selected-root.json").read_bytes()
    need(pin(root_raw) == review["root_pin"], "Exact independent selected Root")
    spec = importlib.util.spec_from_file_location("closed_products_contract", CONTROLS / "canonical_delta_contract.py")
    D = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(D)
    C = D.C
    S = strict((CONTROLS / "selection.json").read_bytes())
    R = strict(root_raw)
    D.validate_selection(S)
    D.validate_binding(R, S)
    selected = D.sources(S)
    original = review["original_selection"]
    products = {r["id"]: archive(r) for r in original["artifacts"]}
    op, ob = products[18481765945]
    ep, ev = products[18481256899]
    census_name = "p196-later-eight-delta-runtime/diagnostic-census.json"
    census = strict(ev[census_name])
    need(set(ev) == {census_name} | {EVIDENCE + n for n in census["files"]}, "Complete evidence member domain")
    need(len(census["files"]) == census["file_count"] == 391, "Complete 391-file evidence census")
    for name, identity in census["files"].items():
        need(pin(ev[EVIDENCE + name]) == identity, "Evidence member identity " + name)
    need(sum(v["bytes"] for v in census["files"].values()) == census["total_bytes"], "Complete evidence byte total")

    def get(name):
        return strict(ev[EVIDENCE + name])

    E = get("execution.json")
    M = strict(ob["manifest.json"])
    need(E["status"] == "PASSED_NEW_CANONICAL_8_AND_DEPENDENCY_13_ONLY" and
         E["binding"] == E["Root_binding"] == pin(root_raw) and E["selection"] == R["selection"]
         and E["snapshot"] == R["target"] and E["final_cleanup"] == {"killed": [], "remaining": {}},
         "Exact bounded execution and cleanup")
    need(E["provider"]["GITHUB_RUN_ID"] == str(original["run_id"]) and
         E["provider"]["GITHUB_RUN_ATTEMPT"] == str(original["attempt"]) and
         E["provider"]["GITHUB_SHA"] == original["commit"] and
         E["provider"]["GITHUB_REPOSITORY"] == original["repository"] and
         E["provider"]["GITHUB_REF"] == R["expected_ci_ref"], "Selected run and CI source")
    need(pin(ob["manifest.json"]) == E["retained21_object_manifest"], "Whole retained object manifest")
    expected_files = set()
    for module in selected:
        path = module.replace(".", "/")
        expected_files.update("lib/lean/" + path + ext for ext in (".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace"))
        expected_files.update("ir/" + path + ext for ext in (".c", ".c.hash"))
    need(set(M["files"]) == expected_files and len(expected_files) == M["file_count"] == 147
         and set(ob) == {"manifest.json"} | {"payload/" + p for p in expected_files}, "Exact seven products for each of 21 sources")
    for path, row in M["files"].items():
        need(row["mode"] == "100644" and pin(ob["payload/" + path]) == row["identity"], "Exact retained generated file")
    need(sum(row["identity"]["bytes"] for row in M["files"].values()) == M["total_bytes"], "Retained product byte total")
    objects = {}
    for module in selected:
        path = "payload/lib/lean/" + module.replace(".", "/")
        ole, trace = ob[path + ".olean"], ob[path + ".trace"]
        key = hashlib.sha256(S["toolchain"].encode() + ole + trace).hexdigest()
        objects[module] = {"module": module, "olean": pin(ole), "trace": pin(trace), "replay_key": key}
    need(objects == M["objects"] == E["objects"], "All object/trace identities and replay keys independently reconstructed")

    receipts, outputs = {}, {}
    def receipt(path, identity):
        raw = ev[EVIDENCE + path]
        need(pin(raw) == identity, "Exact command receipt")
        value = strict(raw)
        C.successful(value)
        streams = {}
        for kind in ("stdout", "stderr"):
            meta = value["streams"][kind]
            name = str(pathlib.PurePosixPath(path).parent / meta["path"])
            data = ev[EVIDENCE + name]
            need(pin(data) == {k: meta[k] for k in ("bytes", "git_blob", "sha256")}, "Whole complete command stream")
            streams[kind] = data
        receipts[path] = value
        outputs[path] = streams
        return value

    need(len(E["phases"]) == 59 and len({p["receipt"] for p in E["phases"]}) == 59, "Complete phase domain")
    for phase in E["phases"]:
        need(phase["status"] == "PASSED", "Passing selected phase")
        receipt(phase["receipt"], phase["identity"])
    index = get("native-call-index.json")
    calls = [receipt(row["path"], row["identity"]) for row in index["calls"]]
    need(len(calls) == index["count"] == 65 and len({r["path"] for r in index["calls"]}) == 65, "Complete native call domain")
    total = sum(sum(c["streams"][k]["bytes"] for k in ("stdout", "stderr")) for c in calls)
    need(total == index["stream_bytes"] and get("calls.json") == {"bytes": total, "count": 65, "reserved": 0}, "Complete call stream budget and no reservations")
    need({n for n in census["files"] if n.startswith("calls/")} ==
         {str(pathlib.PurePosixPath(r["path"]).parent / leaf) for r in index["calls"] for leaf in ("receipt.json", "stdout.log", "stderr.log")}, "No omitted or extra native call files")
    runtime = get("runtime-preparation.json")
    need(runtime["runtime_key"] == M["runtime_key"] and pin(C.encoded(runtime["context_body"])) == runtime["context"], "Exact runtime context")
    need(runtime["runtime_key"]["toolchain"] == S["toolchain"] and runtime["runtime_key"]["lean_commit"] == S["lean_commit"], "Exact Lean 4.19 toolchain")
    compiles = [c for c in calls if c["metadata"]["compilation_module"] is not None]
    replays = {m: [] for m in selected}
    checker_root = str(pathlib.PurePosixPath(runtime["context_body"]["checker"]["native_path"]).parents[3])
    setup_context = dict(runtime["context_body"])
    setup_context.pop("compilation_domain")
    setup_context["checker"] = None
    setup_context["allowed_working_directories"] = [checker_root]
    setup_context_pin = pin(C.encoded(setup_context))
    # Literal producer lines 297-330 create this setup context before the final context.
    # The original observer's single-context assumption is preserved in observer-history.
    for number, call in enumerate(calls):
        meta = call["metadata"]
        expected_context = setup_context_pin if number < 4 else runtime["context"]
        if number < 4:
            need(meta["kind"] == "lean" and meta["compilation_module"] is None and
                 call["cwd"] == checker_root and meta["original_arguments"][0] ==
                 ["././././Lean4Checker.lean", "././././Lean4Checker/Lean.lean",
                  "././././Lean4Checker/Replay.lean", "././././Main.lean"][number],
                 "Exact four official checker construction calls")
        need(meta["context"] == expected_context and meta["native"] ==
             (runtime["checker_native"] if meta["kind"] == "checker" else runtime["runtime_key"]["compiler_native"]), "Actual native binary and context")
        if meta["kind"] == "checker" and len(meta["original_arguments"]) == 1 and meta["original_arguments"][0] in replays:
            replays[meta["original_arguments"][0]].append(call)
    accepted_calls = D.accept_calls(compiles, replays, objects, S,
                                    {**runtime["runtime_key"], "checker_native": runtime["checker_native"]})
    need(accepted_calls == E["native_calls"], "Literal native acceptance predicate and producer count agree")

    before, after, boundary = get("inputs-before.json"), get("inputs-after.json"), get("native-source-boundary.json")
    need(before["files"] == after["files"] and before["source"] == after["source"] == M["source"]
         and after["unchanged"] is True and len(before["files"]) == 8506, "Complete unchanged source inventory")
    need(pin(C.encoded(before["files"])) == before["source"]["input_inventory"], "Whole source inventory identity")
    need(D.check_transition(boundary["before"], boundary["after"], S) == boundary["boundary"], "Literal native transition")
    need(D.check_physical_transition(boundary["physical_before"], boundary["physical_after"], S) == boundary["physical_boundary"], "Literal twenty-file physical transition")
    need(D.check_baseline_files(before["files"], boundary["before"], S) == boundary["baseline_complete_identity"], "Every retained baseline input")
    modules = {p[5:-5].replace("/", "."): row["identity"]["sha256"] for p, row in before["files"].items()
               if p.startswith("lean/P196/") and p.endswith(".lean")}
    rules = get("source-rules.json")
    need(len(modules) == 7788 and rules["source_modules_sha256"] == modules and rules["status"] == "passed"
         and rules["mode"] == "rules-only" and rules["errors"] == [] and rules["phases"]["rules"]["status"] == "passed", "Complete strict preflight source report")
    composite = hashlib.sha256(json.dumps({"modules": dict(sorted(modules.items())),
        "registry": rules["registry_sha256"], "toolchain": S["toolchain"]}, sort_keys=True).encode()).hexdigest()
    need(composite == rules["source_tree_sha256"] == before["source"]["source_tree_sha256"], "Reconstructed source composite hash")
    report = get("native/delta-verification.json")
    need(pin(ev[EVIDENCE + "native/delta-verification.json"]) == E["native_verifier"] and
         pin(ev[EVIDENCE + "source-rules.json"]) == E["source_rules"], "Exact strict verifier reports")
    accepted_keys = D.accept_report(report, {"modules_sha256": modules, "source_tree_sha256": composite,
        "registry_sha256": rules["registry_sha256"]}, S, R)
    need(accepted_keys == {m: objects[m]["replay_key"] for m in D.new_modules(S)} and
         pin(json.dumps(accepted_keys, sort_keys=True).encode()) == E["exact8_fresh_verifier_ledger"],
         "All eight verifier keys and the literal verify.py ledger serialization")
    controls = get("controls-before.json")
    expected_controls = {k.removeprefix(PREFIX): v for k, v in review["control_pins"].items()}
    expected_controls["root_binding.json"] = review["root_pin"]
    control_manifest_raw = (CONTROLS / "control_manifest.json").read_bytes()
    need(pin(control_manifest_raw)["git_blob"] == "3a749a6397a9c9b13987c29b21a40e268cdb9e1b" and
         pin(control_manifest_raw)["bytes"] == 4040 and pin(control_manifest_raw) == controls["manifest"] and
         strict(control_manifest_raw)["files"] == controls["files"] == expected_controls,
         "All eighteen literal runtime controls and the complete actual CI manifest")
    for path, identity in S["fixed_native_inputs"].items():
        need(before["files"][path] == {"mode": "100644", "identity": identity}, "Literal fixed native input")

    types = get("public-types-and-axioms.json")
    need(pin(ev[EVIDENCE + "public-types-and-axioms.json"]) == E["public_type_and_axiom_queries"] and
         len(types["records"]) == 8 and {r["module"] for r in types["records"]} == set(D.new_modules(S)), "Exact public query owners")
    query_count = 0
    for row in types["records"]:
        source = selected[row["module"]]
        query = D.type_audit(source)
        need(row["query_complete_utf8"].encode() == query and pin(query) == row["query"] and
             row["source"] == source["source"] and row["public_names"] == source["public_declarations"], "Literal complete public type and axiom query")
        phases = [p for p, r in receipts.items() if p.startswith("phases/") and r == row["phase"]]
        need(len(phases) == 1, "Exact retained public-query phase")
        stream = outputs[phases[0]]["stdout"] + outputs[phases[0]]["stderr"]
        need(C.observe_axioms(stream, row["public_names"]) == row["observed_axioms"], "Every actual public axiom print uses standard axioms")
        matches = [c for c in calls if c["metadata"]["kind"] == "lean" and
                   c["metadata"]["original_arguments"] == [row["phase"]["argv"][-1]]]
        need(len(matches) == 1, "One actual native call for each complete public query")
        query_count += len(row["public_names"])
    need(query_count == 330, "All 330 current public declarations")
    for name, count, key in [("antecedent-owned-cases.json", 40, "antecedent_owned_cases"), ("owned-cases.json", 44, "owned_cases")]:
        value = get(name)
        need(pin(ev[EVIDENCE + name]) == E[key] and value["status"] == "PASSED" and
             value["ran"] == value["expected"] == count and
             value["errors"] == value["failures"] == value["skipped"] == 0 and len(value["cases"]) == count,
             "Complete unfiltered owned-case execution")
    capture = get("native/native-build-capture.json")
    need(pin(ev[EVIDENCE + "native/native-build-capture.json"]) == E["build_capture"] and capture["complete"] is True
         and capture["overflow"] is False and capture["errors"] == [] and capture["returncode"] == 0
         and capture["argv_exact"] is True and capture["argv"] == ["lake", "build"] + D.new_modules(S), "Complete exact native build")
    for kind in ("stdout", "stderr"):
        meta = capture["streams"][kind]
        need(pin(ev[EVIDENCE + "native/" + meta["path"]]) == {k: meta[k] for k in ("bytes", "git_blob", "sha256")}, "Whole original build stream")
    decision = {"schema": "p196-fresh21-passive-native-review-v1", "status": "PASSED_BOUNDED_21_NATIVE_EVIDENCE",
        "run": original, "source": R["target"], "root_binding": review["root_pin"],
        "selection": R["selection"], "archive_identities": {"objects": op, "evidence": ep},
        "execution": pin(ev[EVIDENCE + "execution.json"]), "object_manifest": pin(ob["manifest.json"]),
        "diagnostic_census": pin(ev[census_name]), "verifier": E["native_verifier"],
        "literal_contract": review["control_pins"][PREFIX + "canonical_delta_contract.py"],
        "literal_predicates_replayed": ["validate_selection", "validate_binding", "check_transition", "check_physical_transition", "check_baseline_files", "accept_calls", "accept_report", "type_audit", "successful", "observe_axioms"],
        "native": accepted_calls, "accepted_objects": objects, "current_public_type_and_axiom_queries": query_count,
        "complete_phases": 59, "complete_native_calls": 65, "owned_cases": 84,
        "observation_checks": checks, "all_source_files_unchanged": 8506,
        "preserved_workflow_failure": "Final diagnostic display exceeded its two-minute step timeout after the native step and both uploads succeeded. The complete archives and all command streams are preserved; the overall workflow is not relabeled green.",
        "reused_evidence": "Global registry hash and import-closure observation come from the exact unchanged strict producer/preflight and full input inventory. This passive review does not claim to have reparsed every registry or source body.",
        "observer_corrections": ["The first passive observer assumed one context for all calls and refused. The unchanged producer constructs the official checker using an initial context, then introduces the checker identity and exact compilation domain. Both complete contexts are now reconstructed; their exact 4/61 call partition is checked.", "The second observer assumed the public utility's indented JSON encoding for the verifier ledger and refused. All eight keys already matched the retained objects. Exact source 6c525c2261e20f137f513872d695d0040adf7200 writes json.dump(sort_keys=True) without indentation or a final newline; that literal encoding now reproduces the recorded whole ledger identity. Both original observers and refusals are preserved."],
        "full_repository_native_acceptance": False, "main_published": False, "p196": "UNRESOLVED",
        "manifest_observer_correction": "The third observer hashed the file map as though it were the complete manifest and refused. The unchanged 4040-byte manifest was read from its independently verified actual CI tree and its full identity, wrapper and exact file map are now checked. The rejected observer is preserved.",
        "independent_review_pending": True, "findings": []}
    raw = C.encoded(decision)
    (ROOT / "PASSIVE_REVIEW.json").write_bytes(raw)
    print(json.dumps({"decision": pin(raw), "status": decision["status"], "checks": checks,
                      "native": accepted_calls, "queries": query_count}, indent=2))


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        failure = {"schema": "p196-passive-review-refusal-v1", "status": "REFUSED",
                   "checks_completed": checks, "error_type": type(exc).__name__, "error": str(exc)}
        (ROOT / "PASSIVE_REVIEW_REFUSAL.json").write_text(json.dumps(failure, sort_keys=True, indent=2) + "\n")
        raise
