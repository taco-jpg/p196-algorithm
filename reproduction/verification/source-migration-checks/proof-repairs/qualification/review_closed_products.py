"""Recheck the closed 54-source native products with their unchanged contract."""
import datetime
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
EP = "p196-common06-evidence/"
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
                      parse_constant=lambda v: (_ for _ in ()).throw(ValueError(v)))


def archive(row):
    path = ROOT / ("p196-fresh54-%d.zip" % row["id"])
    identity = pin(path.read_bytes())
    need(identity["bytes"] == row["bytes"] and identity["sha256"] == row["sha256"], "Selected complete original archive")
    result = {}
    with zipfile.ZipFile(path) as z:
        for item in z.infolist():
            name = item.filename
            need(name and not name.startswith("/") and "\\" not in name and "\0" not in name
                 and all(p not in ("", ".", "..") for p in name.split("/")) and name not in result
                 and not item.is_dir() and not item.flag_bits & 1
                 and stat.S_IFMT(item.external_attr >> 16) in (0, stat.S_IFREG), "Unique ordinary archive member")
            raw = z.read(item)
            need(len(raw) == item.file_size, "Complete CRC-checked archive member")
            result[name] = raw
    return identity, result


def main():
    input_raw = (CONTROLS / "review-input.json").read_bytes()
    need(pin(input_raw)["git_blob"] == "893e1b5de64cbaf2efbc601a8fd2ecb80d41dd2b", "Sealed independent passive input")
    I = strict(input_raw)
    for path, identity in I["controls"].items():
        need(pin((CONTROLS / path).read_bytes()) == identity, "Every selected runtime control")
    root_raw, manifest_raw = [(CONTROLS / n).read_bytes() for n in ("selected-root.json", "control_manifest.json")]
    need(pin(root_raw) == I["root"] and pin(manifest_raw) == I["control_manifest"], "Exact selected Root and actual CI manifest")
    spec = importlib.util.spec_from_file_location("closed_common06_contract", CONTROLS / "common06_contract.py")
    D = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(D)
    C = D.C
    S, R = strict((CONTROLS / "common06_selection.json").read_bytes()), strict(root_raw)
    D.validate_selection(S)
    issued, expires = D.validate_binding(R, S)
    selected = D.sources(S)
    original = I["original_selection"]
    products = {a["id"]: archive(a) for a in original["artifacts"]}
    op, ob = products[18483190240]
    ep, ev = products[18482796450]
    census_name = "p196-common06-runtime/diagnostic-census.json"
    census = strict(ev[census_name])
    need(set(ev) == {census_name} | {EP + n for n in census["files"]}
         and len(census["files"]) == census["file_count"] == 629, "Complete evidence member domain")
    for name, identity in census["files"].items():
        need(pin(ev[EP + name]) == identity, "Whole evidence member identity")
    need(sum(p["bytes"] for p in census["files"].values()) == census["total_bytes"], "Complete evidence byte total")
    get = lambda name: strict(ev[EP + name])
    E, proof, M = get("execution.json"), get("common06-native-proof.json"), strict(ob["manifest.json"])
    need(E["status"] == "PASSED_FRESH_COMMON06_54_MODULE_CHECK_ONLY" and E["Root_binding"] == I["root"]
         and E["selection"] == R["selection"] and E["snapshot"] == R["source"]
         and E["final_cleanup"] == {"killed": [], "remaining": {}}, "Exact bounded native execution")
    provider = E["provider"]
    need(provider["GITHUB_RUN_ID"] == str(original["run"]["id"]) and
         provider["GITHUB_RUN_ATTEMPT"] == str(original["run"]["attempt"]) and
         provider["GITHUB_RUN_NUMBER"] == str(original["run"]["number"]) and
         provider["GITHUB_SHA"] == original["run"]["head_sha"] and
         provider["GITHUB_REPOSITORY"] == R["repository"] and
         provider["GITHUB_REF"] == "refs/heads/" + R["branch"], "Exact CI provider selection")
    times = [datetime.datetime.fromisoformat(E[k]).timestamp() for k in ("started_at", "finished_at")]
    need(issued <= times[0] <= times[1] < expires, "Whole run inside the independent finite authority")
    for name, key in [("common06-native-proof.json", "native_proof"), ("source-before.json", "source_before"),
                      ("source-after.json", "source_after"), ("public-types-and-axioms.json", "public_type_and_axiom_queries"),
                      ("official-replay-phases.json", "complete_official_replay_phase_bundle"), ("fresh-replay-ledger.json", "fresh_replay_ledger")]:
        need(pin(ev[EP + name]) == E[key], "Complete execution-bound native evidence")
    need(pin(ob["manifest.json"]) == E["retained_object_manifest"], "Exact retained object manifest")
    before, after = get("source-before.json"), get("source-after.json")
    expected_files = {r["path"]: {"mode": "100644", "identity": r["source"]} for r in S["modules"]}
    expected_files.update({p: {"mode": "100644", "identity": q} for p, q in S["fixed_inputs"].items()})
    graph = {r["module"]: [m for m in r["imports"] if m not in S["external_modules"]] for r in S["modules"]}
    need(before == after and before["files"] == expected_files and len(expected_files) == 57
         and before["graph"] == graph and set(graph) == set(selected), "Exact unchanged 54-source closure and three fixed inputs")
    need(before["modules_sha256"] == {m: r["source"]["sha256"] for m, r in selected.items()} and
         before["weights"] == {m: r["source"]["bytes"] for m, r in selected.items()}, "Every source identity and byte count")
    composite = hashlib.sha256(C.encoded({"source": R["source"], "files": expected_files, "graph": graph})).hexdigest()
    source = {"snapshot": R["source"], "input_inventory": pin(C.encoded(expected_files)),
              "module_count": 54, "source_tree_sha256": composite}
    need(composite == before["source_tree_sha256"] and source == M["source"] == proof["source"], "Exact native source composite")
    header_count = 0
    original_queries = 0
    for module in S["target_modules"]:
        row = selected[module]
        raw = (ROOT / "selected-source" / row["path"]).read_bytes()
        need(pin(raw) == row["source"], "Whole corrected source body")
        header_count += len(D.validate_headers(raw.decode(), S, module))
        original_queries += len(row["original_queries"])
    need(header_count == 23 and original_queries == 3, "All public headers and original literal queries retained")

    generated = set()
    for module in selected:
        path = module.replace(".", "/")
        generated.update("lib/lean/" + path + x for x in (".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace"))
        generated.update("ir/" + path + x for x in (".c", ".c.hash"))
    need(set(M["files"]) == generated and len(generated) == M["file_count"] == 378 and
         set(ob) == {"manifest.json"} | {"payload/" + p for p in generated}, "Exact seven generated files per selected module")
    for path, row in M["files"].items():
        need(row["mode"] == "100644" and pin(ob["payload/" + path]) == row["identity"], "Every retained generated byte identity")
    need(sum(r["identity"]["bytes"] for r in M["files"].values()) == M["total_bytes"], "Complete generated byte total")
    objects = {}
    for module in selected:
        path = "payload/lib/lean/" + module.replace(".", "/")
        ole, trace = ob[path + ".olean"], ob[path + ".trace"]
        objects[module] = {"module": module, "olean": pin(ole), "trace": pin(trace),
                          "replay_key": hashlib.sha256(S["toolchain"].encode() + ole + trace).hexdigest()}
    need(objects == E["objects"] == proof["objects"] == M["objects"], "All 54 retained object/trace identities and replay keys")
    materialized = ROOT / "validated-evidence"
    for name in census["files"]:
        path = materialized / name
        path.parent.mkdir(parents=True, exist_ok=True)
        need(not any(p.is_symlink() for p in [path, *path.parents] if p.is_relative_to(materialized)), "Ordinary local evidence paths")
        if path.exists():
            need(path.read_bytes() == ev[EP + name], "Immutable previously materialized evidence")
        else:
            with path.open("xb") as f:
                f.write(ev[EP + name])
    receipts, outputs = {}, {}
    def receipt(path, identity):
        raw = ev[EP + path]
        need(pin(raw) == identity, "Whole exact command receipt")
        value = strict(raw)
        D.verify_phase_streams((materialized / path).parent, value)
        receipts[path] = value
        outputs[path] = {k: ev[EP + str(pathlib.PurePosixPath(path).parent / (k + ".log"))] for k in ("stdout", "stderr")}
        return value
    need(len(E["phases"]) == len({p["receipt"] for p in E["phases"]}) == 88, "Complete 88-phase domain")
    for row in E["phases"]:
        need(row["status"] == "PASSED", "Each phase passed")
        receipt(row["receipt"], row["identity"])
    reconstructed_phases = {"all_complete": True,
        "phases": [{k: r[k] for k in ("name", "receipt", "identity")} for r in E["phases"]],
        "complete_stream_bytes": sum(sum(len(v) for v in outputs[r["receipt"]].values()) for r in E["phases"])}
    need(reconstructed_phases == proof["phases"], "Complete native proof phase inventory")
    index = get("native-call-index.json")
    calls = [receipt(r["path"], r["identity"]) for r in index["calls"]]
    need(len(calls) == index["count"] == 116 and len({r["path"] for r in index["calls"]}) == 116, "Every native call retained")
    total = sum(sum(c["streams"][k]["bytes"] for k in ("stdout", "stderr")) for c in calls)
    need(index["stream_bytes"] == total and get("calls.json") == {"bytes": total, "count": 116, "reserved": 0}, "Complete native-call budget ledger")
    runtime = get("runtime-preparation.json")
    need(runtime["runtime_key"] == M["runtime_key"] == proof["runtime_key"] and
         pin(C.encoded(runtime["context_body"])) == runtime["context"], "Complete runtime context")
    checker_root = str(pathlib.PurePosixPath(runtime["context_body"]["checker"]["native_path"]).parents[3])
    setup = dict(runtime["context_body"])
    setup.pop("compilation_domain")
    setup["checker"] = None
    setup["allowed_working_directories"] = [checker_root]
    setup_pin = pin(C.encoded(setup))
    replays = {m: [] for m in selected}
    for number, call in enumerate(calls):
        meta = call["metadata"]
        if number < 4:
            need(meta["kind"] == "lean" and meta["compilation_module"] is None and call["cwd"] == checker_root,
                 "Official checker construction context")
        need(meta["context"] == (setup_pin if number < 4 else runtime["context"]) and meta["native"] ==
             (runtime["checker_native"] if meta["kind"] == "checker" else runtime["runtime_key"]["compiler_native"]), "Exact actual compiler/checker binary and context")
        if meta["kind"] == "checker" and len(meta["original_arguments"]) == 1 and meta["original_arguments"][0] in replays:
            replays[meta["original_arguments"][0]].append(call)
    compiles = [c for c in calls if c["metadata"]["compilation_module"] is not None]
    accepted = D.accept_calls(compiles, replays, objects, S,
        {"compiler_native": runtime["runtime_key"]["compiler_native"], "checker_native": runtime["checker_native"]})
    need(accepted == E["native_calls"] == proof["native_calls"], "Unchanged 54-source compiler and official replay acceptance")
    bundle = D.replay_phase_bundle(materialized, E["phases"], S)
    need(C.encoded(bundle) == ev[EP + "official-replay-phases.json"], "Literal lossless 54-replay phase bundle")
    ledger = get("fresh-replay-ledger.json")
    need(ledger["source"] == source and ledger["runtime_key"] == runtime["runtime_key"] and
         ledger["keys"] == {m: o["replay_key"] for m, o in objects.items()} and
         ledger["all_54_fresh_compilations"] is True and ledger["all_54_fresh_official_replays"] is True and
         ledger["inherited_replay_credit"] == 0, "Fresh same-object 54-key ledger")
    types = get("public-types-and-axioms.json")["records"]
    need(len(types) == 2 and {r["module"] for r in types} == set(S["target_modules"]), "Exact two public query owners")
    query_count = 0
    for row in types:
        target = selected[row["module"]]
        query = D.type_audit(target)
        need(query == row["query_complete_utf8"].encode() and pin(query) == row["query"] and
             row["source"] == target["source"] and row["public_names"] == target["public_declarations"], "All complete literal public queries")
        matches = [p for p, value in receipts.items() if p.startswith("phases/") and value == row["phase"]]
        need(len(matches) == 1, "One retained phase per public query")
        stream = outputs[matches[0]]["stdout"] + outputs[matches[0]]["stderr"]
        need(C.observe_axioms(stream, row["public_names"]) == row["observed_axioms"], "Actual current standard-axiom outputs")
        need(len([c for c in calls if c["metadata"]["kind"] == "lean" and
                  c["metadata"]["original_arguments"] == [row["phase"]["argv"][-1]]]) == 1, "Actual native public-query call")
        query_count += len(row["public_names"])
    need(query_count == 23, "All 23 current public declarations checked")
    for name, count, key in [("antecedent-cases.json", 36, "antecedent_cases"),
                             ("width-one-cases.json", 28, "width_one_cases"), ("owned-cases.json", 32, "owned_cases")]:
        value = get(name)
        need(pin(ev[EP + name]) == E[key] and value["status"] == "PASSED" and
             value["ran"] == value["expected"] == count and len(value["cases"]) == count and
             value["errors"] == value["failures"] == value["skipped"] == 0, "Complete literal unfiltered case domain")
    control_map = dict(I["controls"])
    control_map["root_binding.json"] = I["root"]
    controls = get("controls-before.json")
    need(controls["manifest"] == I["control_manifest"] and controls["files"] == control_map == strict(manifest_raw)["files"], "Every runtime control and complete manifest")
    build = E["build"]
    need(build == proof["build"] and receipts[build["receipt"]]["argv"] ==
         ["lake", "build"] + ["+" + m for m in S["target_modules"]], "Exact requested two-root fresh build")
    for k in ("stdout", "stderr"):
        need(pin(outputs[build["receipt"]][k]) == build[k], "Whole complete original build stream")
    decision = {"schema": "p196-fresh54-passive-native-review-v1", "status": "PASSED_BOUNDED_54_NATIVE_EVIDENCE",
        "input": pin(input_raw), "run": original["run"], "source": R["source"], "root_binding": I["root"],
        "archive_identities": {"objects": op, "evidence": ep}, "execution": pin(ev[EP + "execution.json"]),
        "native_proof": E["native_proof"], "object_manifest": E["retained_object_manifest"],
        "diagnostic_census": pin(ev[census_name]), "literal_contract": I["controls"]["common06_contract.py"],
        "literal_predicates_replayed": ["validate_selection", "validate_binding", "validate_headers", "accept_calls", "verify_phase_streams", "replay_phase_bundle", "type_audit", "observe_axioms"],
        "native": accepted, "objects": objects, "complete_phases": 88, "complete_native_calls": 116,
        "current_public_type_and_axiom_queries": query_count, "literal_original_queries_preserved": original_queries,
        "all_selected_source_inputs_unchanged": 57, "owned_cases": 96, "observation_checks": checks,
        "source_reuse": "The previously inspected and independently reviewed complete 54-source closure is rebound through every actual compiler source-before/source-after identity and both exact runtime source inventories. The two repaired bodies and all 23 public headers are rechecked directly.",
        "observer_preview_note": "One schema preview treated proof.phases as a list; it is a three-field summary. That preview granted no acceptance; the complete summary is reconstructed here from all 88 original phases.",
        "full_repository_native_acceptance": False, "main_published": False, "p196": "UNRESOLVED",
        "independent_review_pending": True, "findings": []}
    raw = C.encoded(decision)
    (ROOT / "PASSIVE_REVIEW.json").write_bytes(raw)
    print(json.dumps({"decision": pin(raw), "status": decision["status"], "native": accepted,
                      "queries": query_count, "checks": checks}, indent=2))


if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        value = {"status": "REFUSED", "checks_completed": checks, "error_type": type(error).__name__, "error": str(error)}
        (ROOT / "PASSIVE_REVIEW_REFUSAL.json").write_text(json.dumps(value, sort_keys=True, indent=2) + "\n")
        raise
