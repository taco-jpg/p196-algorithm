#!/usr/bin/env python3
"""New source-text comparisons only. Never import or execute reviewed source.

Input custody is owned by the parent review. This checker adopts its exact
snapshot descriptors and hashes only newly derived intermediate bytes and its
own deliverables. It never executes a decoder, producer, fixture, proof, or
accepted/author validator. Completed records are flushed as they are written.
"""
import argparse
import hashlib
import json
from pathlib import Path
import posixpath
import re
import traceback


def encode_json(value):
    return json.dumps(value, indent=2, ensure_ascii=False) + "\n"


def identity(raw):
    return {
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
    }


def descriptor(row):
    return {key: row[key] for key in ["bytes", "sha256", "git_blob"]}


def locations(raw, needle):
    answer, offset = [], 0
    while True:
        found = raw.find(needle, offset)
        if found < 0:
            return answer
        answer.append(found)
        offset = found + len(needle)


def splice(raw, offsets, before, after):
    result, start = [], 0
    for at in offsets:
        if at < start or raw[at:at + len(before)] != before:
            raise ValueError("Recorded literal position does not select exact source text")
        result.extend([raw[start:at], after])
        start = at + len(before)
    result.append(raw[start:])
    return b"".join(result)


def simple_literal(expression):
    match = re.fullmatch(r"'([^'\\]*)'", expression.strip())
    if match is None:
        raise ValueError("Only plain quoted data literals are allowed")
    return match.group(1)


def decoder_data(text):
    names = ["ROOT", "D", "STATE", "STAGING", "ATTEMPT", "PACKAGE"]
    env = {}
    for name in names:
        expressions = re.findall(r"^  const " + name + r"=(.*);$", text, re.M)
        if len(expressions) != 1:
            raise ValueError("Unique decoder path declaration required: " + name)
        expression = expressions[0]
        concatenation = re.fullmatch(r"([A-Z]+)\+('([^'\\]*)')", expression)
        env[name] = env[concatenation.group(1)] + simple_literal(concatenation.group(2)) if concatenation else simple_literal(expression)
    blocks = re.findall(r"^  const selections=\[(.*?)^  \];", text, re.M | re.S)
    if len(blocks) != 1:
        raise ValueError("Unique decoder role table required")
    roles = []
    for line in blocks[0].splitlines():
        if not line.strip():
            continue
        m = re.fullmatch(r"\s*\['([a-z_]+)',([A-Z]+)\+'([^'\\]+)'\],?\s*", line)
        if m is None:
            raise ValueError("Decoder role table contains an unexpected data expression")
        roles.append({"role": m.group(1), "path": env[m.group(2)] + m.group(3)})
    return env, roles


def producer_data(text, workspace):
    env = {"workspace": workspace}
    patterns = {
        "PACKAGE": r"^PACKAGE = '([^'\\]+)'$",
        "ROOT": r"^ROOT = Path\('([^'\\]+)'\)$",
        "D": r"^D = ROOT / '([^'\\]+)'$",
        "STATE": r"^STATE = D / '([^'\\]+)'$",
        "STAGING": r"^STAGING = Path\('([^'\\]+)'\)$",
        "ATTEMPT": r"^ATTEMPT = D / '([^'\\]+)'$",
    }
    base = {"D": "ROOT", "STATE": "D", "ATTEMPT": "D"}
    for name, pattern in patterns.items():
        hits = re.findall(pattern, text, re.M)
        if len(hits) != 1:
            raise ValueError("Unique producer path declaration required: " + name)
        env[name] = posixpath.join(env[base[name]], hits[0]) if name in base else hits[0]
    env["package"] = posixpath.join(workspace, env["PACKAGE"])
    blocks = re.findall(r"^    selections = \[(.*?)^    \]", text, re.M | re.S)
    if len(blocks) != 1:
        raise ValueError("Unique producer role table required")
    roles = []
    for line in blocks[0].splitlines():
        if not line.strip():
            continue
        m = re.fullmatch(r"\s*\('([a-z_]+)', (package|STATE|D|STAGING|ATTEMPT) / '([^'\\]+)', (workspace|ROOT|STAGING)\),?\s*", line)
        if m is None:
            raise ValueError("Producer role table contains an unexpected data expression")
        roles.append({"role": m.group(1), "path": posixpath.join(env[m.group(2)], m.group(3)), "owned_root": env[m.group(4)]})
    constants = {}
    for name in ["MAX_FILE_BYTES", "MAX_TOTAL_BYTES", "CHUNK_BYTES"]:
        hits = re.findall(r"^" + name + r" = ([0-9 *]+)$", text, re.M)
        if len(hits) != 1:
            raise ValueError("Unique numeric producer bound required: " + name)
        value = 1
        for factor in hits[0].split("*"):
            value *= int(factor.strip())
        constants[name] = value
    return env, roles, constants


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--snapshot", default="/workspace/scratch/41adaf5a294f/cache_trace_elaboration_repair1_independent_ops")
    parser.add_argument("--output", default="/workspace/scratch/41adaf5a294f/cache_trace_elaboration_repair1_independent_decoder")
    args = parser.parse_args()
    snapshot, out = Path(args.snapshot), Path(args.output)
    out.mkdir(parents=True, exist_ok=True)
    if (out / "comparison_result.json").exists() or (out / "comparison_records.jsonl").exists():
        raise SystemExit("Completed or partial records already exist. Preserve them; do not rerun this checker.")
    index = json.loads((snapshot / "inputs/input_index.json").read_text())
    aliases = {row["alias"]: row for row in index["rows"]}
    used = {}
    packet_prefix = "author/construction_0001/packet/"
    def read(alias):
        row = aliases[alias]
        used[alias] = row
        return (snapshot / row["retained_path"]).read_bytes()
    def text(path):
        return read(packet_prefix + path).decode("utf-8")
    def data(path):
        return json.loads(text(path))
    records = []
    log = (out / "comparison_records.jsonl").open("x", encoding="utf-8")
    def check(name, actual, expected, evidence=None):
        passed = json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True)
        record = {"id": "CACHE-DEC-%03d" % (len(records) + 1), "name": name, "status": "PASS" if passed else "FAIL", "actual": actual, "expected": expected}
        if evidence is not None:
            record["evidence"] = evidence
        records.append(record)
        log.write(json.dumps(record, ensure_ascii=False) + "\n")
        log.flush()
    try:
        peer = json.loads(read("author/PEER_REQUEST.json"))
        manifest = data("source_manifest.json")
        rows = {row["path"]: row for row in manifest["files"]}
        parent_manifest = json.loads(read("accepted_parent/source_manifest.json"))
        parent_rows = {row["path"]: row for row in parent_manifest["files"]}
        accepted = json.loads(read("accepted_reviews/independent_owned_decoder_review.json"))
        derivation_index = data("derivation.json")
        by_program = {item["path"]: item for item in derivation_index["programs"]}
        decoder_path, producer_path = "owned_decoder/decode_owned_original.js", "print_retained_diagnostics.py"
        current_sources = {path: text(path) for path in [decoder_path, producer_path]}
        parent_sources = {}
        intermediate_rows = []
        check("accepted source-only decoder lineage is exact and adopted", {"reviewed_commit": accepted["reviewed_commit"], "status": accepted["status"], "decoder_sha256": accepted["decoder_sha256"], "producer_sha256": accepted["producer_sha256"]}, {"reviewed_commit": "541787689f498659ccad891c61a189a95e0f5f2e", "status": "PASS_NATIVE_ACCEPTANCE_CACHE_TRACE_OWNED_FIRST_COMPILE_STDOUT_DECODER_SOURCE", "decoder_sha256": parent_rows[decoder_path]["sha256"], "producer_sha256": parent_rows[producer_path]["sha256"]}, {"old_comparisons_replayed": 0})
        permitted = {
            decoder_path: [
                ["reproduction/actual196_native_acceptance_cache_trace_41ada/hosted_first_compile", "reproduction/actual196_native_acceptance_cache_trace_41ada/elaboration_repair1_compile"],
                ["native_acceptance_cache_trace/first_compile", "native_acceptance_cache_trace/elaboration_repair1_compile"],
                ["/tmp/p196_native_acceptance_cache_trace_first_compile_staging", "/tmp/p196_native_acceptance_cache_trace_elaboration_repair1_compile_staging"],
                ["p196-native-acceptance-cache-trace-owned-original-stage-stdout-v1", "p196-native-acceptance-cache-trace-elaboration-repair1-owned-original-stage-stdout-v1"],
                ["p196-native-acceptance-cache-trace-owned-original-stage-stdout-decoding-v1", "p196-native-acceptance-cache-trace-elaboration-repair1-owned-original-stage-stdout-decoding-v1"],
                ["decodeNativeAcceptanceCacheTraceOwnedCompileDiagnostics", "decodeNativeAcceptanceCacheTraceElaborationRepair1OwnedCompileDiagnostics"],
            ],
            producer_path: [
                ["reproduction/actual196_native_acceptance_cache_trace_41ada/hosted_first_compile", "reproduction/actual196_native_acceptance_cache_trace_41ada/elaboration_repair1_compile"],
                ["native_acceptance_cache_trace/first_compile", "native_acceptance_cache_trace/elaboration_repair1_compile"],
                ["/tmp/p196_native_acceptance_cache_trace_first_compile_staging", "/tmp/p196_native_acceptance_cache_trace_elaboration_repair1_compile_staging"],
                ["p196-native-acceptance-cache-trace-owned-original-stage-stdout-v1", "p196-native-acceptance-cache-trace-elaboration-repair1-owned-original-stage-stdout-v1"],
            ],
        }
        for path in [decoder_path, producer_path]:
            entry = by_program[path]
            derivation = data(entry["derivation_path"])
            old = text(derivation["parent_raw_history_path"]).encode("utf-8")
            new = current_sources[path].encode("utf-8")
            parent_sources[path] = old.decode("utf-8")
            check("direct parent provenance " + path, {"parent_commit": derivation["parent_commit"], "parent_path": derivation["parent_path"], "parent": derivation["parent"], "history": descriptor(rows[derivation["parent_raw_history_path"]]), "derived": derivation["derived"]}, {"parent_commit": "541787689f498659ccad891c61a189a95e0f5f2e", "parent_path": "reproduction/actual196_native_acceptance_cache_trace_41ada/hosted_first_compile/" + path, "parent": descriptor(parent_rows[path]), "history": descriptor(parent_rows[path]), "derived": descriptor(rows[path])})
            check("new literal edit vocabulary " + path, [[e["from"], e["to"]] for e in derivation["edits"]], permitted[path])
            check("new derivative index counts " + path, [entry["operations"], entry["substitutions"], derivation["operations"], derivation["substitutions"], len(derivation["edits"]), sum(e["count"] for e in derivation["edits"])], [len(permitted[path])] * 6)
            forward, stage_pins = old, [descriptor(parent_rows[path])]
            for step, edit in enumerate(derivation["edits"], 1):
                before, after = edit["from"].encode(), edit["to"].encode()
                positions = locations(forward, before)
                check("exact before selector %s step %d" % (path, step), {"kind": edit["kind"], "unit": edit["offset_unit"], "positions": positions, "count": len(positions)}, {"kind": "literal_replace_at_recorded_offsets", "unit": "UTF8_bytes", "positions": edit["before_offsets"], "count": edit["count"]})
                next_raw = splice(forward, positions, before, after)
                after_positions = [at + i * (len(after) - len(before)) for i, at in enumerate(positions)]
                check("exact after selector %s step %d" % (path, step), {"positions": locations(next_raw, after), "mapped_positions": after_positions}, {"positions": edit["after_offsets"], "mapped_positions": edit["after_offsets"]})
                restored = splice(next_raw, after_positions, after, before)
                check("new local inverse %s step %d" % (path, step), {"exact": restored == forward, "before_bytes": len(forward), "after_bytes": len(next_raw)}, {"exact": True, "before_bytes": edit["before"]["bytes"], "after_bytes": edit["after"]["bytes"]})
                if step < len(derivation["edits"]):
                    interim_name = "intermediate_sources/%s_step_%04d.txt" % ("decoder" if path == decoder_path else "producer", step)
                    (out / "intermediate_sources").mkdir(exist_ok=True)
                    (out / interim_name).write_bytes(next_raw)
                    interim_pin = identity(next_raw)
                    intermediate_rows.append({"path": interim_name, **interim_pin})
                    stage_pins.append(interim_pin)
                else:
                    stage_pins.append(descriptor(rows[path]))
                forward = next_raw
            for step, edit in enumerate(derivation["edits"], 1):
                check("new intermediate descriptor chain %s step %d" % (path, step), {"before": edit["before"], "after": edit["after"]}, {"before": stage_pins[step - 1], "after": stage_pins[step]})
            check("complete new forward derivative " + path, {"exact": forward == new, "bytes": len(forward)}, {"exact": True, "bytes": rows[path]["bytes"]})
            inverse = new
            for edit in reversed(derivation["edits"]):
                inverse = splice(inverse, edit["after_offsets"], edit["to"].encode(), edit["from"].encode())
            check("complete new reverse derivative " + path, {"exact": inverse == old, "bytes": len(inverse)}, {"exact": True, "bytes": parent_rows[path]["bytes"]})

        decoder, producer = current_sources[decoder_path], current_sources[producer_path]
        contract, export, request = data("owned_decoder/binding_contract.json"), data("stdout_export_contract.json"), data("owned_decoder/review_request.json")
        helper_metadata = data("owned_decoder/unchanged_helpers.json")
        helper_names = ["sha256Bytes", "encode", "decode", "sameObject", "header"]
        check("five function helpers and one separate whole-input guard", {"function_count": helper_metadata["helper_functions"], "guard_count": helper_metadata["whole_input_guard"], "names": [s["name"] for s in helper_metadata["spans"]]}, {"function_count": 5, "guard_count": 1, "names": helper_names + ["whole_input_utf8_guard"]})
        check("helper contract descriptors retain exact metadata", contract["unchanged_helpers"], helper_metadata["spans"])
        helper_passes = []
        guard = None
        for name in helper_names + ["whole_input_utf8_guard"]:
            path = "owned_decoder/unchanged_helpers/" + name + ".js.inc"
            snippet = text(path)
            span = next(s for s in helper_metadata["spans"] if s["name"] == name)
            occurrence = {"current": decoder.count(snippet), "accepted_parent": parent_sources[decoder_path].count(snippet), "bytes": len(snippet.encode())}
            check("exact unchanged accepted source span " + name, occurrence, {"current": 1, "accepted_parent": 1, "bytes": span["bytes"]}, {"span": descriptor(rows[path]), "span_metadata": descriptor(span), "source_execution": False})
            check("exact helper span descriptor " + name, descriptor(span), descriptor(rows[path]))
            helper_passes.append(occurrence["current"] == 1 and occurrence["accepted_parent"] == 1)
            if name == "whole_input_utf8_guard":
                guard = snippet
        guard_end = decoder.index(guard) + len(guard)
        guard_before_parsing = guard_end < decoder.index("log.split(") and guard_end < decoder.index("JSON.parse(")
        check("whole UTF8 guard remains before split and JSON parsing", guard_before_parsing, True)
        unpaired_refused = "if(code>=0xD800&&code<=0xDFFF)throw Error('Original log has an unpaired surrogate');" in guard
        check("whole guard preserves surrogate rejection and byte counting", {"surrogate_refused": unpaired_refused, "for_code_points": "for(const point of log)" in guard, "utf8_widths": "code<=0x7F?1:code<=0x7FF?2:code<=0xFFFF?3:4" in guard, "frozen_cap": "MAX_ORIGINAL_LOG_UTF8_BYTES=67108864" in guard}, {"surrogate_refused": True, "for_code_points": True, "utf8_widths": True, "frozen_cap": True})

        workspace = "/home/runner/work/p196-algorithm/p196-algorithm"
        js_env, js_roles = decoder_data(decoder)
        py_env, py_roles, py_limits = producer_data(producer, workspace)
        root = "/workspace/scratch/41adaf5a294f"
        directory = root + "/native_acceptance_cache_trace/elaboration_repair1_compile"
        state, staging, attempt = directory + "/hosted_first_compile", "/tmp/p196_native_acceptance_cache_trace_elaboration_repair1_compile_staging/NativeAcceptanceCacheTrace/attempt_0001", directory + "/compile_history/NativeAcceptanceCacheTrace/attempt_0001"
        package = workspace + "/reproduction/actual196_native_acceptance_cache_trace_41ada/elaboration_repair1_compile"
        expected_roles = [
            ["coordinator_failure", package + "/execution_evidence/failure.json", workspace],
            ["restoration_driver_log", state + "/restoration_driver.log", root],
            ["restoration_failure", state + "/restoration_failure.json", root],
            ["restoration_started", state + "/restoration_started.json", root],
            ["runtime_restoration_log", state + "/runtime_restoration.log", root],
            ["runtime_layout_receipt", state + "/runtime_layout_receipt.json", root],
            ["download_receipt", state + "/download_receipt.json", root],
            ["restored_inputs", state + "/restored_inputs.json", root],
            ["native_runtime_failed", directory + "/hosted_runtime/NATIVE_RUNTIME_FAILED.json", root],
            ["native_runtime_ready", directory + "/hosted_runtime/NATIVE_RUNTIME_READY.json", root],
            ["new_source_installation_log", state + "/new_source_installation.log", root],
            ["compile_helper_log", state + "/compile_helper.log", root],
            ["compiler_stage_log", staging + "/compiler.log", staging],
            ["compiler_workspace_log", attempt + "/compiler.log", root],
            ["compiler_stage_started", staging + "/started.json", staging],
            ["compiler_stage_receipt", staging + "/receipt.json", staging],
            ["compiler_stage_mirrors", staging + "/mirrors.json", staging],
            ["compiler_workspace_receipt", attempt + "/receipt.json", root],
            ["compile_invocation", state + "/compile_invocation.json", root],
            ["installation_receipt", directory + "/first_compile_installation.json", root],
            ["compiler_stage_object", staging + "/module.olean", staging],
            ["compiler_stage_source_snapshot", staging + "/source.lean.snapshot", staging],
            ["compiled_only_report", state + "/compiled_only_report.json", root],
        ]
        check("exact fixed-role table lengths", [len(js_roles), len(py_roles), len(contract["fixed_roles"]), len(export["fixed_roles"]), contract["fixed_role_count"], export["fixed_role_count"]], [23] * 6)
        for i, (role, path, owned_root) in enumerate(expected_roles):
            wanted = {"role": role, "path": path}
            check("new role path and owned root " + role, {"decoder": js_roles[i], "producer": py_roles[i], "decoder_contract": contract["fixed_roles"][i], "export_contract": export["fixed_roles"][i]}, {"decoder": wanted, "producer": {**wanted, "owned_root": owned_root}, "decoder_contract": wanted, "export_contract": wanted})
        protocol = "p196-native-acceptance-cache-trace-elaboration-repair1-owned-original-stage-stdout-v1"
        result_schema = "p196-native-acceptance-cache-trace-elaboration-repair1-owned-original-stage-stdout-decoding-v1"
        check("new protocol binds both sources and contracts", {"decoder_literal_count": decoder.count("v.schema==='" + protocol + "'"), "producer_literal_count": producer.count("'schema': '" + protocol + "'"), "contract": contract["protocol"], "export_contract": export["protocol"]}, {"decoder_literal_count": 1, "producer_literal_count": 1, "contract": protocol, "export_contract": protocol})
        check("new result schema binds source and contract", {"source_literal_count": decoder.count("return {schema:'" + result_schema + "'"), "contract": contract["decoded_result_schema"]}, {"source_literal_count": 1, "contract": result_schema})
        decoder_limits = {name: int(re.search(pattern, decoder).group(1)) for name, pattern in {"maximum_original_log_utf8_bytes": r"MAX_ORIGINAL_LOG_UTF8_BYTES=(\d+)", "maximum_file_bytes": r"v\.maximum_file_bytes===(\d+)", "maximum_total_bytes": r"v\.maximum_total_bytes===(\d+)", "chunk_bytes": r"v\.chunk_bytes===(\d+)"}.items()}
        expected_limits = {"maximum_original_log_utf8_bytes": 67108864, "maximum_file_bytes": 2097152, "maximum_total_bytes": 8388608, "chunk_bytes": 3072}
        check("decoder and both metadata bound values", {"decoder": decoder_limits, "contract": {k: contract[k] for k in expected_limits}, "export_contract": {k: export[k] for k in expected_limits}}, {"decoder": expected_limits, "contract": expected_limits, "export_contract": expected_limits})
        check("producer constants bind the same frozen limits", py_limits, {"MAX_FILE_BYTES": 2097152, "MAX_TOTAL_BYTES": 8388608, "CHUNK_BYTES": 3072})
        check("producer current package declaration matches current contract prefix", py_env["PACKAGE"], contract["hosted_prefix"])

        bindings = [
            ["decoder", contract["decoder"], rows[decoder_path]],
            ["producer", contract["producer"], rows[producer_path]],
            ["export contract", contract["export_contract"], rows["stdout_export_contract.json"]],
            ["hosted plan", contract["hosted_plan"], rows["plan.json"]],
            ["accepted decoder review", contract["accepted_decoder_review"], aliases["accepted_reviews/independent_owned_decoder_review.json"]],
            ["source request decoder", request["decoder"], rows[decoder_path]],
            ["source request producer", request["producer"], rows[producer_path]],
            ["source request contract", request["contract"], rows["owned_decoder/binding_contract.json"]],
            ["source request derivation", request["derivation"], rows[by_program[decoder_path]["derivation_path"]]],
        ]
        for name, actual_pin, expected_pin in bindings:
            check("current decoder metadata binding " + name, descriptor(actual_pin), descriptor(expected_pin))
        check("current decoder mathematical source is the separately accepted repair", contract["source_subject"], {"commit": "55fad87143d7cd0fe4d85c64d5f539a6b3f41c70", "bytes": 19540, "sha256": "aa5bd3cb33f0d76e14697706fe5b1be9377ad5b063e15b23e34928fc36cd0964", "git_blob": "93dbe7c5239e0651fb818ee9e87e5d7e4648dc53"})
        actual_names = ["actual_source_commit", "actual_run_id", "actual_job_id", "actual_attempt", "actual_log_sha256", "actual_log_bytes", "actual_artifact_id", "actual_artifact_sha256", "actual_binding_review"]
        actual_null = all(contract[name] is None for name in actual_names)
        check("future actual tuple remains unbound", {name: contract[name] for name in actual_names}, {name: None for name in actual_names})
        check("Root once-only intake and separate actual-binding gate", {name: contract[name] for name in ["original_log_acquisition_limit", "decoder_invocation_limit", "original_intake_owner", "actual_binding_required_before_any_intake", "independent_decoder_source_review", "independent_operations_source_review", "source_only", "execution_authorized", "P196"]}, {"original_log_acquisition_limit": 1, "decoder_invocation_limit": 1, "original_intake_owner": "Root", "actual_binding_required_before_any_intake": True, "independent_decoder_source_review": None, "independent_operations_source_review": None, "source_only": True, "execution_authorized": False, "P196": "UNRESOLVED"})
        prior = data("reference/repair1_source/original_failure_binding.json")
        check("closed original metadata binding is exact", {"path": contract["closed_prior_failure_binding"]["path"], "sha256": contract["closed_prior_failure_binding"]["sha256"], "bytes": contract["closed_prior_failure_binding"]["bytes"]}, {k: rows["reference/repair1_source/original_failure_binding.json"][k] for k in ["path", "sha256", "bytes"]})
        check("closed original tuple is preserved and distinct", {"source_commit": prior["source_commit"], "run_id": prior["run_id"], "job_id": prior["job_id"], "attempt": prior["attempt"], "original_intake_closed": prior["original_intake_closed"], "original_log_requests": prior["original_log_requests"], "decoder_invocations": prior["decoder_invocations"], "original_artifact_reads": prior["original_artifact_reads"], "current_source_distinct": prior["source_commit"] != contract["source_subject"]["commit"]}, {"source_commit": "1bb6ea831ce05ef851d9ebc5e0ea54cb33118ece", "run_id": 51999622099, "job_id": 160776532621, "attempt": 1, "original_intake_closed": True, "original_log_requests": 1, "decoder_invocations": 1, "original_artifact_reads": 0, "current_source_distinct": True})

        function_names = re.findall(r"^function (decodeNative[A-Za-z0-9_]+)\(log\) \{", decoder, re.M)
        check("single new decoder entry point", function_names, ["decodeNativeAcceptanceCacheTraceElaborationRepair1OwnedCompileDiagnostics"])
        fields = {
            "status": "PASS_NATIVE_ACCEPTANCE_CACHE_TRACE_ELABORATION_REPAIR1_OWNED_COMPILE_STDOUT_DECODER_SOURCE",
            "decoder_function": function_names[0],
            "decoder_sha256": rows[decoder_path]["sha256"],
            "decoder_bytes": len(decoder.encode()),
            "producer_sha256": rows[producer_path]["sha256"],
            "contract_sha256": rows["owned_decoder/binding_contract.json"]["sha256"],
            "fixed_roles": len(js_roles),
            **decoder_limits,
            "whole_input_bound_before_split_and_json": guard_before_parsing,
            "unpaired_surrogates_refused": unpaired_refused,
            "unchanged_helpers": sum(helper_passes[:5]),
            "all_actual_fields_null": actual_null,
            "decoder_evaluations": 0,
            "decoder_invocations": 0,
            "fixture_calls": 0,
            "source_only": True,
            "execution_authorized": False,
        }
        check("required current decoder consumer field set", sorted(fields), sorted(peer["required_decoder_review_fields"]))
        check("source decoder request and postpublication peer request agree", request["required_review_fields"], peer["required_decoder_review_fields"])
        for name, value in fields.items():
            check("current decoder consumer field " + name, value, peer["required_decoder_review_fields"][name])

        failures = [record for record in records if record["status"] != "PASS"]
        result = {
            "schema": "p196-independent-cache-trace-repair1-decoder-producer-delta-comparisons-v1",
            "status": "PASS_NEW_DECODER_PRODUCER_SOURCE_DELTA" if not failures else "FAIL_NEW_DECODER_PRODUCER_SOURCE_DELTA",
            "reviewed_commit": peer["reviewed_source_commit"],
            "reviewed_tree": peer["root_tree"],
            "reviewed_owned_tree": peer["source_tree"],
            "records": records,
            "summary": {"total": len(records), "passed": len(records) - len(failures), "failed": len(failures)},
            "observed_consumer_fields": fields,
            "new_program_derivatives": {"decoder_operations": 6, "decoder_substitutions": 6, "producer_operations": 4, "producer_substitutions": 4, "new_intermediate_raws": intermediate_rows},
            "adopted_parent_review": {"commit": "e4e75062621ebfaaf3dae6db9c78d7530e7bb7b1", **descriptor(aliases["accepted_reviews/independent_owned_decoder_review.json"])},
            "parent_812_and_431_replays": 0,
            "current_author_340_replays": 0,
            "current_publication_227_replays": 0,
            "input_raw_identity_hashes_by_delegate": 0,
            "new_intermediate_identity_hashes": len(intermediate_rows),
            "subject_calls": 0, "decoder_evaluations": 0, "decoder_invocations": 0, "producer_calls": 0, "fixture_calls": 0, "runtime_calls": 0,
            "compiler_calls": 0, "proof_calls": 0, "original_calls": 0, "provider_calls": 0, "accepted_validator_replays": 0, "author_validator_calls": 0, "ref_mutations": 0, "activation_calls": 0,
            "source_only": True, "execution_authorized": False, "P196": "UNRESOLVED",
        }
        (out / "comparison_result.json").write_text(encode_json(result))
        observations = {
            "schema": "p196-independent-cache-trace-repair1-decoder-source-observations-v1",
            "source_blockers": [{"id": r["id"], "name": r["name"]} for r in failures],
            "source_findings_resolved": not failures,
            "scope_notes": [
                "The five helper functions and the separate 566-byte whole-input guard are unchanged accepted spans. No decoder or producer was evaluated.",
                "The 10 new literal operations alter only package/root/staging strings, protocol/result schema literals and the decoder entry-point name. Entire forward and inverse byte comparisons cover the remaining program source.",
                "The precommit decoder contract has hosted_source_commit null; the exact postpublication peer request supplies immutable source commit 9856103a72eda92b0d71a9c72c93ad390d2cc312. The candidate review binds that exact source while leaving actual future execution fields null.",
                "The old source review findings remain accepted historical observations. This delegate does not reopen the old validators or original intake.",
                "Raw source/path custody and immutable publication remain the main reviewer's responsibility; this delegate adopts the main frozen input descriptors without duplicate hashes."
            ],
            "accepted_historical_findings": accepted["findings"],
            "source_only": True, "execution_authorized": False,
        }
        (out / "observations.json").write_text(encode_json(observations))
        input_ref = {
            "schema": "p196-independent-cache-trace-repair1-decoder-delta-inputs-v1",
            "snapshot_index": str(snapshot / "inputs/input_index.json"),
            "raw_custody_owner": "/root/factored_ops_audit",
            "reviewed_source_commit": peer["reviewed_source_commit"],
            "rows": sorted(used.values(), key=lambda row: row["alias"]),
            "input_identity_hashes_replayed_by_delegate": 0,
            "checker_scope": [decoder_path, producer_path, "new fixed-role/protocol/metadata bindings", "unchanged helper and guard spans"],
            "excluded_main_scope": ["six other program derivatives", "raw/path/provider custody", "20 operations dispatch consumers", "restoration/protection/checkout maps", "actual dependency controls"],
            "source_only": True,
        }
        (out / "input_references.json").write_text(encode_json(input_ref))
        candidate = {
            "schema": "p196-independent-cache-trace-elaboration-repair1-owned-decoder-source-review-v1",
            "reviewer": "/root/factored_ops_audit/cache_trace_decoder_delta",
            **fields,
            "reviewed_commit": peer["reviewed_source_commit"], "reviewed_tree": peer["root_tree"], "reviewed_owned_tree": peer["source_tree"], "reviewed_prefix": peer["source_prefix"],
            "hosted_source_commit": peer["reviewed_source_commit"],
            "source_manifest": peer["pins"]["source_manifest"], "hosted_plan": peer["pins"]["plan"],
            "operations_request": peer["pins"]["review_request"],
            "decoder": {"path": decoder_path, **descriptor(rows[decoder_path])},
            "producer": {"path": producer_path, **descriptor(rows[producer_path])},
            "decoder_contract": {"path": "owned_decoder/binding_contract.json", **descriptor(rows["owned_decoder/binding_contract.json"])},
            "decoder_request": {"path": "owned_decoder/review_request.json", **descriptor(rows["owned_decoder/review_request.json"])},
            "stdout_export_contract": {"path": "stdout_export_contract.json", **descriptor(rows["stdout_export_contract.json"])},
            "required_consumer_fields": len(fields),
            "direct_derivations": [by_program[decoder_path], by_program[producer_path]],
            "whole_input_guard": next(s for s in helper_metadata["spans"] if s["name"] == "whole_input_utf8_guard"),
            "current_source_subject": contract["source_subject"],
            "accepted_parent_source": "541787689f498659ccad891c61a189a95e0f5f2e",
            "accepted_parent_review": result["adopted_parent_review"],
            "new_comparisons": result["summary"],
            "comparison_result": identity((out / "comparison_result.json").read_bytes()),
            "comparison_source": identity(Path(__file__).read_bytes()),
            "input_references": identity((out / "input_references.json").read_bytes()),
            "observations": identity((out / "observations.json").read_bytes()),
            "findings": observations["source_blockers"],
            "adopted_historical_findings": accepted["findings"],
            "raw_custody_owner": "/root/factored_ops_audit", "raw_custody_checked_by_this_delegate": False,
            "main_review_composition_required": True, "published_by_this_delegate": False,
            "original_intake_owner": "Root", "activation_owner": "Root", "original_log_acquisition_limit": 1, "decoder_invocation_limit": 1,
            "actual_binding_required_before_any_intake": True, "source_review_grants_intake_permission": False,
            **{name: None for name in actual_names},
            "actual_compile_receipt": None, "actual_object": None,
            "target_compiled": False, "full_kernel_acceptance": False, "proof_acceptance": False,
            "producer_calls": 0, "subject_calls": 0, "compiler_calls": 0, "proof_calls": 0, "runtime_calls": 0, "original_calls": 0, "provider_calls": 0, "accepted_validator_replays": 0, "author_validator_calls": 0, "completed_comparisons_replayed": 0, "ref_mutations": 0, "activation_calls": 0,
            "P196": "UNRESOLVED",
        }
        if failures:
            candidate["status"] = "BLOCKED_NEW_DECODER_SOURCE_COMPARISON_FINDINGS"
        (out / "decoder_review_candidate.json").write_text(encode_json(candidate))
        readme = "# CacheTrace repair1 delegated decoder source review\n\nThis directory preserves the new independent decoder/producer source comparison method, its exact input references, streamed records, completed result, derived intermediate text bodies, and candidate review. It is local support for the main independent operations review and has not been published by this delegate.\n\nOnly source text, JSON metadata, declared byte offsets, and literal path expressions were compared. The subject decoder and producer were never imported or evaluated. Original evidence was not acquired. The accepted old reviews and author 340/publication 227 records were not replayed.\n\nThe two reviewed direct program derivatives contain 10 literal operations and 10 substitutions. Eight newly generated intermediate text bodies are retained with standard byte identities; the already frozen input source hashes were adopted from the main reviewer rather than recomputed. The completed source comparison record must not be rerun. Any future correction must preserve this result and add a narrow delta.\n\nThe main reviewer must bind raw custody, compose the independent operations review, and publish every file in this directory. Root retains future activation and original-intake ownership. All current execution identities remain null. P196 remains UNRESOLVED.\n"
        (out / "README.md").write_text(readme)
        log.close()
        inventory = {"schema": "p196-independent-cache-trace-repair1-decoder-local-artifact-inventory-v1", "directory": str(out), "files": [{"path": str(path.relative_to(out)), **identity(path.read_bytes())} for path in sorted(out.rglob("*")) if path.is_file() and path.name != "artifact_inventory.json"], "inventory_excludes_itself": True, "source_only": True, "published_by_this_delegate": False, "main_publication_required": True}
        (out / "artifact_inventory.json").write_text(encode_json(inventory))
        print(encode_json({"summary": result["summary"], "failures": observations["source_blockers"], "candidate": identity((out / "decoder_review_candidate.json").read_bytes()), "inventory": identity((out / "artifact_inventory.json").read_bytes()), "files": len(inventory["files"]) + 1}))
    except Exception as exc:
        log.close()
        failure = {"schema": "p196-independent-decoder-new-comparison-execution-error-v1", "exception_type": type(exc).__name__, "error": str(exc), "traceback": traceback.format_exc(), "completed_records": len(records), "completed_passes": sum(r["status"] == "PASS" for r in records), "completed_failures": sum(r["status"] == "FAIL" for r in records), "records_preserved": "comparison_records.jsonl", "old_checks_replayed": 0, "subject_calls": 0, "source_only": True}
        (out / "comparison_error.json").write_text(encode_json(failure))
        print(encode_json(failure))
        raise


if __name__ == "__main__":
    main()
