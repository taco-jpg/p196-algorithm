import base64, gzip, hashlib, io, json, math, os, pathlib, re, sys, time

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def pin_bytes(data):
    return {
        "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
        "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
    }

def verify_bytes(data, expected, label):
    actual = pin_bytes(data)
    for key in ("bytes", "sha256", "git_blob"):
        if key in expected:
            require(actual[key] == expected[key], label + ": " + key + " mismatch")
    return actual

def strict_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, "duplicate JSON key")
            result[key] = value
        return result
    return json.loads(raw, object_pairs_hook=pairs)

def bounded_gzip(data, expected):
    with gzip.GzipFile(fileobj=io.BytesIO(data), mode="rb") as stream:
        raw = stream.read(expected["bytes"] + 1)
        require(len(raw) == expected["bytes"], "gzip output size mismatch")
        require(stream.read(1) == b"", "gzip output overflow")
    verify_bytes(raw, expected, "decompressed original")
    return raw

def decode_object(transport, data, module, expected, expected_source):
    verify_bytes(data, transport["pin"], "original object transport")
    kind = transport["kind"]
    if kind == "raw":
        raw = data
    elif kind == "gzip":
        raw = bounded_gzip(data, expected)
    else:
        require(kind == "envelope", "unknown object encoding")
        spec = transport["envelope"]
        envelope = strict_json(data)
        require(envelope["schema"] == spec["schema"], "object envelope schema")
        require(envelope["module"] == module, "object envelope module")
        require(envelope["encoding"] == spec["encoding"], "object envelope encoding")
        original = envelope if spec["original_field"] is None else envelope[spec["original_field"]]
        require(all(original[k] == expected[k] for k in ("bytes", "sha256", "git_blob")),
                "object envelope original pin")
        if "source" in envelope:
            require(all(envelope["source"].get(k) == expected_source[k]
                        for k in ("bytes", "sha256", "git_blob")), "object envelope source pin")
        encoded = envelope[spec["content_field"]]
        require(isinstance(encoded, str), "object payload type")
        binary = base64.b64decode(encoded, validate=True)
        if spec["encoding"] == "base64":
            raw = binary
        else:
            require(spec["encoding"] in ("base64-gzip", "gzip+base64"), "compressed encoding")
            verify_bytes(binary, spec["compressed"], "original compressed object")
            raw = bounded_gzip(binary, expected)
    verify_bytes(raw, expected, "original object")
    return raw

def audit_axioms(text, module, commands):
    pattern = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                         re.MULTILINE)
    records = []
    for match in pattern.finditer(text):
        axioms = [] if match.group(2) is None else [x.strip() for x in match.group(2).split(",") if x.strip()]
        require(set(axioms) <= ALLOWED_AXIOMS, "unapproved axiom")
        records.append({"declaration": match.group(1), "axioms": axioms})
    require(len(records) == len(commands), "axiom-print count")
    namespace = module.removeprefix("P196.")
    for record, command in zip(records, commands):
        expected = command if command.startswith((namespace + ".", "W20ScalarT240.")) else namespace + "." + command
        name = record["declaration"]
        require(name == expected or name.endswith("." + expected), "axiom declaration identity")
    return records

ROOT = pathlib.Path("/workspace/scratch/494839441414/runtime_native195_partial_group_parser_20261226")
INPUT = ROOT / "MATERIALIZED_GROUPS01"
OUTPUT = ROOT / "QUALIFIED_OBJECTS01"
MANIFEST = pathlib.Path("/workspace/scratch/494839441414/runtime_native195_intake_51993351261/RESTORATION.json")
MANIFEST_PIN = {"git_blob":"e5b04abce6bab93c4e7291b336f759659f3e794c","bytes":1440703,"sha256":"f4c8d388e108a9fd4518e8539723f9ba089fbe3543b7deaa258f9734f7240e42"}
EXTRACTION_PIN = {"git_blob":"cfffdc9c5e81c9b285630986f7b3fda988a3a774","bytes":483441,"sha256":"73676259f8995b78b4c6886226e4113a32046c960ce80f25c733d1a9a1638069"}
ORIGINAL_LOG_PIN = {"git_blob":"6a1d251a6af180e9e2cb91afc80cfc5859d6694b","bytes":25068666,"sha256":"fe9c357b3ed4aa39c73096c17d9aedaa5b7b8c55a925f5aa904fe243fa3afe8e"}
WORK = "/home/runner/work/_temp/p196-five-roots-next-column-source-work"
START = time.monotonic()
OBSERVED = []
def remaining():
    require(time.monotonic() - START <= 120, "raw verification 120-second deadline")
def read_exact(path, expected):
    remaining()
    require(path.is_file() and not path.is_symlink(), "regular retained input")
    data = path.read_bytes()
    verify_bytes(data, expected, "complete retained input")
    remaining()
    return data
def save(path, data):
    remaining()
    destination = OUTPUT / path
    destination.parent.mkdir(parents=True, exist_ok=True)
    with destination.open("xb") as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())
    expected = pin_bytes(data)
    verify_bytes(destination.read_bytes(), expected, "new retained copy readback")
    destination.chmod(0o444)
    remaining()
    return {"path": path, **expected}
def save_json(path, value):
    return save(path, (json.dumps(value, indent=2) + "\n").encode())
def main():
    manifest = strict_json(read_exact(MANIFEST, MANIFEST_PIN))
    extraction = strict_json(read_exact(INPUT / "RESULT.json", EXTRACTION_PIN))
    require(extraction["status"] == "COMPLETE_GROUP_BYTES_AUTHENTICATED_WITHOUT_FINAL_RESULT", "completed-group extraction")
    require(extraction["original_log"] == ORIGINAL_LOG_PIN and extraction["manifest"] == MANIFEST_PIN, "original provenance pins")
    require(extraction["original_final_result_present"] is False and extraction["proof_or_object_acceptance"] is False, "no fabricated final result")
    subjects = manifest["subjects"]
    require(len(subjects) == 195 and [s["invocation_order"] for s in subjects] == list(range(195)), "exact frozen subject order")
    names = {s["module"] for s in subjects}
    require(len(names) == 195, "unique source subjects")
    old = {r["module"] for r in manifest["foundation_bundle"]["selected"]} | {r["module"] for r in manifest["original_objects"]}
    require(len(old) == 209 and not old.intersection(names), "209 original imports distinct from subjects")
    groups = {}
    for group in extraction["groups"]:
        require(group["module"] in names, "known extracted group")
        key = (group["module"], group["kind"])
        require(key not in groups, "unique extracted group")
        require(group["file"]["git_blob"] == group["whole"]["git_blob"] and
                group["file"]["bytes"] == group["whole"]["bytes"] and
                group["file"]["sha256"] == group["whole"]["sha256"], "saved group and whole pin")
        groups[key] = group
    require(len(groups) == 199, "exact authenticated group count")
    selected = [s for s in subjects if (s["module"], "original_object_envelope") in groups]
    require(len(selected) == 57, "exact complete envelope count")
    OUTPUT.mkdir()
    save_json("STARTED.json", {"schema":"p196-native195-recovered-original-object-verification-start-v1",
        "manifest":MANIFEST_PIN,"completed_group_extraction":EXTRACTION_PIN,"original_log":ORIGINAL_LOG_PIN,
        "source_driver":pin_bytes(pathlib.Path(__file__).read_bytes()),"selected_modules":[s["module"] for s in selected],
        "source_or_Lean_invocations":0,"original_network_requests":0,"object_installations":0})
    with (OUTPUT / "PROGRESS.jsonl").open("x") as progress:
        for subject in selected:
            remaining()
            module = subject["module"]
            require(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)+", module) is not None, "confined module")
            eg = groups[(module, "original_object_envelope")]
            require(eg["file"]["path"] == "groups/" + module + "/ORIGINAL_OBJECT.json", "exact envelope relative path")
            envelope_data = read_exact(INPUT / eg["file"]["path"], eg["whole"])
            envelope = strict_json(envelope_data)
            require(set(envelope) == {"schema","module","source","original_object","encoding","compressed_bytes",
                "compressed_sha256","data","execution","old_object_recompiled","canonical_acceptance",
                "inherited_research_distribution_qualification_preserved"}, "exact original envelope fields")
            require(envelope["schema"] == "p196-cp114-original-official-object-v1" and envelope["module"] == module, "original envelope ownership")
            require(envelope["source"] == subject["source"] and envelope["encoding"] == "gzip+base64", "exact frozen source and encoding")
            require(envelope["old_object_recompiled"] is False and envelope["canonical_acceptance"] is False and
                    envelope["inherited_research_distribution_qualification_preserved"] is True, "original qualifications preserved")
            expected = envelope["original_object"]
            require(set(expected) == {"bytes","sha256","git_blob"} and type(expected["bytes"]) is int and
                    0 < expected["bytes"] <= 67108864 and re.fullmatch(r"[a-f0-9]{40}", expected["git_blob"]) and
                    re.fullmatch(r"[a-f0-9]{64}", expected["sha256"]), "bounded original object pin")
            require(type(envelope["compressed_bytes"]) is int and 0 < envelope["compressed_bytes"] <= 8*1024*1024 and
                    isinstance(envelope["data"], str) and len(envelope["data"]) <= 8*1024*1024, "bounded original compressed payload")
            execution = envelope["execution"]
            require(set(execution) == {"command","returncode","termination","elapsed_seconds","user_seconds",
                "system_seconds","peak_rss_kib","stdout","stderr","wall_limit_seconds","address_space_limit_bytes"}, "exact original execution fields")
            relative = module.replace(".", "/")
            require(execution["command"] == [WORK + "/toolchain/lean-4.19.0-linux/bin/lean","-j1","-o",
                    WORK + "/new-lib/" + relative + ".olean",relative + ".lean"], "exact original Lean invocation command")
            require(execution["returncode"] == 0 and execution["termination"] is None, "original process completed successfully")
            require(execution["wall_limit_seconds"] == 1200 and execution["address_space_limit_bytes"] == 6442450944, "original unchanged resource bounds")
            for key in ("elapsed_seconds","user_seconds","system_seconds","peak_rss_kib"):
                require(isinstance(execution[key], (int,float)) and not isinstance(execution[key], bool) and
                        math.isfinite(execution[key]) and execution[key] >= 0, "finite original execution metric")
            logs = {}
            for kind in ("stdout","stderr"):
                g = groups[(module,kind)]
                basename = "STDOUT.txt" if kind == "stdout" else "STDERR.txt"
                require(g["file"]["path"] == "groups/" + module + "/" + basename, "exact diagnostic relative path")
                require(execution[kind] == g["whole"], "original process and retained diagnostic pins")
                logs[kind] = read_exact(INPUT / g["file"]["path"], g["whole"])
            compressed = base64.b64decode(envelope["data"], validate=True)
            require(base64.b64encode(compressed).decode() == envelope["data"], "canonical original compressed encoding")
            compressed_pin = verify_bytes(compressed, {"bytes":envelope["compressed_bytes"],"sha256":envelope["compressed_sha256"]}, "original compressed payload")
            transport = {"kind":"envelope","pin":eg["whole"],"envelope":{"schema":envelope["schema"],"encoding":envelope["encoding"],
                "original_field":"original_object","content_field":"data","compressed":compressed_pin}}
            raw = decode_object(transport,envelope_data,module,expected,subject["source"])
            raw_file = save("objects/" + module + ".olean.bin",raw)
            compressed_file = save("objects/" + module + ".olean.gz",compressed)
            audit = audit_axioms(logs["stdout"].decode("utf-8"), module, subject["axiom_commands"])
            record = {"module":module,"source":subject["source"],"prior_status":subject["prior_status"],
                "status":"ORIGINAL_PROCESS_RAW_OBJECT_AND_PRINTED_AXIOMS_REVALIDATED",
                "original_controller_final_subject_status":"UNAVAILABLE_NO_FINAL_RESULT",
                "original_envelope":eg["whole"],"original_object":expected,"original_compressed":compressed_pin,
                "raw_file":raw_file,"compressed_file":compressed_file,"execution":execution,"axioms":audit,
                "expected_axiom_commands":subject["axiom_commands"],"imports":manifest["imports"][module],
                "bounded_raw_verification_completed":True,"source_or_Lean_invocations":0,"object_installations":0,
                "canonical_acceptance":False,"inherited_research_distribution_qualification_preserved":True,
                "provenance":"Authenticated hosted controller and exact source pin in original envelope; global final toolchain/restoration receipts unavailable"}
            OBSERVED.append(record)
            progress.write(json.dumps(record, sort_keys=True) + "\n")
            progress.flush()
            os.fsync(progress.fileno())
            remaining()
    available = set(old)
    for record in OBSERVED:
        required = set(record["imports"]).intersection(names)
        record["recovered_new_dependencies"] = sorted(required.intersection(available))
        record["missing_recovered_new_dependencies"] = sorted(required - available)
        record["dependency_restoration_ready"] = not record["missing_recovered_new_dependencies"]
        if record["dependency_restoration_ready"]:
            available.add(record["module"])
    result = {"schema":"p196-native195-recovered-original-object-independent-revalidation-v1",
        "status":"COMPLETE_57_ORIGINAL_OBJECTS_REVALIDATED" if len(OBSERVED)==57 else "INCOMPLETE",
        "manifest":MANIFEST_PIN,"completed_group_extraction":EXTRACTION_PIN,"original_log":ORIGINAL_LOG_PIN,
        "driver":pin_bytes(pathlib.Path(__file__).read_bytes()),"objects":OBSERVED,"object_count":len(OBSERVED),
        "raw_bytes":sum(r["original_object"]["bytes"] for r in OBSERVED),
        "printed_axiom_records":sum(len(r["axioms"]) for r in OBSERVED),
        "dependency_ready_count":sum(r["dependency_restoration_ready"] for r in OBSERVED),
        "prior_unknown_histories_preserved":[s for s in subjects if s["prior_status"]=="UNKNOWN"],
        "original_final_result_present":False,"original_aggregate_outcome":"UNAVAILABLE_NO_FINAL_RESULT",
        "global_original_toolchain_and_restoration_receipts":"UNAVAILABLE_IN_RECOVERED_LOG",
        "canonical_acceptance":False,"original_import_qualifications":"UNCHANGED_AS_BOUND_BY_EXACT_MANIFEST",
        "source_or_Lean_invocations":0,"original_network_requests":0,"object_installations":0,
        "elapsed_seconds":time.monotonic()-START}
    remaining()
    save_json("RESULT.json",result)
    remaining()
    print(json.dumps({"status":result["status"],"objects":len(OBSERVED),"raw_bytes":result["raw_bytes"],
        "printed_axiom_records":result["printed_axiom_records"],"dependency_ready":result["dependency_ready_count"],
        "canonical_acceptance":False,"source_or_Lean_invocations":0}))
if __name__ == "__main__":
    try:
        main()
    except BaseException as error:
        if OUTPUT.is_dir():
            try:
                with (OUTPUT / "FAILURE.json").open("x") as stream:
                    json.dump({"schema":"p196-native195-recovered-original-object-verification-failure-v1",
                        "error":repr(error),"completed_records":OBSERVED,"original_final_result_present":False,
                        "canonical_acceptance":False,"source_or_Lean_invocations":0,"original_network_requests":0},stream,indent=2)
                    stream.write("\n")
            except BaseException:
                pass
        raise
