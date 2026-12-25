import hashlib, io, json, os, pathlib, stat, zipfile

ROOT = pathlib.Path("/tmp/p196_compact_repair1_original_intake_51834679383")
ARCHIVE = ROOT / "original_artifact.zip"
EXPECTED_SHA = "29023f3a64540cadb7393aec70d9387738ca7183109fbfbbb33bfb4d344e21ad"
EXPECTED_BYTES = 6696560
STAGE_MARKER = "/profile_compact_transition_separator/repair1_verification/stages/00_ProfileCompactTransitionSeparator/"
MAX_MEMBERS = 4096
MAX_TOTAL = 512 * 1024 * 1024
MAX_MEMBER = 64 * 1024 * 1024
MAX_SELECTED = 8 * 1024 * 1024
SELECT_NAMES = {"official_wrapper.log", "run_first_replay.py", "AxiomAudit.lean", "official_kernel_replay.log", "imported_axiom_audit.log"}

def dump(path, value):
    with path.open("x", encoding="utf-8") as output:
        json.dump(value, output, indent=2)
        output.write("\n")

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

started = ROOT / "archive_intake_started.json"
dump(started, {"schema":"p196-compact-repair1-original-diagnostic-intake-v1","status":"STARTED","artifact_id":17867569133,"run_id":51834679383,"source_commit":"c3e49d72d80b7e64ad46624290da422532ba4418","archive_open_limit":1,"proof_calls":0,"original_log_reads":0,"original_decoder_calls":0})
try:
    data = ARCHIVE.read_bytes()
    require(len(data) == EXPECTED_BYTES and hashlib.sha256(data).hexdigest() == EXPECTED_SHA, "Exact original archive digest and size")
    readable = ROOT / "p196_compact_transition_separator_repair1_original_51834679383.zip"
    os.link(ARCHIVE, readable)
    inventory = []
    selected = []
    with zipfile.ZipFile(io.BytesIO(data), "r") as archive:
        entries = archive.infolist()
        require(len(entries) <= MAX_MEMBERS, "Archive member bound")
        seen = set()
        total = 0
        for entry in entries:
            name = entry.filename
            pure = pathlib.PurePosixPath(name)
            require(name and not name.startswith("/") and "\\" not in name and "\x00" not in name, "Safe relative archive name")
            require(all(x not in ("", ".", "..") for x in pure.parts), "No path traversal")
            require(str(pure) == name.rstrip("/"), "Canonical archive path")
            require(name not in seen, "Unique archive member name")
            seen.add(name)
            require(not (entry.flag_bits & 1), "No encrypted member")
            require(not stat.S_ISLNK(entry.external_attr >> 16), "No symlink extraction")
            require(entry.file_size <= MAX_MEMBER, "Individual uncompressed member bound")
            total += entry.file_size
            require(total <= MAX_TOTAL, "Total uncompressed bound")
            row = {"path":name,"bytes":entry.file_size,"compressed_bytes":entry.compress_size,"crc32":format(entry.CRC,"08x"),"compression":entry.compress_type,"directory":entry.is_dir()}
            inventory.append(row)
            marked = STAGE_MARKER in "/" + name
            suffix = "/" + name
            official_json = marked and ("/official_gate/invocations/" in suffix or "/official_gate/transport_kernel_verification/" in suffix) and pure.name.endswith(".json")
            if marked and not entry.is_dir() and (pure.name in SELECT_NAMES or official_json):
                selected.append(entry)
        dump(ROOT / "original_archive_inventory.json", {"schema":"p196-original-archive-directory-inventory-v1","archive_sha256":EXPECTED_SHA,"archive_bytes":EXPECTED_BYTES,"member_count":len(entries),"total_uncompressed_bytes":total,"members":inventory,"archive_opens":1,"all_paths_validated":True,"body_reads_before_inventory":0})
        require(any(pathlib.PurePosixPath(x.filename).name == "official_wrapper.log" for x in selected), "Original owned wrapper failure log is present")
        require(sum(x.file_size for x in selected) <= MAX_SELECTED, "Selected original diagnostic byte bound")
        bodies = []
        target = ROOT / "selected_original"
        target.mkdir(exist_ok=False)
        for index, entry in enumerate(selected):
            payload = archive.read(entry)
            require(len(payload) == entry.file_size, "Exact selected original member length")
            path = target / (str(index).zfill(2) + "_" + pathlib.PurePosixPath(entry.filename).name)
            with path.open("xb") as output:
                output.write(payload)
            bodies.append({"original_path":entry.filename,"local_path":str(path),"bytes":len(payload),"sha256":hashlib.sha256(payload).hexdigest()})
        dump(ROOT / "archive_intake_receipt.json", {"schema":"p196-compact-repair1-original-diagnostic-intake-v1","status":"PASS_EXACT_ORIGINAL_DIAGNOSTIC_CUSTODY_ONLY","artifact_id":17867569133,"run_id":51834679383,"source_commit":"c3e49d72d80b7e64ad46624290da422532ba4418","archive_sha256":EXPECTED_SHA,"archive_bytes":EXPECTED_BYTES,"member_count":len(entries),"total_uncompressed_bytes":total,"selected":bodies,"archive_opens":1,"original_log_reads":0,"original_decoder_calls":0,"proof_calls":0,"original_zip_preserved":True})
    print(json.dumps({"status":"PASS_EXACT_ORIGINAL_DIAGNOSTIC_CUSTODY_ONLY","members":len(entries),"selected":bodies}))
except BaseException as error:
    dump(ROOT / "archive_intake_failure.json", {"status":"FAILED_OR_UNKNOWN_NO_AUTOMATIC_RETRY","error_class":type(error).__name__,"message":str(error),"archive_opens_at_most":1,"proof_calls":0})
    raise
