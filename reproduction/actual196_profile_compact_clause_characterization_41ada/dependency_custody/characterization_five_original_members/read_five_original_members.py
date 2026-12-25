import hashlib, io, json, os, pathlib, stat, zipfile

ROOT = pathlib.Path("/tmp/p196_characterization_dependency_intake_51828614641")
ARCHIVE = ROOT / "original_artifact.zip"
EXPECTED_SHA = "4b4f90529846ce3fd5daf014483fa2c438fd11a0a2f2da09dc87ec4ab210d435"
EXPECTED_BYTES = 3531414
SELECT_SHA = {
    "workspace/scratch/41adaf5a294f/profile_separator_followup/fixed_batch/execution_context.json": "d67a0ac6a8bb2bf92235be2a9175a0c5bc6db877a314410d94f61202edd43fdd",
    "workspace/scratch/41adaf5a294f/profile_separator_followup/fixed_batch/stages/00_ProfileSeparatorCharacterization/harness/compile_new_module.py": "bc86898bf158d07ac94fca270863fa23e9f0811bcb662f0181d8798a76253c1c",
    "workspace/scratch/41adaf5a294f/profile_separator_followup/fixed_batch/stages/00_ProfileSeparatorCharacterization/harness/endpoint_plan.json": "24fa451ad6c1122a6f4b7816218d02cdcef9725f30b953a9259f9b2e15aa5865",
    "workspace/scratch/41adaf5a294f/profile_separator_followup/fixed_batch/stages/00_ProfileSeparatorCharacterization/harness/execution_inputs.json": "b3b0a8f7a2c17ba6c9b8b9418f8889ab0c373ed59278882936309472a719c664",
    "workspace/scratch/41adaf5a294f/profile_separator_followup/fixed_batch/stages/00_ProfileSeparatorCharacterization/harness/import_inventory.json": "a0fbd728129a948c079de2438fce244abac9139665f913f5cd5d3232ed4b2a23"
}
MAX_MEMBERS = 4096
MAX_TOTAL = 512 * 1024 * 1024
MAX_MEMBER = 64 * 1024 * 1024
MAX_SELECTED = 8 * 1024 * 1024

def dump(path, value):
    with path.open("x", encoding="utf-8") as output:
        json.dump(value, output, indent=2)
        output.write("\n")

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

started = ROOT / "archive_intake_started.json"
dump(started, {"schema":"p196-characterization-five-original-dependency-bodies-intake-v1","status":"STARTED","artifact_id":17865286849,"run_id":51828614641,"source_commit":"86c80616be24f31526e3551e3c542cfbf61dab7a","archive_open_limit":1,"proof_calls":0,"original_log_reads":0,"original_decoder_calls":0})
try:
    data = ARCHIVE.read_bytes()
    require(len(data) == EXPECTED_BYTES and hashlib.sha256(data).hexdigest() == EXPECTED_SHA, "Exact original archive digest and size")
    readable = ROOT / "p196_characterization_original_51828614641.zip"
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
            if name in SELECT_SHA and not entry.is_dir():
                selected.append(entry)
        dump(ROOT / "original_archive_inventory.json", {"schema":"p196-original-archive-directory-inventory-v1","archive_sha256":EXPECTED_SHA,"archive_bytes":EXPECTED_BYTES,"member_count":len(entries),"total_uncompressed_bytes":total,"members":inventory,"archive_opens":1,"all_paths_validated":True,"body_reads_before_inventory":0})
        require(len(selected) == 5 and {x.filename for x in selected} == set(SELECT_SHA), "Exactly the five pinned original members are present")
        require(sum(x.file_size for x in selected) <= MAX_SELECTED, "Selected original diagnostic byte bound")
        bodies = []
        target = ROOT / "selected_original"
        target.mkdir(exist_ok=False)
        for index, entry in enumerate(selected):
            payload = archive.read(entry)
            require(len(payload) == entry.file_size, "Exact selected original member length")
            require(hashlib.sha256(payload).hexdigest() == SELECT_SHA[entry.filename], "Exact original accepted protection digest")
            path = target / (str(index).zfill(2) + "_" + pathlib.PurePosixPath(entry.filename).name)
            with path.open("xb") as output:
                output.write(payload)
            bodies.append({"original_path":entry.filename,"local_path":str(path),"bytes":len(payload),"sha256":hashlib.sha256(payload).hexdigest()})
        dump(ROOT / "archive_intake_receipt.json", {"schema":"p196-characterization-five-original-dependency-bodies-intake-v1","status":"PASS_FIVE_ORIGINAL_CHARACTERIZATION_DEPENDENCY_BODIES","artifact_id":17865286849,"run_id":51828614641,"source_commit":"86c80616be24f31526e3551e3c542cfbf61dab7a","archive_sha256":EXPECTED_SHA,"archive_bytes":EXPECTED_BYTES,"member_count":len(entries),"total_uncompressed_bytes":total,"selected":bodies,"archive_opens":1,"original_log_reads":0,"original_decoder_calls":0,"proof_calls":0,"original_zip_preserved":True})
    print(json.dumps({"status":"PASS_FIVE_ORIGINAL_CHARACTERIZATION_DEPENDENCY_BODIES","members":len(entries),"selected":bodies}))
except BaseException as error:
    dump(ROOT / "archive_intake_failure.json", {"status":"FAILED_OR_UNKNOWN_NO_AUTOMATIC_RETRY","error_class":type(error).__name__,"message":str(error),"archive_opens_at_most":1,"proof_calls":0})
    raise
