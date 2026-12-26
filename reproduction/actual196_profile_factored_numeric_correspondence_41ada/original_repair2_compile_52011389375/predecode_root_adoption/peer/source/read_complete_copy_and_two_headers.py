import hashlib, json
from pathlib import Path

source = Path("/workspace/scratch/41adaf5a294f/factored_repair2_original_custody_52011389375/original_job.log")
out = source.parent / "independent_raw_binding_lean_environment"
out.mkdir(exist_ok=True)
raw = source.read_bytes()
expected_size = 6674364
expected_sha = "2dbda39776743354a0bf047526a35d5bcb019ec00643b4e88d594e444df4301c"
expected_git = "7f9a35da20043782c23fe52bc78510a06b164042"
pin = {
    "bytes": len(raw),
    "sha256": hashlib.sha256(raw).hexdigest(),
    "git_blob": hashlib.sha1(("blob " + str(len(raw)) + "\0").encode("ascii") + raw).hexdigest()
}
if pin != {"bytes": expected_size, "sha256": expected_sha, "git_blob": expected_git}:
    raise RuntimeError("Complete retained raw byte identity mismatch")
if len(raw) > 67108864:
    raise RuntimeError("Original exceeds accepted UTF8 byte bound")
whole_text = raw.decode("utf-8", errors="strict")
if whole_text.encode("utf-8") != raw:
    raise RuntimeError("Original UTF8 roundtrip mismatch")

def header_at(position, label):
    if position < 0:
        raise RuntimeError(label + " header missing")
    start = raw.rfind(b"\n", 0, position) + 1
    end = raw.find(b"\n", position)
    if end < 0:
        end = len(raw)
    line = raw[start:end]
    if len(line) > 8192:
        raise RuntimeError(label + " header exceeds bounded line length")
    begin = line.find(b"{")
    if begin < 0:
        raise RuntimeError(label + " has no JSON object")
    payload = line[begin:].strip()
    value = json.loads(payload.decode("utf-8"))
    return {
        "label": label,
        "byte_start": start,
        "byte_end_exclusive": end,
        "line_number": raw.count(b"\n", 0, start) + 1,
        "line_bytes": len(line),
        "line_sha256": hashlib.sha256(line).hexdigest(),
        "raw_line_utf8": line.decode("utf-8"),
        "json_byte_start": start + begin,
        "value": value
    }

begin_position = raw.find(b'"kind":"OWNED_DIAGNOSTIC_BEGIN"')
first = header_at(begin_position, "diagnostic_begin")
if first["value"].get("kind") != "OWNED_DIAGNOSTIC_BEGIN":
    raise RuntimeError("Unexpected first header kind")
next_start = first["byte_end_exclusive"] + 1
next_end = raw.find(b"\n", next_start)
if next_end < 0:
    next_end = len(raw)
if next_end - next_start > 8192:
    raise RuntimeError("Next fixed file header exceeds bounded line length")
next_line = raw[next_start:next_end]
second = header_at(next_start + next_line.find(b"{"), "first_fixed_file")
if second["value"].get("kind") not in ("OWNED_FILE_BEGIN", "OWNED_FILE_NOT_EXPORTED"):
    raise RuntimeError("Next original line is not a permitted fixed file header")
if second["value"].get("role") != "coordinator_failure":
    raise RuntimeError("First role differs from the exact frozen selection")
headers = [first, second]
result = {
    "schema": "p196-factored-repair2-independent-complete-raw-and-two-headers-v1",
    "status": "COMPLETE_RAW_IDENTITY_EXACT_TWO_BOUNDED_HEADERS_ONLY",
    "source_path": str(source),
    "raw_pin": pin,
    "original_custody_commit": "902efabdf09ed0d890aa2b2237ab9ea5382e16cd",
    "raw_hashed_before_any_header_json_parse": True,
    "complete_utf8_roundtrip_exact": True,
    "maximum_original_utf8_bytes": 67108864,
    "header_limit_bytes_each": 8192,
    "headers": headers,
    "shared_retained_copy_reads": 1,
    "original_job_log_requests": 0,
    "original_artifact_reads": 0,
    "file_or_chunk_decodes": 0,
    "owned_decoder_invocations": 0,
    "primary_verifier_invocations": 0,
    "subject_calls": 0,
    "proof_calls": 0,
    "full_protocol_validation_claimed": False,
    "compiler_failure_cause": None,
    "prior_Git_copy_transport_failure_preserved": True
}
body = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
(out / "raw_binding_observation.json").write_text(body, encoding="utf-8")
print(body)
