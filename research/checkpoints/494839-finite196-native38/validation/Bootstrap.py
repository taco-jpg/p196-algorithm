import base64, concurrent.futures, hashlib, json, os, pathlib, subprocess, sys, urllib.request

REPO = "taco-jpg/p196-algorithm"
CHECKER_PIN = {"git_blob":"7f95d310cd158f7b22ca43396bb70e9f56bef589","bytes":22305,"sha256":"1363ac6f581303fc7a5b729b131c19f1f2bf59035905b13efb5b7cfee8b61c19"}
INPUT_PIN = {"git_blob":"86a48d8e508822a54a37ccdf46a375184d394393","bytes":102648,"sha256":"cf66269328927b00750018eab2305cc39e9894b41b68159e5376dd984ea669e6"}
assert os.environ["GITHUB_REPOSITORY"] == REPO
assert os.environ["GITHUB_EVENT_NAME"] == "push"
assert os.environ["GITHUB_REF"] == "refs/heads/main"
assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"
assert os.environ["GITHUB_RUN_NUMBER"] == "1"
root = pathlib.Path(os.environ["RUNNER_TEMP"]) / "p196-native38-custody-validation"
root.mkdir(exist_ok=False)
documents = root / "documents"
documents.mkdir()
api_base = "https://api.github.com/repos/" + REPO + "/"
headers = {"Authorization": "Bearer " + os.environ["GITHUB_TOKEN"],
           "Accept": "application/vnd.github+json",
           "User-Agent": "p196-root494839-data-validation"}
def identity(raw):
    return {"git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest(),
            "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}
def get_document(pin):
    assert set(("git_blob", "bytes", "sha256")) <= set(pin)
    assert len(pin["git_blob"]) == 40 and all(c in "0123456789abcdef" for c in pin["git_blob"])
    assert 0 <= pin["bytes"] <= 64 * 1024**2
    limit = 4 * ((pin["bytes"] + 2) // 3) + 1024 * 1024
    req = urllib.request.Request(api_base + "git/blobs/" + pin["git_blob"], headers=headers)
    with urllib.request.urlopen(req, timeout=60) as response:
        encoded = response.read(limit + 1)
    assert len(encoded) <= limit
    doc = json.loads(encoded)
    assert doc["sha"] == pin["git_blob"] and doc["encoding"] == "base64" and doc["size"] == pin["bytes"]
    raw = base64.b64decode("".join(doc["content"].split()), validate=True)
    assert identity(raw) == {k: pin[k] for k in ("git_blob", "bytes", "sha256")}
    return raw
def publish_document(raw):
    pin = identity(raw)
    payload = json.dumps({"content": base64.b64encode(raw).decode("ascii"),
                          "encoding": "base64"}).encode("utf-8")
    request_headers = dict(headers, **{"Content-Type": "application/json"})
    req = urllib.request.Request(api_base + "git/blobs", data=payload, headers=request_headers, method="POST")
    with urllib.request.urlopen(req, timeout=60) as response:
        result = json.loads(response.read(1048577))
    assert result["sha"] == pin["git_blob"]
    assert get_document(pin) == raw
    return pin
checker = get_document(CHECKER_PIN)
spec_bytes = get_document(INPUT_PIN)
(root / "ValidateInputsOnly.py").write_bytes(checker)
(root / "INPUT.json").write_bytes(spec_bytes)
spec = json.loads(spec_bytes)
assert spec["schema"] == "P196_COMPLETE_VALIDATE_INPUTS_DATA_ONLY_SPEC_V1"
assert spec["mode"] == "EXACT_FUNCTION_OFFLINE_PINNED_DATA_ONLY"
assert len(spec["documents"]) == spec["document_count"] <= 400
assert sum(r["pin"]["bytes"] for r in spec["documents"]) == spec["document_bytes"] <= 80 * 1024**2
assert len({r["pin"]["git_blob"] for r in spec["documents"]}) == spec["document_count"]
assert len(spec["cases"]) == 1
def acquire(row):
    pin = row["pin"]
    raw = get_document(pin)
    path = documents / pin["git_blob"]
    with path.open("xb") as out:
        out.write(raw)
    path.chmod(0o444)
    return identity(raw)
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
    readback = list(pool.map(acquire, spec["documents"]))
assert len(readback) == spec["document_count"]
execution = {"checker_invocations": 1, "controller_main": 0, "source": 0, "type": 0,
             "provider_restore": 0, "runtime_install": 0, "git_ref_changes": 0}
result_path = root / "RESULT.json"
child_environment = dict(os.environ)
child_environment.pop("GITHUB_TOKEN", None)
completed = subprocess.run(
    [sys.executable, str(root / "ValidateInputsOnly.py"), str(root / "INPUT.json"),
     str(documents), str(result_path)],
    capture_output=True, text=True, timeout=300, env=child_environment)
stdout = completed.stdout.encode("utf-8")
stderr = completed.stderr.encode("utf-8")
stdout_pin = publish_document(stdout)
stderr_pin = publish_document(stderr)
result_pin = publish_document(result_path.read_bytes()) if result_path.exists() else None
result = json.loads(result_path.read_bytes()) if result_path.exists() else None
envelope = {
    "schema": "P196_ROOT_NATIVE38_CUSTODY_VALIDATION_ORIGINAL_ENVELOPE_V1",
    "origin": {"run_id": int(os.environ["GITHUB_RUN_ID"]), "head": os.environ["GITHUB_SHA"],
               "attempt": 1, "run_number": 1},
    "checker": CHECKER_PIN, "input": INPUT_PIN, "exit_code": completed.returncode,
    "stdout": stdout_pin, "stderr": stderr_pin, "result": result_pin,
    "result_status": result.get("status") if result else "NO_RESULT",
    "result_findings": len(result["findings"]) if result else None,
    "documents": len(readback), "document_bytes": spec["document_bytes"],
    "execution": execution,
    "qualification": "Exact offline data validation only. No Lean, accepted provider, native controller main, observer or adopter execution."}
envelope_raw = (json.dumps(envelope, ensure_ascii=False, indent=2) + "\n").encode("utf-8")
envelope_pin = publish_document(envelope_raw)
print("P196_NATIVE38_CUSTODY_VALIDATION_RESULT " + json.dumps(
    {"pin": envelope_pin, "envelope": envelope}, sort_keys=True), flush=True)
assert completed.returncode == 0 and result is not None and result["findings"] == []
assert result["status"] == "PASS_COMPLETE_PINNED_VALIDATION"
