import base64, datetime, hashlib, json, os, resource, subprocess, sys, time
from pathlib import Path
ROOT = Path(__file__).resolve().parent
def pin(data):
    return {"git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(), "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}
def require(ok, message):
    if not ok:
        raise RuntimeError(message)
for name in ("VERIFICATION_STARTED.json", "VERIFICATION_PROCESS.json", "AUTHENTICATION.json", "ORIGINAL.olean.bin", "ORIGINAL_OBJECT.gzip"):
    require(not (ROOT / name).exists(), "existing original-verification outcome refused: " + name)
parser = base64.b64decode((ROOT / "intake_parser.js.b64").read_bytes().removesuffix(b"\n"), validate=True)
require(pin(parser) == {"git_blob": "19c19215bae30cbf05955b8d3e1c646929712170", "bytes": 8687, "sha256": "c7de7aa9157ac8f0ce58036d190f50883d232c7413317b42d8a574b42a1afc24"}, "parser transport identity")
with (ROOT / "intake_parser.js").open("xb") as f:
    f.write(parser)
script = (ROOT / "verify_original.py").read_bytes()
require(pin(script) == {"git_blob": "590c8a9e99f5cfdb5e7ac4c493700a2616ef890c", "bytes": 7021, "sha256": "3d115ca38dec8cd65328ff3a0311f3cd4b0ead12abdd52a084826461e557524a"}, "verifier source identity")
started = {"schema": "p196-partial-prefix-projection-data-verification-start-v1", "started_at": datetime.datetime.now(datetime.timezone.utc).isoformat(), "command": [sys.executable, str(ROOT / "verify_original.py")], "script": pin(script), "wall_seconds": 60, "address_space_bytes": 2147483648, "purpose": "One bounded decode of already retained original object; no Lean, network, archive acquisition or dependency installation."}
with (ROOT / "VERIFICATION_STARTED.json").open("x") as f:
    json.dump(started, f, indent=2)
    f.write("\n")
def limits():
    resource.setrlimit(resource.RLIMIT_AS, (2147483648, 2147483648))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_FSIZE, (67108864, 67108864))
begin = time.monotonic()
termination = None
with (ROOT / "VERIFICATION_STDOUT.txt").open("xb") as stdout, (ROOT / "VERIFICATION_STDERR.txt").open("xb") as stderr:
    try:
        proc = subprocess.run(started["command"], cwd=ROOT, stdout=stdout, stderr=stderr, timeout=60, preexec_fn=limits, start_new_session=True)
        code = proc.returncode
    except subprocess.TimeoutExpired:
        code, termination = 124, "wall_timeout"
process = {"schema": "p196-partial-prefix-projection-data-verification-process-v1", "returncode": code, "termination": termination, "elapsed_seconds": time.monotonic()-begin, "stdout": pin((ROOT/"VERIFICATION_STDOUT.txt").read_bytes()), "stderr": pin((ROOT/"VERIFICATION_STDERR.txt").read_bytes()), "verifier": pin(script), "wall_seconds": 60, "address_space_bytes": 2147483648, "new_compiler_invocations": 0, "original_endpoint_requests": 0}
with (ROOT / "VERIFICATION_PROCESS.json").open("x") as f:
    json.dump(process, f, indent=2)
    f.write("\n")
print(json.dumps(process))
sys.exit(code)
