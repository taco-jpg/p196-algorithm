#!/usr/bin/env python3
import ast, hashlib, json, os, resource, signal, subprocess, sys, time
from pathlib import Path
ROOT = Path("/workspace/scratch/494839441414/runtime_partial_projection_controls_8e72_case34")
GATE = ROOT / "gate"
EXPECTED = [{"path":"/workspace/scratch/494839441414/runtime_partial_projection_controls_8e72_case34/gate/controller.py","pin":{"git_blob":"8e72e0b9c463c98ead38a197a7a17ce34c38fb59","bytes":77099,"sha256":"54d0b5235d2b511c175e2f5c31a29d50353146bc54f780bf8a6543336da027a3"}},{"path":"/workspace/scratch/494839441414/runtime_partial_projection_controls_8e72_case34/gate/tests.py","pin":{"git_blob":"3beeda1301cfb1956f39767250f58debcbbd0dd6","bytes":57851,"sha256":"533ee5a7cdd158172737fe11e307ffc87a4ad17bde82f240b8b15eee18ccd4c6"}},{"path":"/workspace/scratch/494839441414/runtime_partial_projection_controls_8e72_case34/gate/RESTORATION.json","pin":{"git_blob":"0dd3c18ea15c7cd51fd80c0cd3a5af8f6a51b120","bytes":172136,"sha256":"9681c8e301742748a8f4cfbf5363ce9c61d4dfc571ff7ebd4eb0c574eb2ef62d"}},{"path":"/workspace/scratch/494839441414/runtime_partial_projection_controls_8e72_case34/gate/OFFICIAL_AUTHENTICATION_BASIS.json","pin":{"git_blob":"94bde0aed28def17d7f73a6892972297475c6bfc","bytes":367622,"sha256":"f0fa1798c2473d63a63b1e59805ab8f3708ca1563fb77303456c0cf1b86f5d5e"}}]
def pin(data):
    return {"git_blob": hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest(), "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}
def save(path, value):
    with path.open("x") as f: f.write(json.dumps(value, indent=2)+"\n")
for row in EXPECTED:
    p = Path(row["path"]); data = p.read_bytes()
    if pin(data) != row["pin"]: raise RuntimeError("exact local input mismatch: "+str(p))
    if p.suffix == ".py": ast.parse(data.decode("utf-8"), filename=str(p))
save(ROOT/"AST_AND_INPUTS.json", {"status":"EXACT_FOUR_INPUTS_AND_TWO_AST_PARSE_PASS", "inputs":EXPECTED, "Lean_invocations":0})
OUT = ROOT/"fixture35"; OUT.mkdir()
command = [sys.executable, str(GATE/"tests.py"), "--report", str(OUT/"RESULT.json")]
start = {"kind":"SYNTHETIC_CONTROLLER_FIXTURE_ONLY", "status":"STARTED", "command":command, "inputs":EXPECTED, "wall_seconds":120, "address_space_bytes":2147483648, "Lean_invocations":0, "original_evidence_reads":0}
save(OUT/"STARTED.json", start)
def limits():
    resource.setrlimit(resource.RLIMIT_AS, (2147483648,2147483648))
    resource.setrlimit(resource.RLIMIT_FSIZE, (67108864,67108864))
    resource.setrlimit(resource.RLIMIT_CORE, (0,0))
begin = time.monotonic(); termination = None
with (OUT/"STDOUT.txt").open("xb") as stdout, (OUT/"STDERR.txt").open("xb") as stderr:
    process = subprocess.Popen(command, cwd=GATE, stdout=stdout, stderr=stderr, start_new_session=True, preexec_fn=limits)
    try: process.wait(timeout=120)
    except subprocess.TimeoutExpired:
        termination="wall_timeout"; os.killpg(process.pid, signal.SIGTERM)
        try: process.wait(timeout=5)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL); process.wait()
record = {**start, "status":"COMPLETED", "returncode":process.returncode, "termination":termination, "elapsed_seconds":time.monotonic()-begin, "stdout":pin((OUT/"STDOUT.txt").read_bytes()), "stderr":pin((OUT/"STDERR.txt").read_bytes()), "fixture_result":pin((OUT/"RESULT.json").read_bytes()) if (OUT/"RESULT.json").is_file() else None}
save(OUT/"PROCESS.json", record)
print(json.dumps(record))
if (OUT/"RESULT.json").is_file(): print((OUT/"RESULT.json").read_text())
sys.exit(process.returncode if process.returncode >= 0 else 1)
