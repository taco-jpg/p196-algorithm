#!/usr/bin/env python3
import ast, hashlib, json, os, resource, signal, subprocess, sys, time
from pathlib import Path
ROOT = Path("/workspace/scratch/494839441414/runtime_native65_controls_85c73")
GATE = ROOT / "gate"
EXPECTED = [{"path":"/workspace/scratch/494839441414/runtime_native65_controls_85c73/gate/controller.py","pin":{"git_blob":"85c73ddd3f3987f88023bd9640864f3682006652","bytes":85613,"sha256":"175c287024e9a0b4b48f4ade1b8fde02dc6854ed953c8053269172fa2db36ca4"}},{"path":"/workspace/scratch/494839441414/runtime_native65_controls_85c73/gate/tests.py","pin":{"git_blob":"0f8bb81b5a728fd1a48f7eed5235ca95e2200f73","bytes":58060,"sha256":"6906aba8a344e5f71f932b70bedfc926fb7834aef8deab99dd7e256d326adbd4"}},{"path":"/workspace/scratch/494839441414/runtime_native65_controls_85c73/gate/RESTORATION.json","pin":{"git_blob":"8f9d6378df1afb2ff9c8d014067248e120a3b7ff","bytes":387978,"sha256":"0e15230308f81dbc3c2f1e665e5c5c1299618928823677fab35c84eee3527604"}},{"path":"/workspace/scratch/494839441414/runtime_native65_controls_85c73/gate/OFFICIAL_AUTHENTICATION_BASIS.json","pin":{"git_blob":"94bde0aed28def17d7f73a6892972297475c6bfc","bytes":367622,"sha256":"f0fa1798c2473d63a63b1e59805ab8f3708ca1563fb77303456c0cf1b86f5d5e"}}]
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
