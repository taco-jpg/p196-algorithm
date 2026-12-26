import hashlib, json, pathlib, subprocess, sys
base = pathlib.Path(__file__).resolve().parent
manifest = json.loads((base / "AUTHORITY_MANIFEST.json").read_text())
input_dir = pathlib.Path("/tmp/p196-verification-route-terminal-chain")
checker = pathlib.Path("/workspace/scratch/ab208c869d0b/research_cache/terminal_chain_review/review_terminal_chain.py")
output_dir = base / "outputs"
def pin(path):
    b = path.read_bytes()
    return {"bytes": len(b), "sha256": hashlib.sha256(b).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()}
observations = []
def check_file(path, expected):
    actual = pin(path)
    for key in ("bytes", "sha256", "git_blob"):
        if actual[key] != expected[key]:
            raise AssertionError((str(path), key, actual[key], expected[key]))
    observations.append({"path": str(path), **actual})
check_file(checker, manifest["program"])
for name, expected in manifest["inputs"].items():
    check_file(input_dir / name, expected)
output_dir.mkdir(exist_ok=True)
command = [sys.executable, str(checker), str(input_dir), str(output_dir)]
run = subprocess.run(command, capture_output=True, text=True, timeout=120)
(base / "ACTUAL_STDOUT.txt").write_text(run.stdout)
(base / "ACTUAL_STDERR.txt").write_text(run.stderr)
if run.returncode != 0:
    raise RuntimeError({"returncode": run.returncode, "stdout": run.stdout, "stderr": run.stderr})
for scope, entry in manifest["reports"].items():
    check_file(output_dir / entry["file"], entry["report"])
result = {"schema": "p196-root-terminal-chain-actual-python-replay-v1",
          "status": "EXACT_INDEPENDENT_REPORTS_REPRODUCED",
          "command": command, "returncode": run.returncode,
          "full_files_checked": len(observations),
          "observations": observations,
          "scopes": {k: {"checks": v["checks"], "findings": v["findings"], "report": v["report"]} for k,v in manifest["reports"].items()},
          "native_executions": 0, "provider_original_requests": 0,
          "qualification": "Actual Python text/data review. New Lean sources remain uncompiled; this does not confer native acceptance."}
(base / "ROOT_REPLAY.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps({"status":result["status"], "full_files_checked": len(observations),
                 "reports": result["scopes"]}))
