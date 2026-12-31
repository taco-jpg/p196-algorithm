#!/usr/bin/env python3
"""Call only the literal upload guard's owned fixture function."""
from pathlib import Path
import importlib.util
import json
import sys

def refuse(event, args):
    if event in {"subprocess.Popen", "os.system", "os.posix_spawn", "os.posix_spawnp",
                 "socket.__new__", "socket.connect", "socket.bind"}:
        raise RuntimeError("process and network unavailable in owned upload fixtures")

sys.addaudithook(refuse)
path = Path(__file__).resolve().parent / "metadata/upload_guard.py"
spec = importlib.util.spec_from_file_location("literal_owned_upload_guard", path)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
cases = module.owned_cases()
if len(cases) != 12:
    raise ValueError("exact twelve owned guard cases required")
result = {"status": "PASS_SYNTHETIC_FIXTURES", "count": len(cases), "cases": cases,
          "production_authority": None, "production_artifact_admitted": False,
          "native_acceptance": None, "original_endpoint_requests": 0}
with Path(sys.argv[1]).open("xb") as stream:
    stream.write((json.dumps(result, indent=2) + "\n").encode())
print(json.dumps(result), flush=True)
