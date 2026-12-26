#!/usr/bin/env python3
"""Only the pinned Node DATA worker is executed. No proof/compiler command."""
import json
import os
import pathlib
import resource
import sys
base = pathlib.Path(__file__).resolve().parent
if len(sys.argv) != 5:
    raise SystemExit("Exact bounded DATA child arguments required")
node, input_root, contract_sha, registry_sha = sys.argv[1:]
if not pathlib.Path(node).is_absolute() or not pathlib.Path(input_root).is_absolute():
    raise SystemExit("Absolute verified DATA paths required")
c = json.loads((base / "contract.json").read_text())
allowed = os.sched_getaffinity(0)
if len(allowed) != 1:
    raise SystemExit("Exactly one inherited DATA CPU required")
resource.setrlimit(resource.RLIMIT_CPU, (c["limits"]["child_cpu_soft_seconds"], c["limits"]["child_cpu_hard_seconds"]))
resource.setrlimit(resource.RLIMIT_FSIZE, (c["limits"]["child_file_bytes"], c["limits"]["child_file_bytes"]))
resource.setrlimit(resource.RLIMIT_NOFILE, (c["limits"]["open_files"], c["limits"]["open_files"]))
resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
env = {k: os.environ[k] for k in ("PATH", "HOME", "LANG", "LC_ALL", "TZ")}
if set(os.environ) != set(env):
    raise SystemExit("Credential-free child environment required")
args = [node, "--max-old-space-size=" + str(c["limits"]["child_heap_mib"]),
        "--max-semi-space-size=" + str(c["limits"]["child_semi_space_mib"]),
        str(base / "audit_worker.mjs"), input_root, contract_sha, registry_sha]
os.execve(node, args, env)
