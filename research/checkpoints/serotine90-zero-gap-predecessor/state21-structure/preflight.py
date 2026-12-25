#!/usr/bin/env python3
"""Pin exactly two structural State21 modules and six endpoints before the unchanged canonical gate."""
import hashlib, json, os, subprocess
from pathlib import Path
root=Path(".")
packet=root/"research/checkpoints/serotine90-zero-gap-predecessor/state21-structure"
manifest=json.loads((packet/"candidate-inputs.json").read_text())
base=manifest["base_commit"]
targets=manifest["targets"]
assert len(manifest["accepted_dependencies"])==29
assert set(manifest["dependency_donors"])==set(manifest["accepted_dependencies"])
assert set(manifest["dependency_donors"].values())<={"state21"}
assert len(targets)==2 and len({t["module"] for t in targets})==2
git=lambda *args: subprocess.check_output(["git",*args],text=True).strip()
sha=lambda data: hashlib.sha256(data).hexdigest()
assert os.environ["BASE_COMMIT"]==base
assert git("rev-parse","HEAD^")==os.environ["EXPECTED_PARENT"]==base
changed=set(git("diff","--name-only",base,"HEAD").splitlines())
active={name for name in changed if name.startswith("lean/")}
expected={t["source_path"] for t in targets}|{manifest["registry_path"]}
assert active==expected,sorted(active)
for name in expected:
 assert subprocess.run(["git","cat-file","-e",base+":"+name],
  stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode != 0,("Fresh path existed in base",name)
 status=git("diff","--name-status",base,"HEAD","--",name).split("\t",1)[0]
 assert status=="A",("Fresh source or registry is not an addition",name)
for name in changed:
 assert (name in active or name==manifest["workflow_path"] or
  (name.startswith("research/checkpoints/serotine90-zero-gap-predecessor/") and not name.endswith(".lean"))),name
protected=["tools/verify.py","tools/lean_source.py","lean/lakefile.lean","lean/lakefile.toml",
 "lean/lake-manifest.json","lean/lean-toolchain","lean/registry.json","lean/registry_policy.json",
 ".github/workflows/verify.yml","AGENTS.md"]
subprocess.run(["git","diff","--exit-code",base,"HEAD","--",*protected],check=True)
assert len(manifest["ownership_file_blobs"])==30
for name,blob in manifest["ownership_file_blobs"].items():
 assert git("hash-object",name)==blob,("Original owner source changed",name)
for target in targets:
 path=target["source_path"]
 assert git("hash-object",path)==target["source_git_blob"]
 assert (root/path).read_bytes()==(root/target["source_checkpoint_path"]).read_bytes()
 imports=[line for line in (root/path).read_text().splitlines() if line.startswith("import ")]
 assert imports==["import "+name for name in target["imports"]]
reg=json.loads((root/manifest["registry_path"]).read_text())[manifest["registry_key"]]
assert reg["modules"]==reg["roots"]==[t["module"] for t in targets]
assert reg["endpoints"]==manifest["endpoints"]
assert len(reg["endpoints"])==6
assert reg["endpoint_modules"]=={e:t["module"] for t in targets for e in t["endpoints"]}
assert sha((root/"tools/verify.py").read_bytes())=="825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
assert sha((root/"tools/lean_source.py").read_bytes())=="95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"
assert (root/"lean/lean-toolchain").read_text().strip()=="leanprover/lean4:v4.19.0"
print("Exact two-module/six-endpoint State21 structural packet; canonical controls unchanged.")
