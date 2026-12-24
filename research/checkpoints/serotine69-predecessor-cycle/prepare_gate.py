#!/usr/bin/env python3
"""Bind the unchanged canonical verifier to one original researcher18 source."""
from pathlib import Path
import hashlib, json, os, shutil, subprocess, sys, tarfile

ROOT = Path(__file__).resolve().parents[3]
PACKET = Path(__file__).resolve().parent
MODULE = "P196.Actual196NongrowthAdjacency.NongrowthPredecessorCycle"
SOURCE_REL = Path("lean") / Path(*MODULE.split(".")).with_suffix(".lean")
EXPECTED_SOURCE = "c448882d34e66cafbafc61a53c280fa20947e39bfa2e6e8105c95f76642d7a99"
REGISTRY_REL = Path("lean/registry.d/Actual196NongrowthPredecessorCycle.json")
BASE = "7abbbb61a2afcc33b14ced01b13dc34b64afb82a"
EXPECTED_PARENT = "4ef4a70e4e8bb00a93175a48c3feba90ae875c79"
EXPECTED_MANIFEST = "c3e68ec86a488fbb48a9235f2e8d4ae631426212d8ded880928276024bb5fabf"
EXPECTED_REGISTRY = "388d0d33e9bc050ebb2604fb0a5d851861620f5a527d9f80dafc3b61eac1a7a6"
PROTECTED = ("tools/verify.py", "tools/lean_source.py", "lean/registry.json", "lean/lakefile.toml",
             "lean/lean-toolchain", "lean/lake-manifest.json")
def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def git(*args):
    return subprocess.check_output(["git", "-C", str(ROOT), *args])
def write(path, data):
    path.write_text(json.dumps(data, indent=2) + "\n")
def main():
    phase = sys.argv[1]
    temp = Path(os.environ["RUNNER_TEMP"])
    evidence = temp / "r69-cycle-evidence"
    evidence.mkdir(exist_ok=True)
    if phase == "collect":
        for rel in (SOURCE_REL, REGISTRY_REL):
            if (ROOT/rel).exists():
                dest=evidence/rel; dest.parent.mkdir(parents=True,exist_ok=True); shutil.copyfile(ROOT/rel,dest)
        for suffix in (".olean", ".trace", ".ilean"):
            for module in [MODULE] + [r["module"] for r in json.loads((PACKET/"accepted_imports.json").read_text())["records"]]:
                rel=Path("lean/.lake/build/lib/lean")/Path(*module.split(".")).with_suffix(suffix)
                if (ROOT/rel).is_file():
                    dest=evidence/rel;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/rel,dest)
        for name in ("r69-cycle-verification.json", "r69-cycle-verification.log", "r69-maintenance.log"):
            if (temp/name).is_file(): shutil.copyfile(temp/name,evidence/name)
        raw=temp/"r69-native-logs"
        if raw.exists(): shutil.copytree(raw,evidence/"raw-native-logs",dirs_exist_ok=True)
        for path in PACKET.iterdir():
            if path.is_file(): shutil.copyfile(path,evidence/path.name)
        write(evidence/"artifact-bindings.json",{"head":git("rev-parse","HEAD").decode().strip(),
             "base":BASE,"files":{str(p.relative_to(evidence)):sha(p) for p in evidence.rglob("*") if p.is_file()}})
        return
    assert sha(ROOT/SOURCE_REL)==EXPECTED_SOURCE
    assert sha(ROOT/REGISTRY_REL)==EXPECTED_REGISTRY
    assert sha(PACKET/"accepted_imports.json")==EXPECTED_MANIFEST
    manifest=json.loads((PACKET/"accepted_imports.json").read_text())
    assert git("rev-parse","HEAD^1").decode().strip()==EXPECTED_PARENT
    for rel in PROTECTED:
        assert git("show",BASE+":"+rel)==(ROOT/rel).read_bytes(), "protected verification input changed: "+rel
    changed=git("diff","--name-only",BASE,"HEAD").decode().splitlines()
    assert [p for p in changed if p.startswith("lean/") and p.endswith(".lean")]==[str(SOURCE_REL)]
    allowed_prefix="research/checkpoints/serotine69-predecessor-cycle/"
    assert all(p in {str(SOURCE_REL),str(REGISTRY_REL),".github/workflows/research-r69-predecessor-cycle-verify.yml"}
               or p.startswith(allowed_prefix) for p in changed), changed
    archive=PACKET/"accepted_imports.tar.gz"
    assert sha(archive)==manifest["archive_sha256"] and archive.stat().st_size==manifest["archive_bytes"]
    restored=temp/"r69-cycle-original-imports"
    restored.mkdir(exist_ok=True)
    with tarfile.open(archive) as tar:
        assert len(tar.getmembers())==16
        for m in tar.getmembers():
            assert m.isfile() and not Path(m.name).is_absolute() and ".." not in Path(m.name).parts
        tar.extractall(restored,filter="data")
    report=restored/manifest["original_report"]
    assert sha(report)==manifest["original_report_sha256"]
    original=json.loads(report.read_text())
    assert original["status"]=="passed" and original["phases"]["kernel_replay"]["status"]=="passed"
    assert original["source_commit"]==manifest["original_report_source_commit"]
    assert original["toolchain"]==manifest["toolchain"]
    bindings=[]
    for entry in manifest["records"]:
        for kind in ("source","object","trace"):
            assert sha(restored/entry[kind+"_path"])==entry[kind+"_sha256"]
        active_source=ROOT/"lean"/Path(*entry["module"].split(".")).with_suffix(".lean")
        assert sha(active_source)==entry["source_sha256"], "canonical dependency source changed"
        assert original["source_modules_sha256"][entry["module"]]==entry["source_sha256"]
        key=hashlib.sha256(manifest["toolchain"].encode()+(restored/entry["object_path"]).read_bytes()
                           +(restored/entry["trace_path"]).read_bytes()).hexdigest()
        assert key==entry["original_92af_accepted_replay_key"]
        assert original["phases"]["kernel_replay"]["accepted_module_keys"][entry["module"]]==key
        bindings.append({"module":entry["module"],"source_sha256":entry["source_sha256"],
                         "object_sha256":entry["object_sha256"],"accepted_key":key})
        if phase in {"restore","post"}:
            target=ROOT/"lean/.lake/build/lib/lean"/Path(*entry["module"].split(".")).with_suffix(".olean")
            target.parent.mkdir(parents=True,exist_ok=True)
            # Restore actual original bytes, never fabricate Lake hashes or replay receipts.
            if phase=="restore":
                if not target.exists() or sha(target)!=entry["object_sha256"]:
                    shutil.copyfile(restored/entry["object_path"],target)
                    shutil.copyfile(restored/entry["trace_path"],target.with_suffix(".trace"))
                elif not target.with_suffix(".trace").exists():
                    shutil.copyfile(restored/entry["trace_path"],target.with_suffix(".trace"))
            assert sha(target)==entry["object_sha256"], "consumed dependency object differs from original accepted object"
            bindings[-1]["consumed_object_sha256"]=sha(target)
            bindings[-1]["current_lake_trace_sha256"]=sha(target.with_suffix(".trace"))
            bindings[-1]["original_accepted_trace_sha256"]=entry["trace_sha256"]
    if phase=="post":
        actual=json.loads((temp/"r69-cycle-verification.json").read_text())
        assert actual["status"]=="passed", "canonical verification did not pass"
        assert actual["source_commit"]==git("rev-parse","HEAD").decode().strip()
        assert actual["mode"]=="changed" and actual["base"]==BASE
        assert actual["source_modules_sha256"][MODULE]==EXPECTED_SOURCE
        assert actual["requested_build_modules"]==[MODULE]
        assert actual["requested_audit_projects"]==["Actual196NongrowthPredecessorCycle"]
        registered=json.loads((ROOT/REGISTRY_REL).read_text())["Actual196NongrowthPredecessorCycle"]["endpoints"]
        audited=actual["endpoint_audits"]["Actual196NongrowthPredecessorCycle"]
        assert audited["requested"]==registered
        assert set(audited["observed_axioms"])==set(registered)
        assert all(set(v)<={"propext","Classical.choice","Quot.sound"} for v in audited["observed_axioms"].values())
        obj=ROOT/"lean/.lake/build/lib/lean"/Path(*MODULE.split(".")).with_suffix(".olean")
        trace=obj.with_suffix(".trace")
        key=hashlib.sha256(manifest["toolchain"].encode()+obj.read_bytes()+trace.read_bytes()).hexdigest()
        assert actual["phases"]["kernel_replay"]["accepted_module_keys"][MODULE]==key
    write(evidence/("input-"+phase+".json"),{"status":"EXACT_INPUT_PASS","head":git("rev-parse","HEAD").decode().strip(),
        "base":BASE,"source_sha256":EXPECTED_SOURCE,"dependencies":bindings,
        "source_origin_commit":"322538655fd59903080f1a07d4a7155a6863450b","changed_paths":changed,
        "verification_controls_unchanged":list(PROTECTED),"native_processes_started":0})
    print(json.dumps({"status":"EXACT_INPUT_PASS","phase":phase,"accepted_imports":len(bindings)}))
if __name__=="__main__":
    main()
