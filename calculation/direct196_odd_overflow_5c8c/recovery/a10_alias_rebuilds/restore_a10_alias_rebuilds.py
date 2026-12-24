#!/usr/bin/env python3
"""Restore original accepted bytes except two explicitly pinned alias modules.
The unchanged verifier rebuilds both. Archive evidence and ledger are untouched.
Derived from b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b.
"""
import argparse, hashlib, json, os, tempfile, urllib.parse, urllib.request, zipfile
from pathlib import Path, PurePosixPath

def sha(data):
    return hashlib.sha256(data).hexdigest()

class SafeRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, newurl):
        result = super().redirect_request(request, fp, code, message, headers, newurl)
        if result is not None and urllib.parse.urlsplit(request.full_url).netloc != urllib.parse.urlsplit(newurl).netloc:
            result.remove_header("Authorization")
        return result

def get(url):
    token = os.environ["GITHUB_TOKEN"]
    req = urllib.request.Request(url, headers={"Authorization":"Bearer "+token, "Accept":"application/vnd.github+json", "X-GitHub-Api-Version":"2022-11-28"})
    with urllib.request.build_opener(SafeRedirect()).open(req, timeout=120) as response:
        return response.read()

def require(test, message):
    if not test:
        raise ValueError(message)


EXPECTED_REBUILDS = {
    "P196.Direct196Overflow.AZeroTailResidue": {
        "old_source_sha256": "17239f64652b5a9429c58fd166042627fe5b0fbcf4865b31e3259f95a42c1677",
        "new_source_sha256": "68e83f5d53ed55039ed8d4dbe2309653516f873cf996af10aa7e0b1f5e88c1ee",
    },
    "P196.Direct196Overflow.AZeroTailMod11": {
        "old_source_sha256": "653209ba80fa1860996bd0517bf3131b5ede67dbfc9ad5ebc3a22247c56ee83d",
        "new_source_sha256": "b5d04804dd5ff7e5944c30652d03c53a2be4ece00b8c7cc1a56fb5227dfddfa6",
    },
}

def rebuild_policy(pins):
    declared = pins.get("rebuild_modules")
    require(isinstance(declared, dict) and declared == EXPECTED_REBUILDS,
            "rebuild policy must name exactly the two pinned old/new alias sources")
    return declared

def validate(archive, pins, root):
    rebuilds = rebuild_policy(pins)
    require(sha(archive.read_bytes()) == pins["zip_sha256"], "ZIP digest")
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        require(len(names) == len(set(names)), "duplicate ZIP paths")
        for name in names:
            path = PurePosixPath(name)
            mode = z.getinfo(name).external_attr >> 16
            require(not path.is_absolute() and ".." not in path.parts and "\\" not in name and (mode & 0o170000) != 0o120000, "unsafe ZIP path")
        for name, field in {"manifest.json":"manifest_sha256", "verification.json":"report_sha256", "native_replay_ledger_binding.json":"binding_sha256", "kernel-replay-ok.json":"ledger_sha256"}.items():
            require(sha(z.read(name)) == pins[field], "pinned metadata: "+name)
        manifest = json.loads(z.read("manifest.json"))
        report = json.loads(z.read("verification.json"))
        binding = json.loads(z.read("native_replay_ledger_binding.json"))
        ledger_bytes = z.read("kernel-replay-ok.json")
        ledger = json.loads(ledger_bytes)
        require(report["status"] == "passed" and not report["errors"], "base gate failed")
        require(all(report["phases"][p]["status"] == "passed" for p in ("rules","build","kernel_replay","axioms")), "base phase failed")
        require(report["source_commit"] == manifest["source_commit"] == pins["source_commit"], "base source")
        require(str(manifest["run_id"]) == str(pins["run_id"]) and str(manifest["run_attempt"]) == str(pins["run_attempt"]), "base run")
        require(manifest["source_closure_complete"] and manifest["object_closure_complete"] and not manifest["missing_sources"] and not manifest["missing_objects"], "incomplete closure")
        require(binding["status"] == "EXACT_OFFICIAL_LEDGER_COPY" and binding["entries_created_or_modified"] is False, "nonoriginal ledger")
        for field in ("source_commit","run_id","ledger_sha256","report_sha256"):
            require(str(binding[field]) == str(pins[field]), "ledger binding")
        accepted = report["phases"]["kernel_replay"]["accepted_module_keys"]
        require(len(accepted) == pins["selected_modules"] == binding["accepted_selected_modules"], "selected scope")
        require(all(ledger.get(module) == key for module,key in accepted.items()), "ledger/report disagreement")
        require(set(rebuilds) <= set(accepted), "rebuild module outside original selected scope")
        for path,wanted in pins["protected_sha256"].items():
            require(sha((root/path).read_bytes()) == wanted, "protected input: "+path)
        require(not (root/"lean/lakefile.lean").exists(), "alternate Lake configuration")
        writes, skipped, modules, checked = [], [], set(), 0
        for row in manifest["modules"]:
            module = row["module"]
            require(module not in modules, "duplicate module")
            modules.add(module)
            stem = "lean/"+module.replace(".","/")
            source = stem+".lean"
            if module in rebuilds:
                declared = rebuilds[module]
                require(row["source_sha256"] == declared["old_source_sha256"],
                        "wrong original rebuild source: "+module)
                wanted_current = declared["new_source_sha256"]
            else:
                wanted_current = row["source_sha256"]
            require(sha((root/source).read_bytes()) == wanted_current,
                    "changed current source: "+module)
            found = set()
            for entry in row["files"]:
                name = entry["path"]
                require(name in {stem+ext for ext in (".lean",".olean",".trace")} and name not in found, "dependency path")
                found.add(name)
                data = z.read(name)
                require(len(data) == entry["bytes"] and sha(data) == entry["sha256"], "dependency content")
                checked += 1
                if name == source:
                    require(entry["sha256"] == row["source_sha256"],
                            "source entry/row disagreement: "+module)
                if name.endswith((".olean",".trace")):
                    if module in rebuilds:
                        skipped.append({"module":module, "path":name,
                                        "sha256":entry["sha256"]})
                    else:
                        writes.append((name,entry["sha256"]))
            require(source in found and stem+".olean" in found, "source/object pair missing")
        require(len(modules) == manifest["module_count"] and set(accepted) <= modules, "closure scope")
    receipt = {"status":"EXACT_ACCEPTED_RESTORE_WITH_TWO_SOURCE_REBUILDS_VALIDATED", "source_commit":pins["source_commit"], "run_id":pins["run_id"], "artifact_id":pins["artifact_id"], "zip_sha256":pins["zip_sha256"], "report_sha256":pins["report_sha256"], "ledger_sha256":sha(ledger_bytes), "selected_modules":len(accepted), "dependency_modules":len(modules), "checked_files":checked, "ledger_entries_created_or_modified":False, "new_proof_acceptance_claimed":False, "rebuild_modules":rebuilds, "rebuild_module_count":len(rebuilds), "restored_dependency_module_count":len(modules)-len(rebuilds), "skipped_original_object_files":skipped}
    return writes,ledger_bytes,receipt

def invalidate_rebuild_outputs(root, rebuilds):
    require(rebuilds == EXPECTED_REBUILDS, "invalid rebuild deletion scope")
    removed = []
    for module in sorted(rebuilds):
        stem = module.replace(".", "/")
        for extension in (".olean", ".trace"):
            relative = Path("lean/.lake/build/lib/lean")/(stem+extension)
            destination = root/relative
            if destination.exists() or destination.is_symlink():
                require(destination.is_file() or destination.is_symlink(),
                        "rebuild output is not a file: "+str(relative))
                destination.unlink()
                removed.append(relative.as_posix())
    return removed

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--pins",required=True)
    parser.add_argument("--output",required=True)
    args = parser.parse_args()
    pins = json.loads(Path(args.pins).read_text())
    root = Path.cwd()
    base = "https://api.github.com/repos/"+pins["repository"]
    metadata = json.loads(get(base+"/actions/artifacts/"+str(pins["artifact_id"])))
    require(metadata["id"] == pins["artifact_id"] and metadata["name"] == pins["artifact_name"] and not metadata["expired"], "artifact metadata")
    require(metadata["digest"] == "sha256:"+pins["zip_sha256"], "authenticated digest")
    require(metadata["workflow_run"]["id"] == pins["run_id"] and metadata["workflow_run"]["head_sha"] == pins["source_commit"], "artifact run/source")
    run = json.loads(get(base+"/actions/runs/"+str(pins["run_id"])))
    require(run["head_sha"] == pins["source_commit"] and run["conclusion"] == "success" and run["run_attempt"] == pins["run_attempt"], "accepted run")
    with tempfile.TemporaryDirectory(prefix="x07-exact-accepted-") as directory:
        archive = Path(directory)/"dependencies.zip"
        archive.write_bytes(get(base+"/actions/artifacts/"+str(pins["artifact_id"])+"/zip"))
        require(archive.stat().st_size == metadata["size_in_bytes"], "artifact bytes")
        writes,ledger_bytes,receipt = validate(archive,pins,root)
        receipt["cached_rebuild_outputs_removed"] = invalidate_rebuild_outputs(
            root, rebuild_policy(pins))
        with zipfile.ZipFile(archive) as z:
            for name,wanted in writes:
                data = z.read(name)
                require(sha(data) == wanted, "object changed during restore")
                destination = root/"lean/.lake/build/lib/lean"/name.removeprefix("lean/")
                destination.parent.mkdir(parents=True,exist_ok=True)
                destination.write_bytes(data)
        ledger = root/"lean/.lake/kernel-replay-ok.json"
        ledger.parent.mkdir(parents=True,exist_ok=True)
        ledger.write_bytes(ledger_bytes)
        require(sha(ledger.read_bytes()) == pins["ledger_sha256"], "restored ledger changed")
    Path(args.output).write_text(json.dumps(receipt,indent=2,sort_keys=True)+"\n")
    print(json.dumps(receipt,sort_keys=True))

if __name__ == "__main__":
    main()
