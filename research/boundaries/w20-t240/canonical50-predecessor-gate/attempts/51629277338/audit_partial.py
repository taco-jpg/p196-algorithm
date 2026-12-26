import hashlib, io, json, pathlib, stat, tarfile, zipfile
import zstandard
ROOT = pathlib.Path("/tmp/p196_frontier_partial_51629277338")
ZIP = ROOT / "partial.zip"
EXPECTED_ZIP = "82e2348d8896894a62f4b569c19313110954f31789c4a2ce5ba282821eb1c0ef"
SOURCE = "2e63c00203543fd28ec3bffc0d5a44b1d162de0f"
def sha(raw): return hashlib.sha256(raw).hexdigest()
def safe(name):
    p = pathlib.PurePosixPath(name)
    assert not p.is_absolute() and name and ".." not in p.parts and "\\" not in name
    return p
raw_zip = ZIP.read_bytes()
assert len(raw_zip) == 11650962 and sha(raw_zip) == EXPECTED_ZIP
with zipfile.ZipFile(io.BytesIO(raw_zip)) as z:
    infos = z.infolist()
    assert len(infos) == 108 and len({i.filename for i in infos}) == 108
    assert len({i.filename.casefold() for i in infos}) == 108
    for i in infos:
        safe(i.filename)
        assert not i.is_dir() and not stat.S_ISLNK(i.external_attr >> 16)
    zip_files = {i.filename: z.read(i) for i in infos}
a = json.loads(zip_files["artifact-source.json"])
m = json.loads(zip_files["cache-files.json"])
assert a["status"] == m["status"] == "UNACCEPTED_PARTIAL_CANONICAL_OUTPUTS"
assert a["source_commit"] == SOURCE and a["acceptance_inferred"] is False and a["ledger_modified"] is False
assert a["environment"]["GITHUB_RUN_ID"] == "51629277338"
assert a["environment"]["GITHUB_SHA"] == SOURCE
assert a["inputs_sha256"] == "334890a9ab9f1ef9536d8e279ac80aa0d7ecf23202c5bceeecdb031645a312f0"
assert set(zip_files) == set(a["preserved_files"]) | {"artifact-source.json", a["archive"]}
for name,pin in a["preserved_files"].items():
    assert len(zip_files[name]) == pin["bytes"] and sha(zip_files[name]) == pin["sha256"], name
compressed = zip_files[a["archive"]]
assert len(compressed) == a["archive_bytes"] and sha(compressed) == a["archive_sha256"]
assert len(m["modules"]) == len(a["current_import_closure_sha256"]) == 87
for module,digest in a["current_import_closure_sha256"].items():
    source_name = "sources/lean/" + module.replace(".", "/") + ".lean"
    assert sha(zip_files[source_name]) == digest, module
declared = m["files"]
expanded_bound = sum(v["bytes"] for v in declared.values()) + 16*1024*1024
tar_bytes = zstandard.ZstdDecompressor().decompress(compressed, max_output_size=expanded_bound)
cache = {}
with tarfile.open(fileobj=io.BytesIO(tar_bytes), mode="r:") as tf:
    entries=tf.getmembers()
    assert len(entries) == len(declared) == 591 and len({e.name for e in entries}) == 591
    assert {e.name for e in entries} == set(declared)
    for e in entries:
        safe(e.name)
        assert e.name.startswith(".lake/") and e.isfile() and not e.issym() and not e.islnk()
        data=tf.extractfile(e).read(); pin=declared[e.name]
        assert len(data) == e.size == pin["bytes"] and sha(data) == pin["sha256"], e.name
        cache[e.name]=data
ledger_raw=cache[m["ledger"]]; ledger=json.loads(ledger_raw)
cfg=json.loads(zip_files["evidence/INPUTS.json"])
binding=json.loads(zip_files["evidence/w20-downstream-input-binding.json"])
report=json.loads(zip_files["evidence/w20-downstream-verification.json"])
resource=json.loads(zip_files["evidence/w20-resource-monitor.json"])
assert report["source_commit"] == resource["source_commit"] == SOURCE
assert report["status"] == "failed" and report["phases"]["build"]["status"] == "failed"
assert "kernel_replay" not in report["phases"] and not resource["violations"]
toolchain=zip_files["evidence/lean-toolchain"].decode().strip()
assert toolchain == report["toolchain"]
actual={}
for module in m["modules"]:
    stem=".lake/build/lib/lean/"+module.replace(".","/")
    if stem+".olean" not in cache: continue
    h=hashlib.sha256(toolchain.encode());h.update(cache[stem+".olean"])
    if stem+".trace" in cache:h.update(cache[stem+".trace"])
    actual[module]={"actual_key":h.hexdigest(),"olean_sha256":sha(cache[stem+".olean"]),
      "trace_sha256":sha(cache[stem+".trace"]) if stem+".trace" in cache else None,
      "actual_saved_ledger_key":ledger.get(module),"actual_ledger_match":ledger.get(module)==h.hexdigest(),
      "attempt_compile_replay_seconds":resource["module_totals_seconds"].get(module,0)}
prior=dict(binding["accepted37_module_keys"])
prior.update(binding["ports_accepted_module_keys"])
prior["P196.W20ScalarT240.MovingNineTail"]=binding["generic_accepted_key"]
assert len(prior)==40
mismatch={mod:{"expected":key,"actual":actual.get(mod,{}).get("actual_key")} for mod,key in prior.items() if actual.get(mod,{}).get("actual_key")!=key}
selected={p.removeprefix("lean/").removesuffix(".lean").replace("/",".") for p in cfg["source_files"]}
assert len(selected)==50
fresh=sorted(selected-set(prior))
compiled=[mod for mod in fresh if mod in actual]
missing=[mod for mod in fresh if mod not in actual]
out=ROOT/"validated";out.mkdir(exist_ok=True)
for name,data in zip_files.items():
    dest=out.joinpath(*safe(name).parts);dest.parent.mkdir(parents=True,exist_ok=True)
    assert not dest.is_symlink()
    dest.write_bytes(data)
(ROOT/"actual-ledger.json").write_bytes(ledger_raw)
(ROOT/"module-objects.json").write_text(json.dumps(actual,indent=2,sort_keys=True)+"\n")
summary={"schema":"p196-attempt51629277338-partial-intake-v1","status":"HASH_VERIFIED_UNACCEPTED_PARTIAL_OUTPUTS",
 "source_commit":SOURCE,"run_id":51629277338,"job_id":159584264542,"artifact_id":17785707199,
 "zip":{"bytes":len(raw_zip),"sha256":sha(raw_zip)},"archive":{"name":a["archive"],"bytes":len(compressed),"sha256":sha(compressed)},
 "zip_members_verified":108,"preserved_file_hashes_verified":len(a["preserved_files"]),"tar_members_verified":591,
 "local_import_sources_verified":87,"modules_with_olean":len(actual),"selected_prior_keys":40,
 "prior_key_mismatches":mismatch,"actual_ledger_entries":len(ledger),"actual_ledger_sha256":sha(ledger_raw),
 "fresh_compiled_unreplayed":compiled,"fresh_missing":missing,"resource_violations":resource["violations"],
 "resource_receipt_sha256":sha(zip_files["evidence/w20-resource-monitor.json"]),
 "canonical_receipt_sha256":sha(zip_files["evidence/w20-downstream-verification.json"]),
 "raw_module_resource_seconds":resource["module_totals_seconds"],
 "compiler_or_replay_invoked_by_intake":False,"ledger_modified":False,"acceptance_inferred":False}
(ROOT/"intake.json").write_text(json.dumps(summary,indent=2,sort_keys=True)+"\n")
print(json.dumps({k:summary[k] for k in ["status","zip_members_verified","tar_members_verified","local_import_sources_verified","modules_with_olean","prior_key_mismatches","actual_ledger_entries","fresh_compiled_unreplayed","fresh_missing","resource_violations"]},indent=2))
