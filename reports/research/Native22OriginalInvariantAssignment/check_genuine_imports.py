#!/usr/bin/env python3
"""Read-only check of all163 genuine imports and their separate historical evidence."""
import hashlib,json,os,subprocess,sys
from pathlib import Path

CONSUMER_SHA="c0ce7c73a1c1a6a70a9d64aae11312ccd0b9a35f669369593be3061451155112"

def need(ok,message):
    if not ok:
        raise ValueError(message)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    need(__debug__,"Python optimization is forbidden")
    root=Path.cwd()
    here=Path(__file__).resolve().parent
    source=json.loads((here/"source_manifest.json").read_text())
    pin=source["genuine_import_cache"]
    need(pin["status"]=="BOUND_COMPLETED_FULL_IMPORT_CLOSURE","The full import export is not bound")
    consumer=here/"restore_import_cache.py"
    need(sha(consumer)==CONSUMER_SHA==pin["consumer_sha256"],"Genuine consumer changed")
    output=Path(sys.argv[1])
    evidence=output.with_name(output.stem+".consumer.json")
    need(not output.exists() and not evidence.exists(),"Use fresh readback receipts")
    command=[sys.executable,str(consumer),"check","--root",str(root),
        "--bundle-root",str(Path(os.environ["RUNNER_TEMP"])/pin["download_subdirectory"]/pin["bundle_directory"]),
        "--bundle-json",pin["bundle_filename"],"--bundle-sha256",pin["bundle_sha256"],
        "--receipt",str(evidence)]
    for module in source["common_dependency_source_pin"]:
        command.extend(["--required-root",module])
    subprocess.run(command,check=True)
    checked=json.loads(evidence.read_text())
    need(checked["schema"]=="p196-genuine-import-cache-transfer-v3" and
         checked["status"]=="PASS_GENUINE_CACHE_PRESENT" and
         checked["validated_modules"]==pin["modules"] and len(pin["modules"])==163 and
         checked["historical_official_keys"]==pin["retained_accepted_keys"] and
         len(checked["historical_official_keys"])==15 and checked["cache_only_module_count"]==148 and
         checked["live_trace_acceptance_not_inferred"] is True and
         checked["ledger_writes"]==checked["official_kernel_replays"]==0 and
         all(row["action"]=="reused-identical" for row in checked["actions"]),
         "Full live import cache or original historical evidence differs")
    derived=checked.get("derived_optional_hashes",[])
    query=checked.get("toolchain_hash_query")
    if derived:
        need(checked["lean_invocations"]==2 and isinstance(query,dict) and
             query["status"]=="PASSED" and
             query["source_sha256"]==pin["hash_query_sha256"] and
             query["lean_binary_sha256"]=="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023" and
             query["file_count"]==len(derived) and
             query["project_modules_imported"]==query["project_compilations"]==
             query["official_kernel_replays"]==0 and
             query["timeout_seconds"]==120 and query["maximum_address_space_bytes"]==8*1024**3 and
             all(row["status"]=="MATCHES_PINNED_LAKE_BINARY_HASH" and
                 row["cache_path"].endswith(".hash") and
                 row["observed_ascii"]==row["expected_ascii_from_pinned_Lake"] for row in derived),
             "Read-only SDK hash validation is incomplete or differently scoped")
    else:
        need(checked["lean_invocations"]==0 and query is None,
             "Unexpected runtime invocation without a derived sidecar")
    record={"schema":"p196-core-facts-genuine-import-readback-v3",
        "status":"PASS_FULL_GENUINE_IMPORTS_READ_ONLY",
        "bundle_sha256":pin["bundle_sha256"],"consumer_receipt_sha256":sha(evidence),
        "validated_modules":checked["validated_modules"],
        "historical_official_keys":checked["historical_official_keys"],
        "live_trace_acceptance_not_inferred":True,"cache_writes":0,
        "ledger_writes":0,"official_kernel_replays":0,
        "lean_invocations":checked["lean_invocations"],"project_compilations":0,
        "toolchain_hash_query":query,"derived_optional_hashes":derived}
    output.parent.mkdir(parents=True,exist_ok=True)
    output.write_text(json.dumps(record,indent=2)+"\n")
    print(json.dumps({"status":record["status"],"modules":163,"historical_roots":15}))

if __name__=="__main__":
    main()
