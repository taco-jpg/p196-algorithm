#!/usr/bin/env python3
"""Recover exact immutable Native699 failure evidence; no compilation or intake."""
from pathlib import Path
import hashlib, importlib.util, json, os, sys, zipfile
sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent
OUT = Path(os.environ["P196_RECOVERY_OUT"]).resolve()
OUT.mkdir(parents=True, exist_ok=True)
ART = {"id":18131630626,"size_in_bytes":946408404,"sha256":"d0451fd4de86c852bd2fdeca2d5f755fb88e7b891de9c6d9a2ee062a5cb9c14c"}
path = ROOT / "historical_inventory_downloader.py"
assert hashlib.sha256(path.read_bytes()).hexdigest()=="904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb"
spec=importlib.util.spec_from_file_location("native699_recovery_downloader",path)
downloader=importlib.util.module_from_spec(spec);spec.loader.exec_module(downloader)
archive_path=OUT/"original699.zip"
status=downloader.download_artifact("taco-jpg/p196-algorithm",ART,archive_path,os.environ["P196_GITHUB_TOKEN"])
with zipfile.ZipFile(archive_path) as archive:
    def exact(suffix):
        rows=[x for x in archive.infolist() if x.filename.endswith(suffix)]
        assert len(rows)==1 and not rows[0].flag_bits&1 and rows[0].file_size<16*1024*1024
        data=archive.read(rows[0]);assert len(data)==rows[0].file_size
        return data
    original=exact("p196_native699_kernel_high_three/evidence/original_result.json")
    value=json.loads(original)
    assert value["schema"]=="p196-native699-original/v1" and value["verified_prefix_count"]==0
    assert value["plan_sha256"]=="920e53bc23fd56289d27fef01f5a10952b8732b428d55f69ab1705fe7df90a9a"
    assert value["manifest_sha256"]=="1a5e98e38541845d9acd489530d9ca8b53eea531205b3597a6cfa02401fee35c"
    assert value["accepted_count"]==777 and value["accepted_compile_calls"]==0 and value["accepted_replay_calls"]==0
    assert len(value["original_builder_receipts"])==1 and len(value["unattempted_targets"])==119
    row=value["original_builder_receipts"][0]
    receipt_bytes=exact(row["path"].split("/p196_native699_kernel_high_three/")[1])
    assert hashlib.sha256(receipt_bytes).hexdigest()==row["sha256"]
    rec=json.loads(receipt_bytes);assert rec["passed"] is False and len(rec["steps"])==1
    step=rec["steps"][0];assert step["name"]=="compile" and step["exit_code"]==1
    log=exact(step["log"].split("/p196_native699_kernel_high_three/")[1])
    assert hashlib.sha256(log).hexdigest()==step["log_sha256"]
(OUT/"original_result.json").write_bytes(original)
(OUT/"receipt.json").write_bytes(receipt_bytes)
(OUT/"compile.log").write_bytes(log)
report={"schema":"p196-native699-exact-artifact-recovery/v1","status":"RECOVERED_ZERO_CREDIT_FAILURE","artifact":ART,"download_status":status,"original_result_text":original.decode("utf-8"),"receipt_text":receipt_bytes.decode("utf-8"),"compile_log_text":log.decode("utf-8"),"lean_calls":0,"original_job_log_calls":0,"intake_calls":0,"new_admissions":0}
print(json.dumps(report,sort_keys=True),flush=True)
archive_path.unlink()
