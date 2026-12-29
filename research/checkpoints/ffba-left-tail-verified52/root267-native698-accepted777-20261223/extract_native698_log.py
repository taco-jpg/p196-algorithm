#!/usr/bin/env python3
"""Read only the exact Native698 compile log; invoke no Lean executable."""
from pathlib import Path
import hashlib
import importlib.util
import json
import os
import sys
import zipfile
sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent
OUT = Path(os.environ["P196_LOG_EXTRACT_OUT"]).resolve()
OUT.mkdir(parents=True, exist_ok=True)
DOWNLOADER_SHA = "904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb"
LOG_SHA = "506b6fd389257b2e9291f3979a557e499cbc4bc9099b249de152598aa705752b"
ART = {"id":18129088455,"size_in_bytes":927583094,"sha256":"000e29369ade3b1cb5cdcefc3ab0c1c8c43e66537fd7ea2f3faacf8bd9a2943b"}
suffix = "lean/verification/P196_UniformCapLeftTailDynamics_RootEightPhaseTwentyFourLowNinePrefixObstruction/20261229T084620978184Z/compile.log"
path = ROOT / "historical_inventory_downloader.py"
if hashlib.sha256(path.read_bytes()).hexdigest() != DOWNLOADER_SHA:
    raise RuntimeError("Downloader source differs")
spec = importlib.util.spec_from_file_location("native698_exact_log_downloader", path)
downloader = importlib.util.module_from_spec(spec)
spec.loader.exec_module(downloader)
archive_path = OUT / "original698.zip"
status = downloader.download_artifact("taco-jpg/p196-algorithm", ART, archive_path, os.environ["P196_GITHUB_TOKEN"])
with zipfile.ZipFile(archive_path) as archive:
    entries = [x for x in archive.infolist() if x.filename.endswith(suffix)]
    if len(entries) != 1:
        raise RuntimeError("Exact compile log member count differs")
    entry = entries[0]
    if entry.flag_bits & 1 or entry.file_size > 16 * 1024 * 1024:
        raise RuntimeError("Unexpected compile log member")
    data = archive.read(entry)
    if len(data) != entry.file_size or hashlib.sha256(data).hexdigest() != LOG_SHA:
        raise RuntimeError("Original compile log digest differs")
    content = data.decode("utf-8")
(OUT / "compile.log").write_bytes(data)
receipt = {"schema":"p196-native698-exact-log-extract/v1","status":"EXACT_ORIGINAL_LOG_EXTRACTED","artifact":ART,"download_status":status,"member":entry.filename,"log_bytes":len(data),"log_sha256":LOG_SHA,"lean_calls":0,"accepted_compile_calls":0,"accepted_replay_calls":0,"original_job_log_calls":0,"intake_calls":0}
(OUT / "receipt.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n",encoding="utf-8")
print(json.dumps({"schema":"p196-native698-exact-log-content/v1","receipt":receipt,"content":content},sort_keys=True),flush=True)
archive_path.unlink()
