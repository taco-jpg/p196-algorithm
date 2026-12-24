#!/usr/bin/env python3
"""Read three original accepted artifact receipts; no proof or archive mutation."""
import hashlib,json,os
from pathlib import Path
donor=Path(os.environ["RUNNER_TEMP"])/"serotine90-product-receipt-donor"
bindings=json.loads((donor/"artifact-bindings.json").read_text())
assert bindings["source_commit"]=="6b52da02f5a26d103f0ab94d2e08d0446b8c6c44"
assert str(bindings["run_id"])=="51671323850"
assert bindings["missing"]==[]
report=json.loads((donor/"serotine90-product-verification.json").read_text())
assert report["source_commit"]==bindings["source_commit"]
assert report["status"]=="passed" and report["errors"]==[]
keys={
 "P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleCollar":"cf0a6ac30c59ace01662e581978d68f82906e847d0ffb6a5f7827060c53bdd66",
 "P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleBoundary":"cf64e40181295f1284a037f1d491c6d7c760b6949a5d4119c2fb038d720e2966"}
assert set(report["requested_build_modules"])==set(keys)
replay=report["phases"]["kernel_replay"]
assert replay["accepted_module_keys"]==keys
assert replay["requested_replay_count"]==2 and replay["accepted_unchanged_count"]==0
assert report["phases"]["axioms"]["endpoint_entries_checked"]==6
ledger=json.loads((donor/"lean/.lake/kernel-replay-ok.json").read_text())
assert all(ledger.get(k)==v for k,v in keys.items())
pins={}
for name in ["artifact-bindings.json","serotine90-product-verification.json","lean/.lake/kernel-replay-ok.json"]:
 data=(donor/name).read_bytes()
 pin={"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()}
 if name!="artifact-bindings.json":
  assert bindings["files"][name]["bytes"]==pin["bytes"]
  assert bindings["files"][name]["sha256"]==pin["sha256"]
 pins[name]=pin
print(json.dumps({"status":"ORIGINAL_RECEIPT_PINS_READ","original_run":51671323850,"original_artifact":17801434619,"pins":pins,"compiler_invocations":0,"replay_invocations":0,"archive_writes":0},sort_keys=True))
