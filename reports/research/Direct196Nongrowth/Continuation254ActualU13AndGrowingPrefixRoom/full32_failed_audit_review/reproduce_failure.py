#!/usr/bin/env python3
"""Replay only the frozen DATA review; no original proof process is invoked."""
import base64,gzip,hashlib,importlib.util,json,pathlib,sys
ROOT=pathlib.Path(__file__).resolve().parent
def pin(b):
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest())
manifest=json.loads((ROOT/"FAILURE_REPRODUCTION_MANIFEST.json").read_bytes())
for name in ["review_original.py","review_failed_original.py","collect_original.py","reproduce_failure.py"]:
 assert pin((ROOT/name).read_bytes())==manifest["artifacts"][name],name
input_path=ROOT/"INPUTS.json"
if not input_path.is_file():
 packed=(ROOT/"INPUTS.json.gzip.base64.txt").read_bytes()
 assert pin(packed)==manifest["artifacts"]["INPUTS.json.gzip.base64.txt"]
 raw=gzip.decompress(base64.b64decode(packed,validate=True))
 assert pin(raw)==manifest["artifacts"]["INPUTS.json"]
 input_path.write_bytes(raw)
raw=input_path.read_bytes();assert pin(raw)==manifest["artifacts"]["INPUTS.json"]
expected=(ROOT/"FAILED_ORIGINAL_REVIEW.json").read_bytes();assert pin(expected)==manifest["artifacts"]["FAILED_ORIGINAL_REVIEW.json"]
checker=ROOT/"review_failed_original.py";spec=importlib.util.spec_from_file_location("frozen_seven_eleven_original_reviewer",checker);module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
result=module.review(json.loads(raw),pin(raw),pin(checker.read_bytes()))
actual=(json.dumps(result,ensure_ascii=False,indent=2)+"\n").encode()
assert actual==expected,"whole original-review report differs"
(ROOT/"FAILED_ORIGINAL_REPLAY.json").write_bytes(actual)
receipt=dict(schema="p196-seven-eleven-repaired-audit-original-failure-reproduction-v1",status="PASS_EXACT_WHOLE_REPORT",input=pin(raw),checker=pin(checker.read_bytes()),report=pin(actual),check_count=result["check_count"],finding_count=result["finding_count"],new_native_processes=0,provider_original_acquisitions=0,ref_mutations=0)
receipt_raw=(json.dumps(receipt,ensure_ascii=False,indent=2)+"\n").encode();(ROOT/"FAILURE_REPRODUCTION_RESULT.json").write_bytes(receipt_raw)
print(json.dumps(dict(receipt=pin(receipt_raw),report=pin(actual),checks=result["check_count"],findings=result["finding_count"],native=0)))
