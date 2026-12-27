#!/usr/bin/env python3
"""Seal already-collected original review DATA and a deterministic compressed input."""
import base64,gzip,hashlib,json,pathlib
ROOT=pathlib.Path(__file__).resolve().parent
def pin(b):
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest())
raw=(ROOT/"INPUTS.json").read_bytes();report=json.loads((ROOT/"FAILED_ORIGINAL_REVIEW.json").read_bytes())
assert report["status"]=="VERIFIED_ORIGINAL_FAILURE_NO_ADMISSION"
packed=base64.b64encode(gzip.compress(raw,mtime=0))
assert gzip.decompress(base64.b64decode(packed,validate=True))==raw
(ROOT/"INPUTS.json.gzip.base64.txt").write_bytes(packed)
names=["INPUTS.json","INPUTS.json.gzip.base64.txt","review_original.py","collect_original.py","review_failed_original.py","reproduce_failure.py","freeze_failure.py","FAILED_ORIGINAL_REVIEW.json"]
artifacts={n:pin((ROOT/n).read_bytes()) for n in names}
manifest=dict(schema="p196-seven-eleven-repaired-audit-original-failure-reproduction-manifest-v1",status="READY_DATA_ONLY_REPLAY",artifacts=artifacts,original_scope=dict(new_audit=1,new_compile=0,new_replay=0,old_native=0,preserved_successful_stages=2,new_failed_audit=1,full_endpoints=1,arguments=32),prior_review_git_blob="991500c690d452e717e3d905b02b5f87809b0407",commands=[str(pathlib.Path(__file__).resolve().parent/"reproduce_failure.py")],new_reviewer_native=0,provider_original_acquisitions=0,ref_mutations=0,remote_publication="PENDING_EXACT_BLOB_CREATION_AND_READBACK")
(ROOT/"FAILURE_REPRODUCTION_MANIFEST.json").write_text(json.dumps(manifest,ensure_ascii=False,indent=2)+"\n")
print(json.dumps(dict(manifest=pin((ROOT/"FAILURE_REPRODUCTION_MANIFEST.json").read_bytes()),packed_input=artifacts["INPUTS.json.gzip.base64.txt"],report=artifacts["FAILED_ORIGINAL_REVIEW.json"])))
