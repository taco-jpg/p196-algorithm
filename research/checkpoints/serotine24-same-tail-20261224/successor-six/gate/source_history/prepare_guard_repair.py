#!/usr/bin/env python3
"""Preserve the six-endpoint draft and unfold its exact guard before decide."""
from pathlib import Path
import hashlib,json,re,difflib
R=Path('/workspace/scratch/ee28969dc423/evidence/accepted_successor6_preparation')
original=(R/'P196/NeutralNineCap/EightBulkAcceptedSuccessorCounterexample.lean.txt').read_bytes()
assert hashlib.sha256(original).hexdigest()=='da13b3fd4d1e849faab09de6f52ba7c2c07e081d83831f22529ef8dd88b25554'
old='    simp [bounded]\n  · decide\n  · decide\n'.encode()
new='    simp [bounded]\n  · unfold GenuineGuards\n    decide\n  · decide\n'.encode()
assert original.count(old)==1
repaired=original.replace(old,new,1)
headers=lambda b:re.findall(rb'^theorem\b.*?:=\s*by\b',b,re.M|re.S)
assert headers(original)==headers(repaired) and len(headers(original))==6
assert re.findall(rb'^#print axioms .*$',original,re.M)==re.findall(rb'^#print axioms .*$',repaired,re.M)
v=R/'revisions/guard_unfold001';v.mkdir(parents=True,exist_ok=True)
(v/'EightBulkAcceptedSuccessorCounterexample.lean.txt').write_bytes(repaired)
(v/'original_da13.lean.txt').write_bytes(original)
diff=''.join(difflib.unified_diff(original.decode().splitlines(True),repaired.decode().splitlines(True),fromfile='original_da13.lean.txt',tofile='guard_unfold001.lean.txt')).encode()
(v/'proof_body.patch').write_bytes(diff)
report={'schema':'p196-existing-successor-six-guard-elaboration-repair-v1','status':'SOURCE_ONLY_NOT_COMPILED',
'old_source_sha256':hashlib.sha256(original).hexdigest(),'new_source_sha256':hashlib.sha256(repaired).hexdigest(),'new_source_bytes':len(repaired),'patch_sha256':hashlib.sha256(diff).hexdigest(),
'unchanged_public_theorem_headers':6,'unchanged_printed_endpoint_inventory':6,'direct_import_unchanged':'P196.NeutralNineCap.EightBulkCompleteWidthContinuationV2',
'saved_witness_unchanged':[[0,0],[10,0],[0,1]],'old_witness_computation_reruns':0,
'repair_basis':'The sibling V2 source actually failed instance synthesis for GenuineGuards; its unchanged definition has no Decidable instance. Unfold the same definition before ordinary decide in this pending source. This source has not yet been run, so no actual source-failure claim.',
'future_dependency':'Require the actual accepted V2 source/object/receipt binding. Source da454 is currently failed; no acceptance is presumed.',
'native_processes_launched':0,'mathematical_credit':0}
(v/'source_repair.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps(report,indent=2))
