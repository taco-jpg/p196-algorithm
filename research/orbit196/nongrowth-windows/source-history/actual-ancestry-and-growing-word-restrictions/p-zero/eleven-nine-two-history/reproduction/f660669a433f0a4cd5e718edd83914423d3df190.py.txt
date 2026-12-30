#!/usr/bin/env python3
from pathlib import Path
import hashlib,json

root=Path('/workspace/scratch/p196-manager365-native-recovery/orbit-eleven-nine-peer156')
old=root/'preparation'/'descriptor-attempt'
def enc(x):return json.dumps(x,ensure_ascii=False,indent=2)+'\n'
def pin(s):
    b=s.encode();return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
raw=json.loads((root/'complete-inputs.json').read_text())['inputs']
cfg=json.loads((old/'configuration.json').read_text())
prep=json.loads((old/'reviewer-preparation.json').read_text())
record=json.loads((old/'execution.json').read_text())
prep['status']='CURRENT_REVIEW_WITH_TWO_PRESERVED_REVIEWER_SCHEMA_CORRECTIONS'
prep['reviewer_only_audit_failures'].append(record)
prep['complete_descriptor_attempt_source']=(old/'review.py').read_text()
prep['complete_descriptor_attempt_configuration']=cfg
prep['descriptor_correction']='Compare the three identity fields exactly, retain the complete index/intake descriptor equality, and verify every repository/readback/inline transport field. No candidate artifact changes.'
for role,name in [('reviewer_descriptor_source','review.py'),('reviewer_descriptor_configuration','configuration.json'),('reviewer_descriptor_audit','audit.json'),('reviewer_descriptor_execution','execution.json')]:raw[role]=(old/name).read_text()
raw['reviewer_preparation']=enc(prep)
cfg['input_pins']={k:pin(v) for k,v in raw.items()}
(root/'reviewer-preparation.json').write_text(raw['reviewer_preparation'])
(root/'complete-inputs.json').write_text(enc({'schema':'Orbit.ElevenNinePeer.CompleteInputCapture.v1','inputs':raw}))
(root/'configuration.json').write_text(enc(cfg))
print(enc({'inputs':len(raw),'configuration':pin(enc(cfg)),'preparation':pin(raw['reviewer_preparation']),'complete_raw_bytes':sum(len(x.encode()) for x in raw.values())}))
