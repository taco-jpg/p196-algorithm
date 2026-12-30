#!/usr/bin/env python3
from pathlib import Path
import json,hashlib
ROOT=Path('/workspace/scratch/p196-manager365-native-recovery/cap-nine-eighteen-peer158')
AUTHOR=Path('/workspace/scratch/p196-manager365-native-recovery/orbit-nine-eighteen158-native-local/author-current004')
def dump(x):return json.dumps(x,indent=2,ensure_ascii=False)+'\n'
def pin(text):
 b=text.encode();return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
raw=json.loads((AUTHOR/'complete-inputs.json').read_text())['inputs']
output_roles={'current-api.json':'CurrentAPI','current-contract.json':'CurrentContract','current-closure.json':'CurrentClosure','current-history.json':'CurrentHistory','current-scope.json':'CurrentScope','current-bottleneck.json':'CurrentBottleneck','author-data-audit.json':'CurrentAuthorAudit'}
for name,role in output_roles.items():raw[role]=(AUTHOR/'outputs-attempt002'/name).read_text()
for name,role in [('intake.json','CurrentAuthorIntake'),('index.json','CurrentAuthorIndex'),('helpers.json','CurrentAuthorHelpers')]:raw[role]=(AUTHOR/name).read_text()
raw['CurrentAuthorReproduction']=(ROOT/'author-reproduction/reproduction.json').read_text()
raw['CurrentIndependentAuthorComparison']=(ROOT/'author-reproduction/whole-comparisons.json').read_text()
raw['CurrentDocumentTransport']=(AUTHOR/'document-delta-transport.json').read_text()
raw['CurrentAuthorStandaloneBuilder']=(AUTHOR/'build_author.py').read_text()
raw['CurrentAuthorConfiguration']=(AUTHOR/'outputs-attempt002/configuration.json').read_text()
raw['CurrentAuthorInputBundle']=(AUTHOR/'complete-inputs.json').read_text()
raw['CurrentAuthorWholeComparisons']=(AUTHOR/'whole-output-comparisons.json').read_text()
for i in range(3):raw['CurrentDocumentPart'+str(i)]=(ROOT/'inputs'/('document-delta-part'+str(i+1)+'.txt')).read_text()
raw['OriginalCap342Bindings']=(ROOT/'inputs/original-cap342-bindings.json').read_text()
raw['ReviewerMaterializationCorrection']=(ROOT/'local-materialization-correction.json').read_text()
cfg=json.loads((ROOT/'configuration-seed.json').read_text())
cfg['input_pins']={role:pin(text) for role,text in raw.items()}
cfg['author_output_roles']=output_roles
(ROOT/'complete-review-inputs.json').write_text(dump({'inputs':raw}))
(ROOT/'configuration.json').write_text(dump(cfg))
print(dump({'input_roles':len(raw),'raw_text_bytes':sum(len(t.encode()) for t in raw.values()),'configuration':pin(dump(cfg))}).rstrip())
