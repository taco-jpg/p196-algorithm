#!/usr/bin/env python3
"""Read-only independent binding of the frozen prior10 verification inputs."""
from pathlib import Path, PurePosixPath
import hashlib, io, json, re, zipfile
candidate=Path('/workspace/scratch/8614d5bda595/prior10-native-candidate')
packet=candidate/'research/checkpoints/serotine10-prior10-native-20261224'
original=Path('/tmp/p196-r17-recovery/repo/research/checkpoints/serotine10-000-adjacent-20261224/integration')
head=Path('/tmp/p196-r17-recovery/head3/research/checkpoints/serotine10-one-nine-growth-head-20261224/attempts/ci51669619419/original-artifact.zip')
sha=lambda b:hashlib.sha256(b).hexdigest()
frozen=json.loads((packet/'frozen-gate.json').read_text())
old_registry=json.loads((candidate/'base-registry.json').read_text())['Actual196NongrowthAdjacency']
new_registry=json.loads((candidate/frozen['registry_target']).read_text())['Actual196NongrowthAdjacency']
assert len(frozen['new_modules'])==2 and len(frozen['new_endpoints'])==9
assert len(old_registry['modules'])==23 and len(old_registry['endpoints'])==143
assert len(new_registry['modules'])==25 and len(new_registry['endpoints'])==152
assert new_registry['modules']==old_registry['modules']+list(frozen['new_modules'])
assert new_registry['endpoints']==old_registry['endpoints']+frozen['new_endpoints']
assert set(new_registry['roots'])-set(old_registry['roots'])==set(frozen['new_modules'])
assert set(old_registry['roots'])<=set(new_registry['roots'])
for endpoint,module in old_registry['endpoint_modules'].items():
    assert new_registry['endpoint_modules'][endpoint]==module
assert set(new_registry['endpoint_modules'])-set(old_registry['endpoint_modules'])==set(frozen['new_endpoints'])
assert sha((candidate/frozen['registry_target']).read_bytes())==frozen['registry_sha256']
for name,row in frozen['new_modules'].items():
    content=(candidate/row['source_path']).read_bytes()
    assert content==(candidate/row['snapshot']).read_bytes()
    assert len(content)==row['source_bytes'] and sha(content)==row['source_sha256']
    assert row['previously_accepted'] is False
audit=(candidate/frozen['intended_audit']['snapshot']).read_bytes()
assert sha(audit)==frozen['intended_audit']['source_sha256']
scope=candidate/'research/checkpoints/serotine18-prior-clock10-20261224'
six=(scope/'ImportedAudit.lean.txt').read_text()
three=(scope/'no-eight/ImportedAudit.lean.txt').read_text()
body=lambda s:[line for line in s.splitlines() if line.strip() and not line.startswith('import ')]
assert body(audit.decode())==body(six)+body(three)
assert len(re.findall(r'^example\b',audit.decode(),re.M))==9
assert len(re.findall(r'^#print axioms\b',audit.decode(),re.M))==9
original_parts=[original/'ci51664889811'/('original-ci-artifact.zip.part%02d'%i) for i in range(1,4)]
assembled=b''.join(p.read_bytes() for p in original_parts)
assert assembled==(original/'ci51664889811/original-ci-artifact.zip').read_bytes()
assert len(assembled)==16934928 and sha(assembled)=='71bc545db30357e6a892e85c7519cd8f5c391cd5fa0a7d93d0cdc58822c214ab'
companion=(original/'ci51667212150/existing-c-companions.zip').read_bytes()
assert len(companion)==120616 and sha(companion)=='c6f827968822c457bdc979bc7bf0a9342dff64364ec0b9813a4c9a53226b12a4'
sources={};products={};archives=[]
def inspect(data,label):
    archives.append({'label':label,'bytes':len(data),'sha256':sha(data)})
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        for info in z.infolist():
            if info.is_dir():continue
            content=z.read(info)
            if info.filename.endswith('.zip'):
                inspect(content,label+'::'+info.filename)
                continue
            if info.filename.startswith('lean/'):
                relative=info.filename
            elif '/lean/' in info.filename:
                relative='lean/'+info.filename.split('/lean/',1)[1]
            else:continue
            assert '..' not in PurePosixPath(relative).parts
            group=products if relative.startswith('lean/.lake/build/') else sources if relative.startswith('lean/P196/') and relative.endswith('.lean') else None
            if group is not None:
                if relative in group:assert group[relative]==content,(label,relative)
                group[relative]=content
inspect(assembled,'original51664889811')
inspect(companion,'original51667212150-C-only')
receipt_bytes=(original/'ci51667212150/original-receipt.json').read_bytes()
assert sha(receipt_bytes)==frozen['original_receipt_sha256']
receipt=json.loads(receipt_bytes)
assert receipt['status']=='complete' and receipt['module_count']==38 and receipt['native_proof_commands']==0 and receipt['ledger_modified'] is False
raw_head=head.read_bytes()
assert len(raw_head)==12863801 and sha(raw_head)=='070d332f6b801f2c195a65d5cc1fa594798ef4e24ab15f3120ce051d9eecddbd'
with zipfile.ZipFile(io.BytesIO(raw_head)) as z:
    ledger=z.read('p196-algorithm/p196-algorithm/lean/.lake/kernel-replay-ok.json')
assert ledger==(packet/'original-kernel-replay-ok.json').read_bytes()
assert len(ledger)==2771 and sha(ledger)==frozen['original_ledger_sha256']
accepted=json.loads(ledger)
assert set(accepted)==set(frozen['old_selected_modules']) and len(accepted)==23
bound={}
for module,row in receipt['records'].items():
    stem=module.replace('.','/')
    source=sources['lean/'+stem+'.lean']
    obj=products['lean/.lake/build/lib/lean/'+stem+'.olean']
    trace=products['lean/.lake/build/lib/lean/'+stem+'.trace']
    observed={'source_sha256':sha(source),'object_sha256':sha(obj),'trace_sha256':sha(trace),'canonical_replay_key':sha(b'leanprover/lean4:v4.19.0'+obj+trace)}
    for key,value in observed.items():assert value==row[key],(module,key)
    for path,meta in row['files'].items():
        b=products[path];assert len(b)==meta['bytes'] and sha(b)==meta['sha256'],(module,path)
    if module in frozen['old_selected_modules']:
        assert accepted[module]==observed['canonical_replay_key']
        for key,value in observed.items():assert frozen['modules'][module][key]==value,(module,key,'frozen')
    bound[module]=observed
assert len(bound)==38
result={'status':'READ_ONLY_INPUT_BINDING_PASS','module_scope':25,'existing_modules':23,'new_modules':2,'registered_endpoints':152,'new_intended_types':9,
        'audit_bodies_unchanged_except_import_grouping_and_blank_lines':True,'original_product_sets':38,'original_source_pins':38,'original_ir_companions':76,
        'original_ledger_entries':23,'original_ledger_bytes':2771,'original_ledger_sha256':sha(ledger),'ledger_synthesized':False,
        'native_commands':0,'archives':archives,'bound_original_sets':bound,
        'controller_hashes':{name:sha((packet/name).read_bytes()) for name in ['restore-original-products.py','check-bound-products.py','run-intended-types.py','frozen-gate.json','ImportedTypes.lean.txt']}}
(packet/'independent-input-review-r18.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({key:value for key,value in result.items() if key not in ['bound_original_sets','archives']},indent=2))
