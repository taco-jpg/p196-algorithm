#!/usr/bin/env python3
"""Bind original cached products and exact new sources without invoking Lean."""
from pathlib import Path
import hashlib,json,os,subprocess,sys
root=Path.cwd()
packet=root/'research/checkpoints/serotine10-prior17-seven-native-20261224'
out=Path(os.environ['RUNNER_TEMP'])/'r10-prior17-seven-evidence'
out.mkdir(parents=True,exist_ok=True)
frozen=json.loads((packet/'frozen-gate.json').read_text())
sha=lambda b:hashlib.sha256(b).hexdigest()
after='--after' in sys.argv
partial=frozen['partial_compile']
partial_module=partial['module']
assert partial['status']=='COMPILED_ONLY_NOT_ACCEPTED'
assert partial_module=='P196.Actual196NongrowthAdjacency.PriorSeventeenThird'
assert partial_module in frozen['new_modules'] and not frozen['new_modules'][partial_module]['previously_accepted']
assert partial['fresh_official_replays_still_required']==frozen['new_official_replays_required']==2
assert partial['full_intended_types_still_required']==len(frozen['new_endpoints'])==7
partial_raw=(root/partial['manifest_path']).read_bytes()
assert sha(partial_raw)==partial['manifest_sha256']
partial_manifest=json.loads(partial_raw)
partial_stem=partial_module.replace('.','/')
partial_expected={'lean/'+partial_stem+'.lean'}
partial_expected.update('lean/.lake/build/lib/lean/'+partial_stem+s for s in ['.olean','.olean.hash','.ilean','.ilean.hash','.trace'])
partial_expected.update('lean/.lake/build/ir/'+partial_stem+s for s in ['.c','.c.hash'])
assert set(partial_manifest)==partial_expected and len(partial_manifest)==8
partial_actual={}
for path,pin in partial_manifest.items():
    b=(root/path).read_bytes()
    assert len(b)==pin['bytes'] and sha(b)==pin['sha256'],('compiled-only input changed',path)
    partial_actual[path]={'bytes':len(b),'sha256':sha(b)}
partial_receipt=json.loads((Path(os.environ['RUNNER_TEMP'])/'r10-prior17-seven-partial-reuse/restore-receipt.json').read_text())
assert partial_receipt['status']=='ORIGINAL_COMPILED_ONLY_EIGHT_RESTORED_NOT_ACCEPTED'
assert partial_receipt['products']==partial_actual
assert partial_receipt['original_artifact_sha256']==partial['archive_sha256']
assert partial_receipt['carrier_commit']==partial['carrier_commit']
assert partial_receipt['native_commands']==partial_receipt['new_acceptance_keys']==0
assert not partial_receipt['ledger_modified']
toolchain=(root/'lean/lean-toolchain').read_text().strip()
assert toolchain=='leanprover/lean4:v4.19.0'
assert sha((root/'tools/verify.py').read_bytes())==frozen['unchanged_verifier_sha256']
assert sha((root/frozen['registry_target']).read_bytes())==frozen['registry_sha256']
for module,row in frozen['modules'].items():
    assert sha((root/row['source_path']).read_bytes())==row['source_sha256'],module
    if module in frozen['new_modules']:
        assert (root/row['source_path']).read_bytes()==(root/row['snapshot']).read_bytes(),module
assert sha((root/frozen['intended_audit']['snapshot']).read_bytes())==frozen['intended_audit']['source_sha256']
original=(root/frozen['original_receipt_path']).read_bytes()
assert sha(original)==frozen['original_receipt_sha256']
receipt=json.loads(original)
assert receipt['status']=='complete' and receipt['module_count']==38
assert receipt['native_proof_commands']==0 and not receipt['ledger_modified']
ledger_raw=(root/'lean/.lake/kernel-replay-ok.json').read_bytes()
ledger=json.loads(ledger_raw)
if not after:
    assert sha(ledger_raw)==frozen['original_ledger_sha256'] and len(ledger)==25
    for module in frozen['new_modules']:
        stem=module.replace('.','/')
        if module==partial_module:
            path='lean/.lake/build/lib/lean/'+stem+'.olean'
            assert sha((root/path).read_bytes())==partial_manifest[path]['sha256']
        else:
            assert not (root/('lean/.lake/build/lib/lean/'+stem+'.olean')).exists(),('new module already has object',module)
    assert set(ledger)==set(frozen['old_selected_modules'])
extra_raw=(root/frozen['additional_old_receipt_path']).read_bytes()
assert sha(extra_raw)==frozen['additional_old_receipt_sha256']
extra=json.loads(extra_raw)
assert extra['status']=='PASSED_ORIGINAL_TWO_MODULE_NINE_ENDPOINT_EVIDENCE'
assert extra['source_commit']==frozen['base_commit'] and len(extra['new_modules'])==2
manifest_raw=(root/frozen['additional_old_manifest_path']).read_bytes()
assert sha(manifest_raw)==frozen['additional_old_manifest_sha256']
manifest=json.loads(manifest_raw);assert len(manifest)==16
records=dict(receipt['records'])
for module,row in extra['new_modules'].items():
    assert module not in records
    short=module.rsplit('.',1)[1]
    files={path:meta for path,meta in manifest.items() if Path(path).name.split('.')[0]==short}
    assert len(files)==8
    records[module]={**row,'files':files}
assert len(records)==40
old={}
for module,row in records.items():
    stem=module.replace('.','/')
    source=(root/('lean/'+stem+'.lean')).read_bytes()
    obj=(root/('lean/.lake/build/lib/lean/'+stem+'.olean')).read_bytes()
    trace=(root/('lean/.lake/build/lib/lean/'+stem+'.trace')).read_bytes()
    actual={'source_sha256':sha(source),'object_sha256':sha(obj),'trace_sha256':sha(trace),
            'canonical_replay_key':sha(toolchain.encode()+obj+trace)}
    for k,v in actual.items():assert row[k]==v,(module,k)
    for path,meta in row['files'].items():
        b=(root/path).read_bytes();assert len(b)==meta['bytes'] and sha(b)==meta['sha256'],(module,path)
    if module in frozen['old_selected_modules']:
        assert ledger.get(module)==actual['canonical_replay_key'],(module,'original ledger')
    old[module]=actual
assert len(old)==40 and len(frozen['old_selected_modules'])==25
result={'status':'passed','stage':'after' if after else 'before',
        'source_commit':subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip(),
        'inherited_product_sets':old,'native_commands_by_checker':0,'ledger_modified_by_checker':False,
        'compiled_only_inputs':{'module':partial_module,'source_commit':partial['source_commit'],
          'original_status':'COMPILED_ONLY_NOT_ACCEPTED','products':partial_actual}}
if after:
    before=json.loads((out/'before.json').read_text())
    assert old==before['inherited_product_sets']
    assert result['compiled_only_inputs']==before['compiled_only_inputs']
    (out/'after-original-inputs.json').write_text(json.dumps(result,indent=2)+'\n')
    report_bytes=(out/'verification.json').read_bytes();report=json.loads(report_bytes)
    assert report['status']=='passed' and not report['errors']
    assert report['source_commit']==result['source_commit'] and report['base']==frozen['base_commit']
    assert report['phases']['build']['selected_module_count']==27
    replay=report['phases']['kernel_replay']
    assert replay['status']=='passed' and not replay['errors'] and replay['incomplete_count']==0
    assert replay['module_count']==27 and replay['requested_replay_count']==2 and replay['accepted_unchanged_count']==25
    assert report['phases']['axioms']['endpoint_entries_checked']==159
    observed=report['endpoint_audits']['Actual196NongrowthAdjacency']['observed_axioms']
    for endpoint in frozen['new_endpoints']:
        assert endpoint in observed and set(observed[endpoint])<={'propext','Classical.choice','Quot.sound'}
    new={}
    for module,row in frozen['new_modules'].items():
        stem=module.replace('.','/')
        obj=(root/('lean/.lake/build/lib/lean/'+stem+'.olean')).read_bytes()
        trace=(root/('lean/.lake/build/lib/lean/'+stem+'.trace')).read_bytes()
        key=sha(toolchain.encode()+obj+trace)
        assert replay['accepted_module_keys'][module]==key and ledger.get(module)==key
        new[module]={'source_sha256':row['source_sha256'],'object_sha256':sha(obj),'trace_sha256':sha(trace),'canonical_replay_key':key}
    types=json.loads((out/'types-receipt.json').read_text())
    assert types['status']=='passed' and types['returncode']==0 and set(types['observed_axioms'])==set(frozen['new_endpoints'])
    result.update(new_modules=new,report_sha256=sha(report_bytes),seven_intended_types='passed',main_activation=False)
(out/('after.json' if after else 'before.json')).write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='inherited_product_sets'}))
