#!/usr/bin/env python3
"""Bind original cached products and exact new sources without invoking Lean."""
from pathlib import Path
import hashlib,json,os,subprocess,sys
root=Path.cwd()
packet=root/'research/checkpoints/serotine10-fifth-six-native-20261224'
out=Path(os.environ['RUNNER_TEMP'])/'r10-fifth-six-evidence'
out.mkdir(parents=True,exist_ok=True)
frozen=json.loads((packet/'frozen-gate.json').read_text())
sha=lambda b:hashlib.sha256(b).hexdigest()
after='--after' in sys.argv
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
    assert sha(ledger_raw)==frozen['original_ledger_sha256'] and len(ledger)==29
    for module in frozen['new_modules']:
        stem=module.replace('.','/')
        obj_path=root/('lean/.lake/build/lib/lean/'+stem+'.olean')
        if module==frozen['partial_compile_reuse']['module']:
            assert obj_path.exists(),('Original compiled-only product missing',module)
            assert module not in ledger,('Compiled-only product must not be accepted',module)
        else:
            assert not obj_path.exists(),('Unbound new module already has object',module)
    assert set(ledger)==set(frozen['old_selected_modules'])
extra_raw=(root/frozen['additional_old_receipt_path']).read_bytes()
assert sha(extra_raw)==frozen['additional_old_receipt_sha256']
extra=json.loads(extra_raw)
assert extra['status']=='PASSED_ORIGINAL_TWO_MODULE_NINE_ENDPOINT_EVIDENCE'
assert extra['source_commit']==frozen['additional_old_source_commit'] and len(extra['new_modules'])==2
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
latest_raw=(root/frozen['latest_old_receipt_path']).read_bytes()
assert sha(latest_raw)==frozen['latest_old_receipt_sha256']
latest=json.loads(latest_raw)
assert latest['status']=='PASSED_ORIGINAL_TWO_MODULE_SEVEN_ENDPOINT_EVIDENCE'
assert latest['source_commit']==frozen['latest_old_source_commit']
assert len(latest['new_modules'])==2 and latest['selected_modules']==27
assert latest['official_replays']==2 and latest['accepted_reused_keys']==25
latest_manifest_raw=(root/frozen['latest_old_manifest_path']).read_bytes()
assert sha(latest_manifest_raw)==frozen['latest_old_manifest_sha256']
latest_manifest=json.loads(latest_manifest_raw);assert len(latest_manifest)==16
for module,row in latest['new_modules'].items():
    assert module not in records
    short=module.rsplit('.',1)[1]
    files={path:meta for path,meta in latest_manifest.items() if Path(path).name.split('.')[0]==short}
    assert len(files)==8
    records[module]={**row,'files':files}
forward_raw=(root/frozen['forward_old_receipt_path']).read_bytes()
assert sha(forward_raw)==frozen['forward_old_receipt_sha256']
forward=json.loads(forward_raw)
assert forward['status']=='ACCEPTED_FROM_ORIGINAL_ACTUAL_EVIDENCE'
assert forward['source_commit']==frozen['forward_old_source_commit']==frozen['base_commit']
assert len(forward['new_modules'])==2 and forward['actual_replay']['module_count']==29
assert forward['actual_replay']['status']=='passed' and forward['actual_replay']['incomplete_count']==0
assert forward['actual_replay']['requested_replay_count']==2 and forward['actual_replay']['accepted_unchanged_count']==27
assert forward['full_intended_type_audit']['status']=='passed' and forward['full_intended_type_audit']['returncode']==0
assert len(forward['full_intended_type_audit']['observed_axioms'])==4
forward_manifest_raw=(root/frozen['forward_old_manifest_path']).read_bytes()
assert sha(forward_manifest_raw)==frozen['forward_old_manifest_sha256']
forward_manifest=json.loads(forward_manifest_raw);assert len(forward_manifest)==16
for module,row in forward['new_modules'].items():
    assert module not in records
    short=module.rsplit('.',1)[1]
    files={path:meta for path,meta in forward_manifest.items() if Path(path).name.split('.')[0]==short}
    assert len(files)==8
    records[module]={**row,'files':files}
assert len(records)==44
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
assert len(old)==44 and len(frozen['old_selected_modules'])==29
partial_spec=frozen['partial_compile_reuse']
partial_raw=(root/partial_spec['manifest_path']).read_bytes()
assert sha(partial_raw)==partial_spec['manifest_sha256']
partial=json.loads(partial_raw)
assert partial['status']=='COMPILED_ONLY_OFFICIAL_REPLAY_AND_FULL_TYPES_PENDING'
assert partial['module']==partial_spec['module'] and len(partial['files'])==8
assert partial['accepted_replay_key'] is None and not partial['ledger_modified']
partial_expected={path:{'bytes':pin['bytes'],'sha256':pin['sha256']} for path,pin in partial['files'].items()}
partial_observed={}
for path in partial_expected:
    target=root/path
    if target.exists():
        b=target.read_bytes();partial_observed[path]={'bytes':len(b),'sha256':sha(b)}
    else:partial_observed[path]=None
result={'status':'passed','stage':'after' if after else 'before',
        'source_commit':subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip(),
        'inherited_product_sets':old,'native_commands_by_checker':0,'ledger_modified_by_checker':False,
        'compiled_only_original_q17_products':partial_observed,
        'compiled_only_original_q17_products_match':partial_observed==partial_expected}
if not after:
    assert partial_observed==partial_expected,'Original compiled-only eight products must match before native gate'
if after:
    before=json.loads((out/'before.json').read_text())
    assert old==before['inherited_product_sets']
    (out/'after-original-inputs.json').write_text(json.dumps(result,indent=2)+'\n')
    assert partial_observed==partial_expected==before['compiled_only_original_q17_products'],'Original compiled-only Q17 eight changed'
    report_bytes=(out/'verification.json').read_bytes();report=json.loads(report_bytes)
    assert report['status']=='passed' and not report['errors']
    assert len(ledger)==31 and set(ledger)==set(frozen['old_selected_modules']) | set(frozen['new_modules'])
    assert report['source_commit']==result['source_commit'] and report['base']==frozen['base_commit']
    assert report['phases']['build']['selected_module_count']==31
    replay=report['phases']['kernel_replay']
    assert replay['status']=='passed' and not replay['errors'] and replay['incomplete_count']==0
    assert replay['module_count']==31 and replay['requested_replay_count']==2 and replay['accepted_unchanged_count']==29
    assert report['phases']['axioms']['endpoint_entries_checked']==169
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
    lake_log=(Path(os.environ['RUNNER_TEMP'])/'r17-full-lake-build.log').read_text()
    import re
    assert not re.search(r'\]\s+(?:Building|Built)\s+P196\.Actual196NongrowthAdjacency\.Incoming10176SeventeenFifth(?:\s|$)',lake_log),'Original Q17 source was recompiled'
    result.update(new_modules=new,report_sha256=sha(report_bytes),six_intended_types='passed',main_activation=False,
                  compiled_only_q17_originals_unchanged=True,q17_source_recompiled=False)
(out/('after.json' if after else 'before.json')).write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='inherited_product_sets'}))
