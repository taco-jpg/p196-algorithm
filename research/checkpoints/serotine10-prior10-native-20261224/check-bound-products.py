#!/usr/bin/env python3
"""Bind original cached products and exact new sources without invoking Lean."""
from pathlib import Path
import hashlib,json,os,subprocess,sys
root=Path.cwd()
packet=root/'research/checkpoints/serotine10-prior10-native-20261224'
out=Path(os.environ['RUNNER_TEMP'])/'r10-prior10-evidence'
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
ledger=json.loads((root/'lean/.lake/kernel-replay-ok.json').read_text())
old={}
for module,row in receipt['records'].items():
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
assert len(old)==38 and len(frozen['old_selected_modules'])==23
result={'status':'passed','stage':'after' if after else 'before',
        'source_commit':subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip(),
        'inherited_product_sets':old,'native_commands_by_checker':0,'ledger_modified_by_checker':False}
if after:
    before=json.loads((out/'before.json').read_text())
    assert old==before['inherited_product_sets']
    (out/'after-original-inputs.json').write_text(json.dumps(result,indent=2)+'\n')
    report_bytes=(out/'verification.json').read_bytes();report=json.loads(report_bytes)
    assert report['status']=='passed' and not report['errors']
    assert report['source_commit']==result['source_commit'] and report['base']==frozen['base_commit']
    assert report['phases']['build']['selected_module_count']==25
    replay=report['phases']['kernel_replay']
    assert replay['status']=='passed' and not replay['errors'] and replay['incomplete_count']==0
    assert replay['module_count']==25 and replay['requested_replay_count']==2 and replay['accepted_unchanged_count']==23
    assert report['phases']['axioms']['endpoint_entries_checked']==152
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
    result.update(new_modules=new,report_sha256=sha(report_bytes),nine_intended_types='passed',main_activation=False)
(out/('after.json' if after else 'before.json')).write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='inherited_product_sets'}))
