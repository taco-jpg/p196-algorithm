#!/usr/bin/env python3
"""Reuse original accepted import bytes; never invoke Lean, Lake, or a checker."""
from pathlib import Path
import hashlib, io, json, os, subprocess, sys, tarfile, zipfile
root=Path.cwd()
packet=root/'research/checkpoints/serotine10-one-nine-growth-head-20261224'
intake=json.loads((packet/'accepted-incoming-nine-eighteen-intake-r25.json').read_text())
out=Path(os.environ['RUNNER_TEMP'])/'r17-head3-dependencies';out.mkdir(parents=True,exist_ok=True)
after='--check' in sys.argv
sha=lambda b:hashlib.sha256(b).hexdigest()
archive=out/'original-accepted-import-cache.tar.gz'
if not archive.exists():
    assert not after
    carrier=intake['carrier_commit']
    if subprocess.run(['git','cat-file','-e',carrier+'^{commit}'],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode:
        subprocess.run(['git','fetch','--no-tags','--depth=1','origin',carrier],check=True)
    with archive.open('wb') as f:
        subprocess.run(['git','show',carrier+':'+intake['carrier_path']],stdout=f,check=True)
data=archive.read_bytes()
assert len(data)==intake['carrier']['bytes'] and sha(data)==intake['carrier']['sha256']
toolchain=(root/'lean/lean-toolchain').read_text().strip()
records={};replaced=[]
with tarfile.open(fileobj=io.BytesIO(data),mode='r:gz') as tar:
    members={m.name.lstrip('./'):m for m in tar.getmembers() if m.isfile()}
    def member(path):
        matches=[m for n,m in members.items() if n==path or n.endswith('/'+path)]
        assert len(matches)==1,(path,len(matches))
        return tar.extractfile(matches[0]).read()
    report_bytes=member(intake['canonical_report']['archive_member'])
    assert len(report_bytes)==intake['canonical_report']['bytes'] and sha(report_bytes)==intake['canonical_report']['sha256']
    report=json.loads(report_bytes)
    assert report['status']=='passed' and not report['errors']
    assert report['source_commit']==intake['source_commit'] and report['toolchain']==toolchain
    assert report['verification_script_sha256']==sha((root/'tools/verify.py').read_bytes())
    (out/'original-canonical-verification.json').write_bytes(report_bytes)
    audits=report['endpoint_audits']['Direct196NongrowthOverflow']['observed_axioms']
    for endpoint,axioms in intake['original_acceptance']['endpoint_axioms'].items():
        assert audits[endpoint]==axioms
    wanted={}
    for row in intake['exact_import_closure']:
        module=row['module'];files={}
        assert report['source_modules_sha256'][module]==row['source_sha256']
        for kind,meta in row['files'].items():
            content=member(meta['path'])
            assert len(content)==meta['bytes'] and sha(content)==meta['sha256'],(module,kind)
            dst=root/meta['path']
            if kind=='source':
                assert dst.read_bytes()==content,(module,'checkout source differs')
            elif not after:
                if dst.exists() and dst.read_bytes()!=content:replaced.append(meta['path'])
                dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(content)
            assert dst.read_bytes()==content,(module,kind,'restored bytes differ')
            files[meta['path']]={'bytes':len(content),'sha256':sha(content)}
            wanted[meta['path']]=content
        obj=member(row['files']['object']['path']);trace=member(row['files']['trace']['path'])
        key=sha(toolchain.encode()+obj+trace)
        assert key==row['computed_object_trace_key']
        if module==intake['target']:
            assert report['phases']['kernel_replay']['accepted_module_keys'][module]==key
        records[module]={'source_sha256':row['source_sha256'],'object_sha256':sha(obj),
                         'trace_sha256':sha(trace),'canonical_replay_key':key,'files':files}
    if not after:
        with zipfile.ZipFile(out/'original-five-module-products.zip','w',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
            for path,content in sorted(wanted.items()):z.writestr(path,content)
old_receipt=json.loads((root/'research/checkpoints/serotine10-000-adjacent-20261224/integration/ci51667212150/original-receipt.json').read_text())
old={}
for module,row in old_receipt['records'].items():
    s=module.replace('.','/')
    src=(root/('lean/'+s+'.lean')).read_bytes()
    obj=(root/('lean/.lake/build/lib/lean/'+s+'.olean')).read_bytes()
    trace=(root/('lean/.lake/build/lib/lean/'+s+'.trace')).read_bytes()
    actual={'source_sha256':sha(src),'object_sha256':sha(obj),'trace_sha256':sha(trace),
            'canonical_replay_key':sha(toolchain.encode()+obj+trace)}
    for k,v in actual.items():assert row[k]==v,(module,k,'accepted bytes changed')
    for path,meta in row['files'].items():
        b=(root/path).read_bytes();assert len(b)==meta['bytes'] and sha(b)==meta['sha256'],(module,path)
    old[module]=actual
ledger=json.loads((root/'lean/.lake/kernel-replay-ok.json').read_text())
for module,row in old.items():
    if module.startswith('P196.Actual196NongrowthAdjacency.'):
        assert ledger.get(module)==row['canonical_replay_key'],(module,'original ledger mismatch')
all_keys={**{m:r['canonical_replay_key'] for m,r in old.items()},**{m:r['canonical_replay_key'] for m,r in records.items()}}
assert len(all_keys)==42
result={'status':'passed','stage':'after' if after else 'before','original_carrier':intake['carrier_commit'],
        'original_archive_sha256':sha(data),'original_report_sha256':sha(report_bytes),
        'original_source_commit':intake['source_commit'],'original_run_id':51655102618,
        'old_module_count':42,'prior_selected_module_count':23,'import_closure_count':5,
        'original_old_keys':all_keys,'closure_records':records,'replaced_existing_companions':replaced,
        'native_proof_commands':0,'ledger_modified_by_helper':False}
if after:
    before=json.loads((out/'before.json').read_text())
    assert result['original_old_keys']==before['original_old_keys']
    assert result['closure_records']==before['closure_records']
(out/('after.json' if after else 'before.json')).write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k not in ['original_old_keys','closure_records']}))
