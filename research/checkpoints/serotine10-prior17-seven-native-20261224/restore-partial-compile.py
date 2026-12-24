#!/usr/bin/env python3
"""Restore only original compiled-only PriorSeventeenThird products; no acceptance."""
from pathlib import Path
import hashlib,io,json,os,re,subprocess,zipfile
root=Path.cwd().resolve()
packet=root/'research/checkpoints/serotine10-prior17-seven-native-20261224'
frozen=json.loads((packet/'frozen-gate.json').read_text())
partial=frozen['partial_compile']
sha=lambda b:hashlib.sha256(b).hexdigest()
module='P196.Actual196NongrowthAdjacency.PriorSeventeenThird'
stem=module.replace('.','/')
assert partial['module']==module and partial['status']=='COMPILED_ONLY_NOT_ACCEPTED'
assert module in frozen['new_modules'] and not frozen['new_modules'][module]['previously_accepted']
assert frozen['new_official_replays_required']==2 and len(frozen['new_endpoints'])==7
carrier=partial['carrier_commit']
assert re.fullmatch(r'[0-9a-f]{40}',carrier), 'missing immutable carrier'
assert carrier=='ad223229fe7729ecac7c1926bda7a65e8e5e3118'
parts_raw=(root/partial['parts_path']).read_bytes()
manifest_raw=(root/partial['manifest_path']).read_bytes()
assert sha(parts_raw)==partial['parts_sha256']
assert sha(manifest_raw)==partial['manifest_sha256']
parts=json.loads(parts_raw)
manifest=json.loads(manifest_raw)
expected={'lean/'+stem+'.lean'}
expected.update('lean/.lake/build/lib/lean/'+stem+s for s in ['.olean','.olean.hash','.ilean','.ilean.hash','.trace'])
expected.update('lean/.lake/build/ir/'+stem+s for s in ['.c','.c.hash'])
assert set(manifest)==expected and len(manifest)==8
assert parts['source_commit']==partial['source_commit']
assert parts['workflow_run']==51676692587 and parts['archive_members']==47
assert len(parts['parts'])==4
ledger_path=root/'lean/.lake/kernel-replay-ok.json'
ledger_before=ledger_path.read_bytes()
ledger=json.loads(ledger_before)
assert sha(ledger_before)==frozen['original_ledger_sha256'] and len(ledger)==25
assert set(ledger)==set(frozen['old_selected_modules'])
assert not any(m in ledger for m in frozen['new_modules'])
if subprocess.run(['git','cat-file','-e',carrier+'^{commit}'],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode:
    subprocess.run(['git','fetch','--no-tags','--depth=1','origin',carrier],check=True)
chunks=[]
for part in parts['parts']:
    name=part['name']
    assert '/' not in name and name.startswith('original-ci-artifact.zip.part')
    b=subprocess.check_output(['git','show',carrier+':'+partial['carrier_prefix']+name])
    assert len(b)==part['bytes'] and sha(b)==part['sha256'],name
    assert hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest()==part['git_blob'],name
    chunks.append(b)
archive=b''.join(chunks)
assert len(archive)==parts['archive_bytes']==706489
assert sha(archive)==parts['archive_sha256']==partial['archive_sha256']
restored={}
with zipfile.ZipFile(io.BytesIO(archive)) as z:
    names=z.namelist()
    assert len(names)==len(set(names))==47
    assert z.testzip() is None
    for path,pin in manifest.items():
        assert pin['artifact_member']=='p196-algorithm/p196-algorithm/'+path
        b=z.read(pin['artifact_member'])
        assert len(b)==pin['bytes'] and sha(b)==pin['sha256'],path
        destination=root/path
        assert destination.resolve().is_relative_to(root)
        if path.endswith('.lean'):
            assert destination.read_bytes()==b,'current source differs from compiled original'
        elif destination.exists():
            assert destination.read_bytes()==b,('refusing unequal compiled product',path)
        else:
            destination.parent.mkdir(parents=True,exist_ok=True)
            destination.write_bytes(b)
        restored[path]={'bytes':len(b),'sha256':sha(b)}
assert ledger_path.read_bytes()==ledger_before,'ledger changed during restoration'
out=Path(os.environ['RUNNER_TEMP'])/'r10-prior17-seven-partial-reuse'
out.mkdir(parents=True,exist_ok=True)
receipt={
    'status':'ORIGINAL_COMPILED_ONLY_EIGHT_RESTORED_NOT_ACCEPTED',
    'module':module,'source_commit':partial['source_commit'],
    'carrier_commit':carrier,'workflow_run':parts['workflow_run'],
    'original_artifact_sha256':sha(archive),'original_artifact_members':47,
    'products':restored,'original_ledger_sha256':sha(ledger_before),
    'original_ledger_entries':25,'ledger_modified':False,
    'native_commands':0,'new_acceptance_keys':0,
    'required_fresh_official_replays':2,'required_intended_types':7
}
(out/'restore-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps({'status':receipt['status'],'products':len(restored),'native_commands':0,'new_acceptance_keys':0}))
