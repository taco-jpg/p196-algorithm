#!/usr/bin/env python3
"""Restore exactly eight original compiled-only Q17 products; no proof acceptance."""
from pathlib import Path,PurePosixPath
import hashlib,io,json,os,re,subprocess,zipfile
root=Path.cwd()
packet=root/'research/checkpoints/serotine10-fifth-six-native-20261224'
out=Path(os.environ['RUNNER_TEMP'])/'r10-fifth-six-partial-compile'
out.mkdir(parents=True,exist_ok=True)
sha=lambda b:hashlib.sha256(b).hexdigest()
frozen=json.loads((packet/'frozen-gate.json').read_text())
spec=frozen['partial_compile_reuse']
manifest_raw=(root/spec['manifest_path']).read_bytes()
assert sha(manifest_raw)==spec['manifest_sha256']
manifest=json.loads(manifest_raw)
assert manifest['status']=='COMPILED_ONLY_OFFICIAL_REPLAY_AND_FULL_TYPES_PENDING'
assert manifest['source_commit']=='52bc12d3b4c27c938ae6cc0d9f12dee2be9cb88b'
assert manifest['run']==51683585321 and manifest['accepted_replay_key'] is None
assert manifest['official_replays_still_required']==2 and manifest['full_imported_types_still_required']==6
assert manifest['module']=='P196.Actual196NongrowthAdjacency.Incoming10176SeventeenFifth'
assert len(manifest['files'])==8
carrier=spec['archive']['commit']
assert isinstance(carrier,str) and re.fullmatch('[0-9a-f]{40}',carrier),'Immutable failure carrier required; no fallback'
if subprocess.run(['git','cat-file','-e',carrier+'^{commit}'],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode:
    subprocess.run(['git','fetch','--no-tags','--depth=1','origin',carrier],check=True)
data=subprocess.check_output(['git','show',carrier+':'+spec['archive']['path']])
assert len(data)==spec['archive']['bytes']==manifest['artifact_bytes']
assert sha(data)==spec['archive']['sha256']==manifest['artifact_sha256']
ledger_path=root/'lean/.lake/kernel-replay-ok.json'
ledger_before=ledger_path.read_bytes()
assert sha(ledger_before)==frozen['original_ledger_sha256']
assert len(json.loads(ledger_before))==29 and manifest['module'] not in json.loads(ledger_before)
restored={}
with zipfile.ZipFile(io.BytesIO(data)) as z:
    assert len(z.infolist())==manifest['artifact_members']==58
    assert len(set(z.namelist()))==58 and z.testzip() is None
    for path,pin in manifest['files'].items():
        assert '..' not in PurePosixPath(path).parts and not path.startswith('/')
        assert PurePosixPath(path).name.split('.')[0]=='Incoming10176SeventeenFifth'
        assert pin['archive_member']=='p196-algorithm/p196-algorithm/'+path
        content=z.read(pin['archive_member'])
        assert len(content)==pin['bytes'] and sha(content)==pin['sha256'],path
        target=root/path
        if path.endswith('.lean'):
            assert target.read_bytes()==content,'Checkout must retain exact original Q17 source'
        elif target.exists():
            assert target.read_bytes()==content,('Existing product differs',path)
        else:
            target.parent.mkdir(parents=True,exist_ok=True)
            target.write_bytes(content)
        restored[path]={'bytes':len(content),'sha256':sha(content)}
assert ledger_path.read_bytes()==ledger_before,'Compiled-only restoration must never modify acceptance ledger'
receipt={'status':'ORIGINAL_COMPILED_ONLY_Q17_EIGHT_RESTORED_NOT_ACCEPTED','original_source_commit':manifest['source_commit'],'original_run':manifest['run'],'immutable_failure_carrier':carrier,'original_artifact_sha256':sha(data),'restored_original_files':restored,'original_ledger_sha256':sha(ledger_before),'original_ledger_entries':29,'ledger_modified':False,'new_acceptance_keys':0,'official_replays_still_required':2,'full_imported_types_still_required':6,'native_commands':0}
(out/'restore-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps({'status':receipt['status'],'original_files':len(restored),'native_commands':0,'new_acceptance_keys':0}))

