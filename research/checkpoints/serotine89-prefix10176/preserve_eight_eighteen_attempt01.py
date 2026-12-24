#!/usr/bin/env python3
"""Preserve original failed Q8/Q18 run without executing any proof."""
from pathlib import Path, PurePosixPath
import copy, hashlib, json, zipfile
ROOT = Path(__file__).resolve().parent
DEST = ROOT / 'eight-eighteen-attempt01'
ARCHIVE = Path('/tmp/r89-q8-attempt1-original.zip')
sha = lambda b: hashlib.sha256(b).hexdigest()
blob = lambda b: hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest()
def save(name, data):
    p=DEST/name; p.parent.mkdir(parents=True,exist_ok=True); p.write_bytes(data)
def js(name, data):
    save(name,(json.dumps(data,indent=2)+'\n').encode())
data=ARCHIVE.read_bytes()
assert len(data)==14314240 and sha(data)=='4a711a84427bdb02caf31a6f1085c1ddd82ad11cf026a3058477ee2b97383eb2'
with zipfile.ZipFile(ARCHIVE) as z:
    names=z.namelist()
    assert len(names)==len(set(names))==124 and z.testzip() is None
    assert all(not PurePosixPath(n).is_absolute() and '..' not in PurePosixPath(n).parts for n in names)
    raw={n:z.read(n) for n in names}
    result=json.loads(raw['result.json'])
    bindings=json.loads(raw['artifact-bindings.json'])
    assert result['status']=='FAILED' and result['source_commit']=='0962f91faef7004f95a4cee2cca0e91c0dcee0be'
    assert all(n in raw and sha(raw[n])==h for n,h in bindings['files'].items())
    assert result['accepted_import_count']==6 and result['new_endpoint_count']==1
    assert result['new_compiles']==result['new_replays']==result['new_imported_audits']==0
    assert result['old_dependency_compiles']==result['old_dependency_replays']==0
    assert json.loads(raw['preflight.json'])['status']=='READY'
    compile=json.loads(raw['01-EightEighteenFifthOutput/compile.json'])
    assert compile['status']=='FAILED' and compile['returncode']==1
    assert raw['01-EightEighteenFifthOutput/compile.stderr.log']==b'INTERNAL PANIC: out of memory\n'
    assert not any(n.startswith('01-EightEighteenFifthOutput/replay') or n.startswith('01-EightEighteenFifthOutput/audit') or n.endswith('/EightEighteenFifthOutput.olean') for n in names)
    for stream in ['stdout','stderr']:
        b=raw['01-EightEighteenFifthOutput/compile.'+stream+'.log']
        assert sha(b)==compile[stream]['sha256'] and len(b)==compile[stream]['bytes']
    assert sha(raw['work/sources/P196/Prefix10176/EightEighteenFifthOutput.lean'])=='ff34be5b2c1cdfc1bd5cf7b9507b2b6e97fc635f110b0782f2b4ab866d098726'
    assert sha(raw['work/audits/EightEighteenFifthOutputAudit.lean'])=='0020cdfb97f8da21946ee7a48cf9a4e92a491ecda12a0940c6fb5fb536f3508b'
    runtime=json.loads(raw['runtime.json'])
    assert runtime==result['runtime']
    assert runtime['checker_source_commit']=='e11f65c651edd58d68ba260015d2bfde5102cd7f'
    assert runtime['checker_binary_sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
    assert runtime['lean_binary_sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
    selected=[n for n in names if not n.startswith('packet/') and not n.startswith('work/module-objects/')]
    for n in selected: save(n,raw[n])
    save('original-plan.json',raw['packet/plan.json'])
    dest=ROOT/'7114-eight-eighteen-output/attempts/compile01'
    dest.mkdir(parents=True,exist_ok=True)
    (dest/'EightEighteenFifthOutput.original.lean.txt').write_bytes(raw['work/sources/P196/Prefix10176/EightEighteenFifthOutput.lean'])
    (dest/'compile.stdout.log').write_bytes(raw['01-EightEighteenFifthOutput/compile.stdout.log'])
    portable=DEST/'attempt-evidence.zip'
    with zipfile.ZipFile(portable,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as out:
        for n in selected: out.writestr(copy.copy(z.getinfo(n)),raw[n])
    pd=portable.read_bytes()
    manifest={'status':'FAILED_COMPILE_NOT_ACCEPTED','source_commit':result['source_commit'],'run_id':51687975079,'job_id':159779137541,'artifact_id':17808349813,'original_bytes':len(data),'original_sha256':sha(data),'original_members':len(names),'portable_members':len(selected),'portable_bytes':len(pd),'portable_sha256':sha(pd),'portable_git_blob':blob(pd),'members':[{'path':n,'bytes':len(raw[n]),'sha256':sha(raw[n]),'portable':n in selected,'omission_basis':None if n in selected else 'Unchanged original packet/dependency retained by immutable producing candidate and original artifact; no new result omitted.'} for n in names]}
    js('original-artifact-manifest.json',manifest)
    print(json.dumps({k:v for k,v in manifest.items() if k!='members'}))

