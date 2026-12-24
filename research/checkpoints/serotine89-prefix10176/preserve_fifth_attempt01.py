#!/usr/bin/env python3
"""Preserve original failed fifth run without executing any proof."""
from pathlib import Path, PurePosixPath
import copy, hashlib, json, zipfile
ROOT = Path(__file__).resolve().parent
DEST = ROOT / 'fifth-chain-attempt01'
ARCHIVE = Path('/tmp/r89-fifth-attempt01.zip')
sha = lambda b: hashlib.sha256(b).hexdigest()
blob = lambda b: hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest()
def save(name, data):
    p=DEST/name; p.parent.mkdir(parents=True,exist_ok=True); p.write_bytes(data)
def js(name, data):
    save(name,(json.dumps(data,indent=2)+'\n').encode())
data=ARCHIVE.read_bytes()
assert len(data)==12424855 and sha(data)=='79c08f7c9d8ca576759c11b3cac8d90df4d15edadf4c2ec9eb51a704441c1117'
with zipfile.ZipFile(ARCHIVE) as z:
    names=z.namelist()
    assert len(names)==len(set(names))==102 and z.testzip() is None
    assert all(not PurePosixPath(n).is_absolute() and '..' not in PurePosixPath(n).parts for n in names)
    raw={n:z.read(n) for n in names}
    result=json.loads(raw['result.json'])
    bindings=json.loads(raw['artifact-bindings.json'])
    assert result['status']=='FAILED' and result['source_commit']=='a6370ecb089b0b1245957dc87f66485f14cb41a8'
    assert all(n in raw and sha(raw[n])==h for n,h in bindings['files'].items())
    assert result['accepted_import_count']==5 and result['new_endpoint_count']==1
    assert result['new_compiles']==result['new_replays']==result['new_imported_audits']==0
    assert result['old_dependency_compiles']==result['old_dependency_replays']==0
    assert json.loads(raw['preflight.json'])['status']=='READY'
    compile=json.loads(raw['01-FifthChain7114/compile.json'])
    assert compile['status']=='FAILED' and compile['returncode']==1
    for stream in ['stdout','stderr']:
        b=raw['01-FifthChain7114/compile.'+stream+'.log']
        assert sha(b)==compile[stream]['sha256'] and len(b)==compile[stream]['bytes']
    assert sha(raw['work/sources/P196/Prefix10176/FifthChain7114.lean'])=='62e17aa6f80bd5ca8992b8230926a5c155d0862f89266f8634c7de16dd33db96'
    assert sha(raw['work/audits/FifthChain7114Audit.lean'])=='1a9d910668ccb1b0257010b11d739c0e61ed92c813f8bf0cf51fc4edec09b890'
    runtime=json.loads(raw['runtime.json'])
    assert runtime==result['runtime']
    assert runtime['checker_source_commit']=='e11f65c651edd58d68ba260015d2bfde5102cd7f'
    assert runtime['checker_binary_sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
    assert runtime['lean_binary_sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
    selected=[n for n in names if not n.startswith('packet/') and not n.startswith('work/module-objects/')]
    for n in selected: save(n,raw[n])
    save('original-plan.json',raw['packet/plan.json'])
    dest=ROOT/'7114-fifth-chain/attempts/compile01'
    dest.mkdir(parents=True,exist_ok=True)
    (dest/'FifthChain7114.original.lean.txt').write_bytes(raw['work/sources/P196/Prefix10176/FifthChain7114.lean'])
    (dest/'compile.stdout.log').write_bytes(raw['01-FifthChain7114/compile.stdout.log'])
    portable=DEST/'attempt-evidence.zip'
    with zipfile.ZipFile(portable,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as out:
        for n in selected: out.writestr(copy.copy(z.getinfo(n)),raw[n])
    pd=portable.read_bytes()
    manifest={'status':'FAILED_COMPILE_NOT_ACCEPTED','source_commit':result['source_commit'],'run_id':51680464986,'job_id':159754379137,'artifact_id':17807400343,'original_bytes':len(data),'original_sha256':sha(data),'original_members':len(names),'portable_members':len(selected),'portable_bytes':len(pd),'portable_sha256':sha(pd),'portable_git_blob':blob(pd),'members':[{'path':n,'bytes':len(raw[n]),'sha256':sha(raw[n]),'portable':n in selected,'omission_basis':None if n in selected else 'Unchanged original packet/dependency retained by immutable producing candidate and original artifact; no new result omitted.'} for n in names]}
    js('original-artifact-manifest.json',manifest)
    print(json.dumps({k:v for k,v in manifest.items() if k!='members'}))

