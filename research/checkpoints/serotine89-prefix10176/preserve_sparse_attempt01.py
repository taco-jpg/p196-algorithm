#!/usr/bin/env python3
"""Preserve original failed fifth run without executing any proof."""
from pathlib import Path, PurePosixPath
import copy, hashlib, json, zipfile
ROOT = Path(__file__).resolve().parent
DEST = ROOT / 'sparse-forward-attempt01'
ARCHIVE = Path('/tmp/r89-sparse-forward-attempt01.zip')
sha = lambda b: hashlib.sha256(b).hexdigest()
blob = lambda b: hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest()
def save(name, data):
    p=DEST/name; p.parent.mkdir(parents=True,exist_ok=True); p.write_bytes(data)
def js(name, data):
    save(name,(json.dumps(data,indent=2)+'\n').encode())
data=ARCHIVE.read_bytes()
assert len(data)==12415888 and sha(data)=='4eacce54b1d63e49d056078c0b2b79786118fca82fa1638830c042c646c4290c'
with zipfile.ZipFile(ARCHIVE) as z:
    names=z.namelist()
    assert len(names)==len(set(names))==99 and z.testzip() is None
    assert all(not PurePosixPath(n).is_absolute() and '..' not in PurePosixPath(n).parts for n in names)
    raw={n:z.read(n) for n in names}
    result=json.loads(raw['result.json'])
    bindings=json.loads(raw['artifact-bindings.json'])
    assert result['status']=='FAILED' and result['source_commit']=='617491e6a4cb362a1622db913285245e7c835c18'
    assert all(n in raw and sha(raw[n])==h for n,h in bindings['files'].items())
    assert result['accepted_import_count']==5 and result['new_endpoint_count']==1
    assert result['new_compiles']==result['new_replays']==result['new_imported_audits']==0
    assert result['old_dependency_compiles']==result['old_dependency_replays']==0
    assert json.loads(raw['preflight.json'])['status']=='READY'
    compile=json.loads(raw['01-SparseSeventeenForward/compile.json'])
    assert compile['status']=='FAILED' and compile['returncode']==1
    for stream in ['stdout','stderr']:
        b=raw['01-SparseSeventeenForward/compile.'+stream+'.log']
        assert sha(b)==compile[stream]['sha256'] and len(b)==compile[stream]['bytes']
    assert sha(raw['work/sources/P196/Prefix10176/SparseSeventeenForward.lean'])=='1fee99f14e8504affc68d6000c95b04509ab532a7aef12ab5ef4b4348d772c9c'
    assert sha(raw['work/audits/SparseSeventeenForwardAudit.lean'])=='2a756c495bd76a568d6a4d10086d472762c9557a23f6945334c46bb2ae3ec04e'
    runtime=json.loads(raw['runtime.json'])
    assert runtime==result['runtime']
    assert runtime['checker_source_commit']=='e11f65c651edd58d68ba260015d2bfde5102cd7f'
    assert runtime['checker_binary_sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
    assert runtime['lean_binary_sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
    selected=[n for n in names if not n.startswith('packet/') and not n.startswith('work/module-objects/')]
    for n in selected: save(n,raw[n])
    save('original-plan.json',raw['packet/plan.json'])
    dest=ROOT/'7114-sparse-seventeen-forward/attempts/compile01'
    dest.mkdir(parents=True,exist_ok=True)
    (dest/'SparseSeventeenForward.original.lean.txt').write_bytes(raw['work/sources/P196/Prefix10176/SparseSeventeenForward.lean'])
    (dest/'compile.stdout.log').write_bytes(raw['01-SparseSeventeenForward/compile.stdout.log'])
    portable=DEST/'attempt-evidence.zip'
    with zipfile.ZipFile(portable,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as out:
        for n in selected: out.writestr(copy.copy(z.getinfo(n)),raw[n])
    pd=portable.read_bytes()
    manifest={'status':'FAILED_COMPILE_NOT_ACCEPTED','source_commit':result['source_commit'],'run_id':51683196589,'job_id':159763365742,'artifact_id':17807537343,'original_bytes':len(data),'original_sha256':sha(data),'original_members':len(names),'portable_members':len(selected),'portable_bytes':len(pd),'portable_sha256':sha(pd),'portable_git_blob':blob(pd),'members':[{'path':n,'bytes':len(raw[n]),'sha256':sha(raw[n]),'portable':n in selected,'omission_basis':None if n in selected else 'Unchanged original packet/dependency retained by immutable producing candidate and original artifact; no new result omitted.'} for n in names]}
    js('original-artifact-manifest.json',manifest)
    print(json.dumps({k:v for k,v in manifest.items() if k!='members'}))

