#!/usr/bin/env python3
"""Preserve actual artifacts without repeating any constructor query."""
from pathlib import Path,PurePosixPath
import base64,hashlib,io,json,os,re,stat,sys,urllib.error,urllib.parse,urllib.request,zipfile
REPO='taco-jpg/p196-algorithm'
BRANCH='research/f86-spatial684-right8-20261224'
ROOT='research/checkpoints/f86-spatial684-right8-20261224'
TEMP=Path(os.environ['RUNNER_TEMP'])
CURRENT=TEMP/'f86-right8'
OUT=TEMP/'f86-right8-retained'
assert os.environ['GITHUB_REF_NAME']==BRANCH and os.environ['GITHUB_RUN_ATTEMPT']=='1'
sha=lambda b:hashlib.sha256(b).hexdigest()
pack=lambda x:(json.dumps(x,indent=2,sort_keys=True)+'\n').encode()
def put(p,b):
    p.parent.mkdir(parents=True,exist_ok=True)
    with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
def request(path,method='GET',data=None):
    return urllib.request.Request('https://api.github.com/repos/'+REPO+path,method=method,
        data=None if data is None else json.dumps(data).encode(),
        headers={'Authorization':'Bearer '+os.environ['GH_TOKEN'],'Accept':'application/vnd.github+json','Content-Type':'application/json'})
def api(path,method='GET',data=None):
    with urllib.request.urlopen(request(path,method,data),timeout=60) as r:return json.load(r)
def publish():
    OUT.mkdir(exist_ok=False)
    run=os.environ['GITHUB_RUN_ID'];attempt=os.environ['GITHUB_RUN_ATTEMPT']
    assert re.fullmatch('[0-9]+',run) and attempt=='1'
    archive=OUT/'complete_run.zip';members=[]
    with zipfile.ZipFile(archive,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=6) as z:
        for label,base in [('current_right8',CURRENT)]:
            if not base.exists():continue
            for p in sorted(base.rglob('*')):
                if p.is_dir():continue
                assert p.is_file() and not p.is_symlink()
                rel=label+'/'+p.relative_to(base).as_posix();raw=p.read_bytes();mode=stat.S_IMODE(p.stat().st_mode)
                z.write(p,rel);members.append({'path':rel,'bytes':len(raw),'sha256':sha(raw),'mode':mode})
    with zipfile.ZipFile(archive) as z:
        assert z.testzip() is None
        for row in members:assert sha(z.read(row['path']))==row['sha256']
    report={'status':'EXACT_ACTUAL_RUN_PAYLOAD_PRESERVED','run_id':int(run),'run_attempt':1,
        'source_commit':os.environ['GITHUB_SHA'],'branch':BRANCH,
        'construction_step':os.environ.get('CONSTRUCTION_OUTCOME'),
        'archive_sha256':sha(archive.read_bytes()),'archive_bytes':archive.stat().st_size,
        'members':members,'P196_resolved':False,'Lean_exclusion':False}
    for label,base in [('current_right8',CURRENT)]:
        for name in ['audit.json','COMPLETED.json','CHECKPOINT.json']:
            if (base/name).exists():report[label+'_'+name]=json.loads((base/name).read_bytes())
    put(OUT/'manifest.json',pack(report))
    parent=api('/git/ref/heads/'+BRANCH)['object']['sha']
    assert parent==os.environ['GITHUB_SHA'],'Branch changed; original artifacts remain preserved.'
    tree=api('/git/commits/'+parent)['tree']['sha'];entries=[]
    prefix=ROOT+'/actual'+run+'_'+attempt+'/'
    for name in ['complete_run.zip','manifest.json']:
        raw=(OUT/name).read_bytes()
        blob=api('/git/blobs','POST',{'content':base64.b64encode(raw).decode(),'encoding':'base64'})['sha']
        entries.append({'path':prefix+name,'mode':'100644','type':'blob','sha':blob})
    tree=api('/git/trees','POST',{'base_tree':tree,'tree':entries})['sha']
    commit=api('/git/commits','POST',{'message':'Preserve actual RIGHT8 construction outcomes','tree':tree,'parents':[parent]})['sha']
    assert api('/git/ref/heads/'+BRANCH)['object']['sha']==parent
    api('/git/refs/heads/'+BRANCH,'PATCH',{'sha':commit,'force':False})
    assert api('/git/ref/heads/'+BRANCH)['object']['sha']==commit
    put(OUT/'publication.json',pack({'commit':commit,'parent':parent,'branch':BRANCH,'paths':entries,
        'manifest_sha256':sha((OUT/'manifest.json').read_bytes()),'P196_resolved':False}))
    print(json.dumps({'published_actual_evidence_commit':commit,'archive_sha256':report['archive_sha256'],'archive_bytes':report['archive_bytes']}),flush=True)
if __name__=='__main__':
    assert len(sys.argv)==2 and sys.argv[1]=='publish'
    publish()
