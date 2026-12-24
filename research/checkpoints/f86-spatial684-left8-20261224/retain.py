#!/usr/bin/env python3
"""Preserve actual artifacts without repeating any constructor query."""
from pathlib import Path,PurePosixPath
import base64,hashlib,io,json,os,re,stat,sys,urllib.error,urllib.parse,urllib.request,zipfile
REPO='taco-jpg/p196-algorithm'
BRANCH='research/f86-spatial684-left8-20261224'
ROOT='research/checkpoints/f86-spatial684-left8-20261224'
TEMP=Path(os.environ['RUNNER_TEMP'])
PRIOR=TEMP/'f86-left8-prior'
CURRENT=TEMP/'f86-left8'
OUT=TEMP/'f86-left8-retained'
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
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl):return None
def get_archive():
    try:
        with urllib.request.build_opener(NoRedirect).open(request('/actions/artifacts/17766004462/zip'),timeout=60) as r:return r.read()
    except urllib.error.HTTPError as e:
        if e.code not in (301,302,303,307,308):raise
        location=e.headers['Location'];u=urllib.parse.urlsplit(location)
        assert u.scheme=='https' and not u.username and not u.password
        assert u.hostname.endswith('.blob.core.windows.net') or u.hostname.endswith('.githubusercontent.com')
    with urllib.request.urlopen(location,timeout=60) as r:return r.read()
def audit():
    PRIOR.mkdir(exist_ok=False)
    raw=get_archive()
    assert len(raw)==93078 and sha(raw)=='766258c85b575bf7aebcfbfd721f12453a4d43255c4cc153c04d2c2547b65ad6'
    put(PRIOR/'original_left7_artifact.zip',raw)
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        assert z.testzip() is None
        names=[i.filename for i in z.infolist() if not i.is_dir()]
        assert len(names)==len(set(names))
        for i in z.infolist():
            p=PurePosixPath(i.filename)
            assert not p.is_absolute() and '..' not in p.parts and '\\' not in i.filename
            assert not stat.S_ISLNK(i.external_attr>>16)
        files={n:z.read(n) for n in names}
    get=lambda p:json.loads(files[p])
    cp=get('CHECKPOINT.json');done=get('COMPLETED.json')
    assert done['checkpoint_sha256']==sha(files['CHECKPOINT.json'])
    assert cp['status']==done['status']=='ALL_RESERVED_LEFT7_CANDIDATE_DOMAINS_COMPUTATIONALLY_EXHAUSTED_NO_LEAN_PROOF'
    assert done['distinct_roots']==22284891 and done['runs']==len(cp['runs'])==9
    assert cp['claim']==8032275502 and cp['period']==684
    assert not cp['P196_resolved'] and not cp['Lean_witness']
    assert cp['source_pins_sha256']=='2dea37f5da919c250acaeec2a91532dd98b0ae4c3041fa773c2bff3b970f311a'
    binary=get('compiled_binary.json')
    assert binary['source_sha256']=='00366d164862ace17885894be102c88c57eeba794a86772896ea1b1d19fcf6f7'
    assert binary['binary_sha256']==sha(files['literal_enum'])==cp['binary_sha256']
    assert binary['compile_receipt_sha256']==sha(files['compile/exit_receipt.json'])
    exits=0
    for n in names:
        if not n.endswith('/exit_receipt.json'):continue
        r=get(n);base=n.rsplit('/',1)[0]
        assert r['exit_code']==0 and r['error'] is None
        for stream in ['stdout','stderr']:assert r[stream+'_sha256']==sha(files[base+'/'+stream+'.log'])
        exits+=1
    for c in range(3):
        d=get('differential_'+str(c)+'.json')
        a='check_native_'+str(c)+'/stdout.log';b='reference_checks_'+str(c)+'_output.json'
        assert d['cases']==1832 and d['cut']==c and d['status']=='PASS_ALL_NEW_WIDTH7_STEP_CASES'
        assert d['native_output_sha256']==sha(files[a]) and d['reference_output_sha256']==sha(files[b])
        assert get(a)==get(b) and len(get(a))==1832
    cursor=[0]*3;total=0
    for n,row in enumerate(cp['runs'],1):
        path=row['directory'];c=row['cut']
        assert row['start']==cursor[c] and row['tested']==row['next_index']-row['start']
        assert row['input_sha256']==sha(files[row['input']])
        assert row['output_sha256']==sha(files[path+'/output.json'])
        assert row['exit_receipt_sha256']==sha(files[path+'/exit_receipt.json'])
        inp=get(row['input']);r=get(path+'/output.json')
        assert inp['parent_checkpoint_sha256']==row['parent_checkpoint_sha256']
        assert (r['start'],r['next_index'],r['tested'])==(row['start'],row['next_index'],row['tested'])
        assert r['candidate'] is None and len(r['reject_at'])==684
        assert r['complete_684_trajectories']==r['nonreturn_684']
        assert sum(r['reject_at'])+r['nonreturn_684']==r['tested']
        if n<=3:
            assert c==n-1 and row['start']==0 and row['next_index']==20
            traces=get('trace_output_%06d.json'%n)
            assert r['root_traces']==traces and [t['root_index'] for t in traces]==list(range(20))
            a=get(path+'/independent_trace_agreement.json')
            assert a['status']=='PASS_EXACT_FULL_TRAJECTORIES'
            assert a['reference_output_sha256']==sha(files['trace_output_%06d.json'%n])
        cursor[c]=row['next_index'];total+=row['tested']
    assert cursor==[7428297]*3 and total==22284891
    assert all(d['next_index']==d['root_universe']==7428297 for d in cp['domains'].values())
    report={'status':'PASS_RAW_ARTIFACT_AND_COMMITTED_INTERVAL_CONSISTENCY','artifact_id':17766004462,
        'artifact_bytes':len(raw),'artifact_sha256':sha(raw),'checkpoint_sha256':sha(files['CHECKPOINT.json']),
        'distinct_roots':total,'closed_runs':9,'step_comparisons':5496,'initial_reference_traces':60,
        'successful_exit_receipts':exits,'domains':cp['domains'],'Lean_exclusion':False,'P196_resolved':False,
        'new_search_queries':0,'new_Lean_compilations':0}
    put(PRIOR/'audit.json',pack(report))
    put(PRIOR/'members.json',pack([{'path':n,'bytes':len(files[n]),'sha256':sha(files[n])} for n in sorted(names)]))
    print(json.dumps({k:v for k,v in report.items() if k!='domains'}),flush=True)
def publish():
    OUT.mkdir(exist_ok=False)
    run=os.environ['GITHUB_RUN_ID'];attempt=os.environ['GITHUB_RUN_ATTEMPT']
    assert re.fullmatch('[0-9]+',run) and attempt=='1'
    archive=OUT/'complete_run.zip';members=[]
    with zipfile.ZipFile(archive,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=6) as z:
        for label,base in [('prior_left7',PRIOR),('current_left8',CURRENT)]:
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
        'prior_audit_step':os.environ.get('PRIOR_AUDIT_OUTCOME'),'construction_step':os.environ.get('CONSTRUCTION_OUTCOME'),
        'archive_sha256':sha(archive.read_bytes()),'archive_bytes':archive.stat().st_size,
        'members':members,'P196_resolved':False,'Lean_exclusion':False}
    for label,base in [('prior_left7',PRIOR),('current_left8',CURRENT)]:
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
    commit=api('/git/commits','POST',{'message':'Preserve actual LEFT8 outcome and exact preceding LEFT7 artifact','tree':tree,'parents':[parent]})['sha']
    assert api('/git/ref/heads/'+BRANCH)['object']['sha']==parent
    api('/git/refs/heads/'+BRANCH,'PATCH',{'sha':commit,'force':False})
    assert api('/git/ref/heads/'+BRANCH)['object']['sha']==commit
    put(OUT/'publication.json',pack({'commit':commit,'parent':parent,'branch':BRANCH,'paths':entries,
        'manifest_sha256':sha((OUT/'manifest.json').read_bytes()),'P196_resolved':False}))
    print(json.dumps({'published_actual_evidence_commit':commit,'archive_sha256':report['archive_sha256'],'archive_bytes':report['archive_bytes']}),flush=True)
if __name__=='__main__':
    assert len(sys.argv)==2 and sys.argv[1] in ('audit','publish')
    audit() if sys.argv[1]=='audit' else publish()
