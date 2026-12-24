#!/usr/bin/env python3
"""Restore exact accepted imports and frozen new sources. No native proof commands."""
from pathlib import Path
import argparse,hashlib,importlib.util,io,json,os,re,subprocess,sys,tarfile,zipfile
sys.dont_write_bytecode=True
def sha(b):return hashlib.sha256(b).hexdigest()
def save(p,v):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(v,indent=2,sort_keys=True)+'\n')
def exact(b,pin,label):
    assert len(b)==pin['bytes'] and sha(b)==pin['sha256'],label
    return b
def install(p,b):
    p.parent.mkdir(parents=True,exist_ok=True)
    with p.open('xb') as f:f.write(b)
    assert p.read_bytes()==b
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--packet',type=Path,required=True);ap.add_argument('--output',type=Path,required=True);ap.add_argument('--expected-control',required=True);a=ap.parse_args()
    a.packet=a.packet.resolve();a.output=a.output.resolve();a.output.mkdir(parents=True,exist_ok=True)
    assert os.environ.get('GITHUB_ACTIONS')=='true'
    raw=(a.packet/'control.json').read_bytes();assert sha(raw)==a.expected_control;c=json.loads(raw)
    assert c['schema']=='p196-r17-outer-three-four-continuation-v1' and len(c['modules'])==1 and sum(len(r['endpoints']) for r in c['modules'])==4
    for name,pin in c['files'].items():exact((a.packet/name).read_bytes(),pin,name)
    spec=importlib.util.spec_from_file_location('policy',a.packet/'lean_source.py');policy=importlib.util.module_from_spec(spec);spec.loader.exec_module(policy)
    work=a.output/'work';assert not work.exists();work.mkdir()
    evidence=a.output/'input-evidence';evidence.mkdir(exist_ok=True)
    fetched=set()
    def git_bytes(commit,path):
        assert re.fullmatch('[0-9a-f]{40}',commit) and not path.startswith('/') and '..' not in Path(path).parts
        if commit not in fetched:
            if subprocess.run(['git','cat-file','-e',commit+'^{commit}'],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode:
                subprocess.run(['git','fetch','--filter=blob:none','--no-tags','--depth=1','origin',commit],check=True)
            fetched.add(commit)
        return subprocess.run(['git','show',commit+':'+path],check=True,stdout=subprocess.PIPE).stdout
    origin=c['support_origin'];manifest_b=exact(git_bytes(origin['commit'],origin['path']+'/publication-manifest.json'),origin['manifest'],'original91 manifest');manifest=json.loads(manifest_b)
    install(evidence/'original91-publication-manifest.json',manifest_b)
    results={}
    for row in c['support_modules']:
        m=row['module'];stem=m.replace('.','/')
        for suffix,kind in [('.lean','source'),('.olean','object')]:
            path='new-targets/'+stem+suffix;pin=manifest['files'][path]
            b=exact(git_bytes(origin['commit'],origin['path']+'/'+path),pin,path)
            assert sha(b)==row[kind+'_sha256'];install(work/(stem+suffix),b)
        mp=row['result_path'].rsplit('/',1)[0]
        paths=[k for k in manifest['files'] if k==row['result_path'] or k==mp+'/ImportedAudit.lean' or (k.startswith(mp+'/evidence/') and k.rsplit('/',1)[-1] in {'compile.json','compile.log','replay.json','replay.log','audit.json','audit.log','dependency-reuse.json','control.json'})]
        for path in paths:
            b=exact(git_bytes(origin['commit'],origin['path']+'/'+path),manifest['files'][path],path)
            install(evidence/'original91'/path,b)
        result=json.loads((evidence/'original91'/row['result_path']).read_bytes())
        assert result['status']=='STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS'
        assert result['module']==m and result['source_sha256']==row['source_sha256'] and result['object_sha256']==row['object_sha256']
        assert result['endpoints']==row['endpoints'] and all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in result['axioms'].values())
        assert [r['stage'] for r in result['records']]==['compile','replay','audit']
        for rec in result['records']:
            assert rec['status']=='PASS' and rec['exit_code']==0 and rec['source_sha256']==row['source_sha256'] and rec['object_sha256']==row['object_sha256']
            assert sha((evidence/'original91'/mp/'evidence'/(rec['stage']+'.log')).read_bytes())==rec['log_sha256']
        results[m]=result
    archive=c['original_cache']
    tb=exact(git_bytes(archive['commit'],archive['path']),archive,'original accepted cache')
    with tarfile.open(fileobj=io.BytesIO(tb),mode='r:gz') as t:
        members={m.name.lstrip('./'):m for m in t.getmembers() if m.isfile()}
        def member(path):
            hits=[m for n,m in members.items() if n==path or n.endswith('/'+path)];assert len(hits)==1,path
            return t.extractfile(hits[0]).read()
        report_b=exact(member(archive['report']['archive_member']),archive['report'],'original cache report');report=json.loads(report_b)
        assert report['status']=='passed' and not report['errors'] and report['toolchain']==c['toolchain']
        install(evidence/'original-cache-report.json',report_b)
        for row in c['cache_modules']:
            stem=row['module'].replace('.','/');pieces={}
            for kind,suffix in [('source','.lean'),('object','.olean'),('trace','.trace')]:
                meta=row['files'][kind];b=exact(member(meta['path']),meta,row['module']+kind);install(work/(stem+suffix),b);pieces[kind]=b
            assert sha(c['toolchain'].encode()+pieces['object']+pieces['trace'])==row['computed_object_trace_key']
            assert report['source_modules_sha256'][row['module']]==row['source_sha256']
    p=c['prefix_origin'];zb=exact(git_bytes(p['commit'],p['path']),p,'accepted Prefix archive')
    with zipfile.ZipFile(io.BytesIO(zb)) as z:
        assert z.testzip() is None
        for kind,suffix in [('source','.lean'),('object','.olean'),('trace','.trace')]:
            meta=p['files'][kind];hits=[n for n in z.namelist() if n==meta['path'] or n.endswith('/'+meta['path'])];assert len(hits)==1
            install(work/(p['module'].replace('.','/')+suffix),exact(z.read(hits[0]),meta,'Prefix '+kind))
    old={}
    for m,want in c['dependencies'].items():
        stem=m.replace('.','/');s=(work/(stem+'.lean')).read_bytes();o=(work/(stem+'.olean')).read_bytes()
        assert sha(s)==want['source_sha256'] and sha(o)==want['object_sha256']
        assert all(not q.startswith('P196.') or q in c['dependencies'] for q in policy.imports(s.decode()))
        old[m]={'source_sha256':sha(s),'object_sha256':sha(o),'source_bytes':len(s),'object_bytes':len(o),'provenance':want['provenance']}
        tr=work/(stem+'.trace')
        if tr.exists():old[m]['original_trace_sha256']=sha(tr.read_bytes())
    for row in c['modules']:
        source=(a.packet/row['source']).read_bytes();audit=(a.packet/row['audit']).read_bytes()
        assert sha(source)==row['source_sha256'] and sha(audit)==row['audit_sha256']
        for text in [source.decode(),audit.decode()]:
            clean=policy.strip(text);assert not list(policy.banned_matches(clean)) and not list(policy.meta_matches(clean))
        assert policy.imports(source.decode())==c['new_imports'] and policy.imports(audit.decode())==[row['module']]
        assert len(re.findall(r'(?m)^\s*example\b',policy.strip(audit.decode())))==row['audit_example_count']
        assert re.findall(r'#print\s+axioms\s+([\w.]+)',policy.strip(audit.decode()))==row['audit_print_names']
        install(work/(row['module'].replace('.','/')+'.lean'),source)
        install(work/(row['short']+'Audit.lean'),audit)
    before={'status':'EXACT_SIX_ACCEPTED_IMPORTS_REUSED','source_commit':os.environ.get('GITHUB_SHA'),'dependencies':old,'new_modules':[r['module'] for r in c['modules']],'new_endpoints':4,'dependency_compilations':0,'dependency_replays':0,'fabricated_traces':0,'native_processes':0}
    save(a.output/'before.json',before);install(a.output/'control.json',raw)
    save(a.output/'preparation.json',{'status':'PREPARED_SOURCE_ONLY','control_sha256':sha(raw),'work':str(work),'original91_modules':list(results),'old_count':len(old),'new_module_count':1,'new_endpoint_count':4,'native_processes':0})
    print(json.dumps({'status':'PREPARED_SOURCE_ONLY','old_count':len(old),'new_modules':1,'new_endpoints':4,'native_processes':0}))
if __name__=='__main__':main()
