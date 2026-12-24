"""Validate the exact accepted final Word40 archive and reuse thirteen original pairs."""
from pathlib import Path, PurePosixPath
import hashlib, json, re, shutil, tempfile, zipfile
from runtime_inputs import check
from word_dependencies import inspect_dependencies, MODULES as NINE
from word_reuse import inspect_word40_prior, TARGETS, axioms, ALLOWED, FLAGS
MODULES=NINE+TARGETS
ARCHIVE_SHA='fb268ffea7dfa4233a432d66da381cc7fc7e079e0fc8330376e11a3cbbdc97e7'
def h(x): return hashlib.sha256(x).hexdigest()
def need(p,s):
    if not p: raise RuntimeError(s)
def inspect_final(archive,config,scratch):
    archive=Path(archive);check(archive,ARCHIVE_SHA)
    need(archive.stat().st_size==17511573,'Final Word40 archive size differs')
    with zipfile.ZipFile(archive) as z:
        names=z.namelist()
        need(len(names)==72 and len(set(names))==72,'Final Word40 inventory differs')
        for n in names:
            p=PurePosixPath(n);need(not p.is_absolute() and '..' not in p.parts and '\\' not in n,'Unsafe archive name')
        spec=config['accepted_word40']
        for n,want in spec['evidence_hashes'].items():need(h(z.read(n))==want,'Final Word40 evidence changed: '+n)
        old=json.loads(z.read('manifest.json'))
        need(old['runtime']==config['runtime'] and old['archives']['runtime']==config['archives']['runtime'],'Original runtime/provider changed')
        for k in ['root7','own','nat12']:
            need(old['archives'][k]==config['archives'][k],'Original dependency provider changed')
        with tempfile.TemporaryDirectory(dir=scratch,prefix='word40-lineage-') as td:
            paths={}
            for k,n in [('root7','root7.tar.gz'),('own','own.zip'),('nat12','nat12.zip')]:
                p=Path(td)/n;p.write_bytes(z.read('dependencies/'+n));paths[k]=p
            deps=inspect_dependencies(paths['root7'],paths['own'],paths['nat12'],old)
            need(deps==json.loads(z.read('dependency-bindings.json')),'Original nine-module lineage changed')
            prior=inspect_word40_prior(z.read('prior-word40/51667777737/original-artifact.zip'),old['reuse_word40'],old,deps)
        need(prior==json.loads(z.read('word40-prefix-reuse.json')),'Original twelve passing stages changed')
        result=json.loads(z.read('result.json'));receipt=json.loads(z.read('imported-audit.json'))
        before=json.loads(z.read('audit-only-before-bindings.json'));after=json.loads(z.read('audit-only-after-bindings.json'))
        need(result['status']=='PASSED_FINAL40_EXPECTED_CONTRACTS_AND_AXIOMS' and result['failure'] is None,'Final Word40 audit not accepted')
        need(result['carrier_commit']=='5b4529fbf59b900c9fbb9fc08de9dd00cdd3e258' and result['allocation']=='github-actions:51675599017:1','Final Word40 origin differs')
        need(result['native_processes_started']==1 and result['stages']==1 and result['producer_compilations']==0 and result['producer_replays']==0,'Final Word40 stage scope differs')
        need(receipt['status']=='PASSED' and receipt['exit_code']==0 and receipt['timed_out'] is False and receipt['error_class'] is None and 'integrity_error' not in receipt,'Final Word40 receipt did not pass')
        need(receipt['policy']==old['policy'] and len(receipt['cpu_affinity'])==1,'Original audit resource policy changed')
        cwd=PurePosixPath(receipt['cwd'])
        command=[str(cwd.parent/'tools'/old['runtime']['lean_path']),*FLAGS,'ImportedAudit.lean']
        need(receipt['command']==command,'Actual strict Word40 audit command differs')
        log=z.read('logs/imported-audit.log').decode()
        need(h(log.encode())==receipt['log_sha256'] and not re.search(r'\bwarning:',log),'Actual Word40 log differs')
        observed=axioms(log)
        need(set(observed)==set(old['endpoints']) and len(observed)==40 and all(set(v)<=ALLOWED for v in observed.values()),'Final forty axiom reports differ')
        need(result['imported_axioms']==observed,'Final Word40 result axioms differ')
        audit=z.read('ImportedAudit.lean.txt').decode()
        need(h(audit.encode())=='ee93e8a6593a4c6c1708dcfc2b0d0726783fcc75cd1811a7b64ff3520346eed0','Executed Word40 audit differs')
        need(len(re.findall(r'(?m)^example\b',audit))==40 and re.findall(r'(?m)^#print axioms\s+(\S+)',audit)==old['endpoints'] and re.findall(r'(?m)^#check @(\S+)',audit)==old['endpoints'],'Final forty full contracts/type commands differ')
        pairs=config['accepted_word40_pairs'];need([p['module'] for p in pairs]==MODULES,'Exact thirteen-module union required')
        sources={};objects={}
        for p in pairs:
            m=p['module'];stem=m.replace('.','/')
            source=z.read('sources/'+stem+'.lean.txt');obj=z.read('objects/'+stem+'.olean')
            need(h(source)==p['source_sha256'] and h(obj)==p['object_sha256'] and len(source)==p['source_bytes'] and len(obj)==p['object_bytes'],'Accepted source/object differs: '+m)
            need(re.findall(r'(?m)^import\s+([\w.]+)\s*$',source.decode())==p['imports'],'Accepted import list differs')
            need(all(d in MODULES or d=='Init' or d.startswith('Init.') for d in p['imports']),'Thirteen-module closure is not closed')
            sources[m]=p['source_sha256'];objects[m]=p['object_sha256']
        need(before['source_hashes']==after['source_hashes']==sources and before['object_hashes']==after['object_hashes']==objects,'Before/after thirteen-pair binding differs')
        need(before['native_processes_started']==0 and after['native_processes_started']==1,'Final audit native accounting differs')
        need(receipt['source_hashes']==sources and receipt['prior_objects']==objects,'Final audit receipt bindings differ')
        need({**result['dependency_objects'],**result['target_objects']}==objects,'Final result object union differs')
        return {'status':'EXACT_ACCEPTED_WORD40_THIRTEEN_PAIRS_VALIDATED_NO_NATIVE','sources':sources,'objects':objects,'project_modules':MODULES,'original_producer_stages':12,'actual_final_audit_processes':1,'dependency_compilations':0,'dependency_replays':0,'historical_qualification':config['historical_qualification']}
def install_final(inputs,config,work,out):
    provider=config['archives']['word40_final']
    need(provider['kind']=='artifact' and provider['artifact_id']==17805210148 and provider['run_id']==51675599017 and provider['source_commit']=='5b4529fbf59b900c9fbb9fc08de9dd00cdd3e258' and provider['sha256']==ARCHIVE_SHA,'Wrong final Word40 provider')
    archive=inputs.archive('word40_final')
    report=inspect_final(archive,config,out)
    origin=out/'accepted-word40';origin.mkdir(exist_ok=False)
    shutil.copyfile(archive,origin/'original_artifact.zip')
    with zipfile.ZipFile(archive) as z:
        for p in config['accepted_word40_pairs']:
            stem=p['module'].replace('.','/')
            for suffix,member in [('.lean','sources/'+stem+'.lean.txt'),('.olean','objects/'+stem+'.olean')]:
                raw=z.read(member)
                for dst in [work/(stem+suffix),out/('sources' if suffix=='.lean' else 'objects')/(stem+('.lean.txt' if suffix=='.lean' else suffix))]:
                    dst.parent.mkdir(parents=True,exist_ok=True)
                    with dst.open('xb') as stream:stream.write(raw)
        for n in config['accepted_word40']['evidence_hashes']:
            dst=origin/n;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(z.read(n))
    (out/'word40-dependency-bindings.json').write_text(json.dumps(report,indent=2)+'\n')
    return report
