from pathlib import Path
import hashlib, json, os, re, shutil
ROOT=Path('/workspace/scratch/494839441414')
BASE=ROOT/'runtime_pending/actual_continuation/zero_eighth'
AUTHOR=ROOT/'frontier_pending/six_zero_eighth/packet'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(n,b):
 p=BASE/n;p.parent.mkdir(parents=True,exist_ok=True)
 with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
 assert p.read_bytes()==b
 return pin(b)
def dump(n,x):return write(n,(json.dumps(x,indent=2)+'\n').encode())
assert not BASE.exists(),'scope already prepared; reconcile instead of recreating'
h=read(AUTHOR/'HANDOFF.json');a=read(AUTHOR/'COMPLETE_API.json');p=read(AUTHOR/'NATIVE_PROJECTION.json')
assert pin((AUTHOR/'HANDOFF.json').read_bytes())['git_blob']=='25b261d5b824c2a984d3606a3e4b12f004abe1fd'
for n,k in [('COMPLETE_API.json','complete_api'),('NATIVE_PROJECTION.json','native_projection'),('COMPARISON.json','comparison')]:assert pin((AUTHOR/n).read_bytes())==h[k]
assert h['checks']=={'total':535,'passed':535,'failed':0}
source=Path(h['local_source']).read_bytes();assert pin(source)==h['source'] and h['source']['git_blob']=='20efe5c166fc818ffbbc2203fc60652c23d2ab1a'
text=source.decode();module=h['module'];ns=re.search(r'^namespace (\S+)',text,re.M).group(1)
prints=[ns+'.'+x for x in re.findall(r'^#print axioms (\S+)',text,re.M)]
assert prints==p['audit_selectors'] and len(prints)==3
assert a['counts']=={'own':13,'called':31,'whole_sources':4,'prints':3}
for row in a['whole_sources']:assert pin(row['source_text'].encode())==row['pin']
for row in a['own']:assert row['full'] in text and row['type']+row['separator']+row['body']==row['full'] and pin(row['full'].encode())==row['full_pin']
old=read(ROOT/'runtime_pending/actual_continuation/six_eleven_fifth_pair/IMPORTS.json')
spec=next(x for x in old['installed'] if x['module']=='P196.W20ScalarT240.Spec')
assert pin(Path(spec['path']).read_bytes())==spec['object'] and Path(spec['path']).stat().st_mode&0o222==0
rows=[spec];imports={'P196.W20ScalarT240.Spec':['Std']};original_files={};pending_copies=[]
expected=[
 ('checkpoint236','whole_defs_0b4b8','0b4b886549ed2ee93c7586ede14dff0cbf40f03b',515472,'8cc9829d8296b25910815b6ff516deb91bc0d781ead7917454f00bb69b7cda41',1),
 ('checkpoint237','one_cut_fifth_algebra_be9a7','be9a7f946271a8a33d25d92ff3a9ca5832772f4e',2675840,'f41657c030e9c1681fb783bef76010043bace599edbdc472bb70a610325ccd49',4),
 ('checkpoint238','eight_fifth_50a375','50a3759c71b4fe22bfe3a2c59dc6a9db8becfb50',739504,'e6fb9b3155eca2f328b427374fcf48b686732188b54966ca5b74442ddf42ba04',2),
 ('checkpoint241','six_sixth_753a41','753a41f9621bd75f38e04cc28cf24977840c6130',1494224,'d7d656fdf21fe5e0715710f13c455e4a5e04776347772abb60630523323e0df5',3),
 ('checkpoint242','six_zero_ca0f80','ca0f80766397aa53c34b66a4a2f24caaa968f7ae',760104,'b5f13026eb70d39c6b200dea533fb46ee809c0f399e743b270abe20617a57244',2),
 ('checkpoint243','zero_seventh_ca322a','ca322a8c2e34e0208e0a9004bc4558b1477f2e2c',1584648,'7ef5cac5e222eb3a0ab633ef01880b277c084d7ee8e95fe2624546c45fe1965d',4)]
for cp,tag,sp,n,sha,count in expected:
 d=ROOT/'root_pending'/cp/'native'/tag;files={k:(d/k).read_bytes() for k in ['RECEIPT.json','SOURCE.lean.txt','STDOUT.txt','STDERR.txt']};r=json.loads(files['RECEIPT.json'])
 assert r['status']=='PASS' and r['exit_code']==0 and r['original_invocations']==1
 assert r['source_git_blob']==sp==pin(files['SOURCE.lean.txt'])['git_blob'] and r['source_sha256']==pin(files['SOURCE.lean.txt'])['sha256']
 assert r['official_runtime_receipt']=='d1e8b150e4cf3bdb5ca39f7c4f0e07c1025d2aba' and r['lean_sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
 assert r['timeout_seconds']==1200 and r['address_space_bytes']==6442450944
 assert r['stdout_sha256']==pin(files['STDOUT.txt'])['sha256'] and r['stderr_sha256']==pin(files['STDERR.txt'])['sha256']
 st=files['SOURCE.lean.txt'].decode();sns=re.search(r'^namespace (\S+)',st,re.M).group(1)
 selectors=[x if '.' in x else sns+'.'+x for x in re.findall(r'^#print axioms (\S+)',st,re.M)]
 audits=[{'declaration':m.group(1),'axioms':[x.strip() for x in (m.group(2) or '').split(',') if x.strip()]} for m in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",files['STDOUT.txt'].decode(),re.S)]
 assert len(audits)==r['axiom_prints']==count and [x['declaration'] for x in audits]==selectors and all(set(x['axioms'])<={'propext','Classical.choice','Quot.sound'} for x in audits)
 raw=Path(r['object']).read_bytes();rp=pin(raw);assert (rp['bytes'],rp['sha256'])==(n,sha)==(r['object_bytes'],r['object_sha256'])
 target=ROOT/'runtime_cache/accepted_imports'/Path(*r['module'].split('.')).with_suffix('.olean')
 if target.exists():assert pin(target.read_bytes())==rp and target.stat().st_mode&0o222==0
 else:pending_copies.append((target,raw))
 row={'module':r['module'],'source':pin(files['SOURCE.lean.txt']),'object':rp,'path':str(target),'read_only':True,'process':pin(files['RECEIPT.json']),'stdout':pin(files['STDOUT.txt']),'stderr':pin(files['STDERR.txt']),'printed_axioms':audits,'qualification':'ROOT_ORIGINAL_OFFICIAL_SOURCE_PROCESS_AXIOMS_PASS_EXACT_RAW_REUSE_ONLY','original_native_directory':str(d),'source_invocations':1,'retained_original_receipt':r}
 rows.append(row);imports[r['module']]=re.findall(r'^import (\S+)',st,re.M)
 for name,b in files.items():original_files['originals/'+tag+'/'+name]=b
assert len(rows)==len({x['module'] for x in rows})==7
imports[module]=re.findall(r'^import (\S+)',text,re.M);assert imports[module]==[p['direct_accepted_import']['module']]
direct=rows[-1];assert direct['source']==p['direct_accepted_import']['source'] and direct['process']==p['direct_accepted_import']['receipt'] and direct['stdout']==p['direct_accepted_import']['stdout']
order=[x['module'] for x in rows]+[module];seen={'Std'}
for m in order:assert set(imports[m])<=seen,m;seen.add(m)
free=shutil.disk_usage(ROOT).free;assert free>=268435456+sum(len(b) for _,b in pending_copies)+sum(x['object']['bytes'] for x in rows)
BASE.mkdir()
for target,raw in pending_copies:
 target.parent.mkdir(parents=True,exist_ok=True)
 with target.open('xb') as f:f.write(raw);f.flush();os.fsync(f.fileno())
 os.chmod(target,0o444);assert target.read_bytes()==raw
for row in rows:assert pin(Path(row['path']).read_bytes())==row['object'] and Path(row['path']).stat().st_mode&0o222==0
scope={'subjects':1,'original_imports':7,'total_modules':8,'prints':3,'old_source_compiles':0,'original_endpoint_requests':0}
policy=(ROOT/'runtime_pending/fifteen_fifth_core_repair/AGENTS_CURRENT.md').read_bytes()
cfg={'schema':'p196-local-zero-eighth-v1','owner':'runtime_setup','authorization':{'text':'Root assigned this conditional source for first native completion after the priority early pair/refinement; this preparation does not activate it.','source_handoff':pin((AUTHOR/'HANDOFF.json').read_bytes()),'source_api':h['complete_api'],'source_projection':h['native_projection'],'source_comparison':h['comparison'],'scope':scope},'policy':pin(policy),'scope':scope,'limits':{'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1},'sources':[{'module':module,'source_file':h['local_source'],'pin':h['source'],'prints':prints,'prior_status':'UNCHANGED_SOURCE_NOT_PREVIOUSLY_INVOKED','depends_on_subjects':[]}],'excluded':['all actual cap wrappers','the unresolved actual late range','manager420 and Root-reserved sources','all accepted source compilation'],'conditional_premise':h['qualification']}
hydration={'schema':'p196-zero-eighth-originals-v1','status':'EXACT_7_ORIGINALS_INSTALLED_READ_ONLY','installed':rows,'source_invocations':0,'original_endpoint_requests':0,'accepted_source_compiles':0,'history':'Complete Root receipts and failures remain unchanged; only the exact selected accepted originals are reused.'}
projection={'schema':'p196-zero-eighth-complete-projection-v1','scope':scope,'dependency_order':order,'complete_import_map':imports,'accepted_rows':rows,'author_projection':h['native_projection'],'held_sources':[]}
oldpath=ROOT/'runtime_pending/actual_continuation/triple_pullback/run_local_721303_once.py';oldrunner=oldpath.read_text();runner=oldrunner
edits=[('runtime_pending/actual_continuation/triple_pullback','runtime_pending/actual_continuation/zero_eighth'),('local_721303_attempt01','local_20efe5_attempt01'),('EXACT_27_ORIGINALS_INSTALLED_READ_ONLY','EXACT_7_ORIGINALS_INSTALLED_READ_ONLY'),('len(hydration["installed"])==27','len(hydration["installed"])==7'),('len({r["module"] for r in hydration["installed"]})==27','len({r["module"] for r in hydration["installed"]})==7'),('len(list(objects.rglob("*.olean")))==27','len(list(objects.rglob("*.olean")))==7'),('sum(len(s["prints"]) for s in config["sources"])==14','sum(len(s["prints"]) for s in config["sources"])==3'),('p196-local-triple-pullback','p196-local-zero-eighth')]
ops=[]
for before,after in edits:
 count=runner.count(before);assert count>0,before;runner=runner.replace(before,after);ops.append({'before':before,'after':after,'occurrences':count})
back=runner
for op in reversed(ops):assert back.count(op['after'])==op['occurrences'];back=back.replace(op['after'],op['before'])
assert back==oldrunner
pins={}
for n,v in [('CONFIG.json',cfg),('IMPORTS.json',hydration),('PROJECTION.json',projection),('CAPACITY_GUARD.json',{'free_bytes':free,'copy_count':len(pending_copies),'compiler_invocations':0})]:pins[n]=dump(n,v)
for n,b in [('AGENTS_CURRENT.md',policy),('SOURCE_HANDOFF.json',(AUTHOR/'HANDOFF.json').read_bytes()),('SOURCE_API.json',(AUTHOR/'COMPLETE_API.json').read_bytes()),('SOURCE_PROJECTION.json',(AUTHOR/'NATIVE_PROJECTION.json').read_bytes()),('SOURCE_COMPARISON.json',(AUTHOR/'COMPARISON.json').read_bytes())]:pins[n]=write(n,b)
for n,b in original_files.items():write(n,b)
pins['runner']=write('run_local_20efe5_once.py',runner.encode())
pins['RUNNER_INVERSE.json']=dump('RUNNER_INVERSE.json',{'baseline':pin(oldrunner.encode()),'baseline_path':str(oldpath),'current':pins['runner'],'operations':ops,'whole_reverse_exact':True})
print(json.dumps({'status':'PREPARED_NOT_INVOKED','scope':scope,'pins':pins,'pending_priority':'Early pair and next early-sixth refinement remain first.'}))
