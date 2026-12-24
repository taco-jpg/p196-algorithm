#!/usr/bin/env python3
"""Inspect original CI evidence and hardlink accepted objects. No proof processes."""
import collections, datetime, hashlib, json, math, os, re, stat, zipfile
from pathlib import Path, PurePosixPath
R=Path(__file__).resolve().parent; A=R/'artifact'; CP=R.parent.parent
RUN=51668595631; JOB=159715075757; ARTIFACT=17801509527
COMMIT='4d7bbb2920ac2b2db44d4dff74dd188ed3f11856'
ZIP='5b6dd0b27557cc9ad458de0133a750ed0cab9aa1c4f9782cd0e0814c9f7db250'
EXPECTED={'P196.Direct196Nongrowth.FourZero13IndexFourTen': 'e06f79dd2d4e3d22514e9c7103291f9d496c6cb30f3b27f8dffc27bd28098572'}
PINS={'original/short-bundle-006-manifest.json.txt': 'ae1df74e9a7fd1e22815dbbd85d7c31f174f900d238693abc156f0a9ba6089bd', 'original/run_short_bundle_006.py': '12bacabbe2c245fcd11f4f24a5a678a5e34a30afdc62a2844d14aa0ea6bf5874', 'original/short-bundle-006-seal.json.txt': '9cb417dfcf30fb1ebc0c7dd1d87b708363b2a0de3d394cc47605072863c291f2', 'original/short-bundle-006-imported-audit.lean.txt': '4452c193fb9edd72027ebc4296edac1db0af633fe39de39d4786a32c4ce4e9ec', 'hosted-config.json': '8c1a0ab20e6fd8eb9d64762813d3b444045b79f4230129c4c46bc5b5c43de055', 'hosted_short_bundle_006.py': 'fd33762e6f723043f334d47f61bf8994cd7964ef70efaaa4515c00122920136c', 'workflow-controls/research-serotine11-short-bundle-006.yml.txt': 'ea4442413a70e8f0da458997515d3c24e3898bdbc13431e138262329790b95f4'}
ALLOWED=['Classical.choice','Quot.sound','propext']; counts=collections.Counter()
def ck(ok,kind,label):
 if not ok:raise AssertionError(kind+': '+label)
 counts[kind]+=1
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def rd(p):return json.loads(Path(p).read_text())
def info(p):return dict(path=str(p),sha256=sha(p),bytes=Path(p).stat().st_size)
def dt(s):return datetime.datetime.fromisoformat(s.replace('Z','+00:00'))
def save(p,x):
 b=(json.dumps(x,indent=2,sort_keys=True)+'\n').encode(); t=p.with_name(p.name+'.pending')
 with t.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
 os.link(t,p);t.unlink();return info(p)
run=rd(R/'original-run-metadata.json'); jobs=rd(R/'original-jobs-metadata.json'); am=rd(R/'original-artifacts-metadata.json')
ck((run['id'],run['head_sha'],run['status'],run['conclusion'],run['run_attempt'])==(RUN,COMMIT,'completed','success',1),'metadata','original run')
ck(len(jobs['jobs'])==1 and jobs['jobs'][0]['id']==JOB,'metadata','one actual job');job=jobs['jobs'][0]
ck(job['run_id']==RUN and job['conclusion']=='success' and all(s['conclusion']=='success' for s in job['steps']),'metadata','all steps successful')
ck(len(am['artifacts'])==1,'metadata','one artifact');am=am['artifacts'][0]
ck(am['id']==ARTIFACT and am['workflow_run']['head_sha']==COMMIT and am['workflow_run']['id']==RUN and am['digest']=='sha256:'+ZIP and am['size_in_bytes']==271563,'metadata','artifact binding')
zp=R/'original-ci-artifact.zip';zb=zp.read_bytes();ck(len(zb)==271563 and sha(zp)==ZIP,'archive','original bytes')
with zipfile.ZipFile(zp) as z:
 entries=z.infolist(); names={i.filename for i in entries};ck(len(entries)==len(names)==28,'archive','28 unique members')
 for i in entries:
  q=PurePosixPath(i.filename);ck(not q.is_absolute() and '..' not in q.parts and '\\' not in i.filename and not stat.S_ISLNK(i.external_attr>>16),'archive','safe '+i.filename)
  ck((A/i.filename).read_bytes()==z.read(i),'archive','exact extraction '+i.filename)
ck(names=={str(p.relative_to(A)) for p in A.rglob('*') if p.is_file()},'archive','exact extracted set')
index=rd(A/'export-index.json')
for n,v in index.items():ck(sha(A/n)==v['sha256'] and (A/n).stat().st_size==v['bytes'],'export',n)
ck(set(index)|{'export-index.json','workflow-outcomes.json','workflow-controls/hosted-config.json.txt','workflow-controls/hosted_short_bundle_006.py','workflow-controls/research-serotine11-short-bundle-006.yml.txt'}==names,'export','all members covered')
for n,h in PINS.items():ck(sha(A/n)==h,'frozen',n)
for n in ['hosted-config.json','hosted_short_bundle_006.py']:
 other='workflow-controls/'+('hosted-config.json.txt' if n.endswith('.json') else n);ck((A/n).read_bytes()==(A/other).read_bytes(),'frozen','workflow copy '+n)
m=rd(A/'original/short-bundle-006-manifest.json.txt'); rm=rd(A/'relocated/short-bundle-006-manifest.json'); rel=rd(A/'relocation-map.json')
c=rd(A/'hosted-config.json'); b=rd(A/'attempt/bundle-result.json'); h=rd(A/'hosted-result.json'); p=rd(A/'preflight-complete.json')
seal=rd(A/'original/short-bundle-006-seal.json.txt');rs=rd(A/'relocated/short-bundle-006-seal.json');out=rd(A/'workflow-outcomes.json')
mh=sha(A/'relocated/short-bundle-006-manifest.json');sh=sha(A/'relocated/short-bundle-006-seal.json')
diff=[]
def compare(a,b,path=''):
 ck(type(a)==type(b),'relocation','type '+path)
 if isinstance(a,dict):
  ck(set(a)==set(b),'relocation','keys '+path)
  for k in a:compare(a[k],b[k],path+'/'+k)
 elif isinstance(a,list):
  ck(len(a)==len(b),'relocation','length '+path)
  for i,(x,y) in enumerate(zip(a,b)):compare(x,y,path+'/'+str(i))
 elif a!=b:
  ck(isinstance(a,str) and (path=='/checkpoint_root' or re.fullmatch(r'/(dependencies/[0-9]+/(source_path|object_path|acceptance_record)|targets/[0-9]+/source_path|toolchain/(lean|checker)/path|standard_imports/[0-9]+/path|audit_source/path)',path)),'relocation','path-only '+path)
  ck(b.startswith('/home/runner/work/_temp/p196-hosted-short-bundle-006/work/'),'relocation','owned destination')
  diff.append(dict(field=path,original=a,relocated=b))
compare(m,rm);ck(sorted(diff,key=lambda x:x['field'])==sorted(rel['changes'],key=lambda x:x['field']) and len(diff)==469,'relocation','complete original map')
ck(rel['original_manifest_sha256']==sha(A/'original/short-bundle-006-manifest.json.txt') and rel['original_seal_sha256']==sha(A/'original/short-bundle-006-seal.json.txt'),'relocation','original pins')
ck(mh==rel['relocated_manifest_sha256']==rs['manifest_sha256']==b['manifest_sha256'] and sh==b['seal_sha256']==p['relocated_seal_sha256'],'relocation','relocated pins')
ck(rs['relocation_map_sha256']==sha(A/'relocation-map.json') and rs['runner_sha256']==seal['runner_sha256']==rel['unchanged_controller_sha256']==sha(A/'original/run_short_bundle_006.py'),'relocation','same sealed controller')
ck(rs['audit_sha256']==seal['audit_sha256']==sha(A/'original/short-bundle-006-imported-audit.lean.txt'),'relocation','same audit source')
ck(len(m['targets'])==1 and len(m['dependencies'])==154 and len(m['endpoint_inventory'])==1,'scope','1/154/1')
ck([t['module'] for t in m['targets']]==list(EXPECTED) and m['endpoint_inventory']==[e for t in m['targets'] for e in t['endpoints']],'scope','exact target and endpoint order')
ck(c['accepted_dependency_count']==p['accepted_dependencies']==154 and p['targets']==1 and p['endpoints']==1,'scope','hosted counts')
ck(p['native_commands_run']==rel['native_commands_run_during_preparation']==[] and h['new_dependency_builds']==h['new_tool_builds']==0,'scope','no native preparation or input rebuild')
ck(c['dependencies']==rel['dependencies'] and c['targets']==rel['targets'] and h['downloads']==p['downloads'],'providers','exact original provider records')
dep={d['module']:d for d in m['dependencies']};ck(len(dep)==154 and set(dep)==set(c['dependencies']),'providers','154 unique accepted pairs')
records={}
for rec in c['acceptance_records']:
 f=CP/'verification/hosted_gate_005_lean_environment/accepted-records'/(rec['sha256']+'.json.txt')
 ck(sha(f)==rec['sha256'] and f.stat().st_size==rec['bytes'],'records','exact original acceptance record')
 records[rec['sha256']]={**rec,'local_file':str(f)}
ck(len(records)==7 and set(records)=={d['acceptance_record_sha256'] for d in dep.values()},'records','all 154 accepted rows covered')
downloads={json.dumps(x['provider'],sort_keys=True):x for x in h['downloads']}
ck(len(downloads)==14 and len(c['archives'])==7,'providers','seven archives and 14 fetches')
def fetched(provider,wanted):
 k=json.dumps(provider,sort_keys=True);ck(k in downloads,'providers','actual fetch');ck(downloads[k]['sha256']==wanted,'providers','actual fetched hash')
for provider in c['archives'].values():fetched(provider,provider['sha256'])
for d in dep.values():
 ck(all(i in dep or i in {s['module'] for s in m['standard_imports']} for i in d['imports']),'providers','closed imports '+d['module'])
 for kind in ['source','object']:
  v=c['dependencies'][d['module']][kind]
  if v['kind']=='archive_member':ck(v['archive'] in c['archives'] and '..' not in PurePosixPath(v['member']).parts and not PurePosixPath(v['member']).is_absolute(),'providers','accepted member')
  else:fetched(v,d[kind+'_sha256'])
for t in m['targets']:
 f=A/'target-sources'/(t['module'].replace('.','/')+'.lean.txt')
 ck(sha(f)==t['source_sha256']==EXPECTED[t['module']] and f.stat().st_size==t['source_bytes'],'targets','source '+t['module'])
 ck(re.findall(r'^import\s+(\S+)\s*$',f.read_text(),re.M)==t['imports'] and all(i in dep or i in EXPECTED for i in t['imports']),'targets','exact accepted imports')
 fetched(c['targets'][t['module']],t['source_sha256'])
ck(m['toolchain']['lean']['sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023' and m['toolchain']['checker']['sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9','runtime','original official binaries')
ck(c['runtime']['checker_commit']=='e11f65c651edd58d68ba260015d2bfde5102cd7f','runtime','official checker source')
ck(h['carrier_commit']==out['carrier_commit']==COMMIT and h['config_sha256']==sha(A/'hosted-config.json') and h['controller_exit_code']==0,'execution','carrier and controller')
ck(h['status']=='PASSED_SINGLE_TARGET_AND_EXACT_IMPORTED_AUDIT' and b['status']=='PASSED_ALL_TARGETS' and h['native_result']==b,'execution','both original results')
ck(out['controls_outcome']==out['gate_outcome']=='success' and out['run_id']==str(RUN) and out['run_attempt']=='1','execution','workflow outcomes')
ck(b['native_process_count']==3 and b['failure'] is None and b['within_aggregate_native_budget'],'execution','exact successful three-process run')
ck(dt(job['started_at'])<=dt(h['started_at_utc'])<=dt(b['started_at_utc'])<dt(b['finished_at_utc'])<=dt(h['finished_at_utc'])<=dt(job['completed_at']),'execution','original timestamps')
log=(R/'original-job.log').read_text(encoding='utf-8-sig')
for token in [COMMIT,'HOSTED_CONTROLS_EXACT;NO_NATIVE_PROCESS_STARTED','PASSED_SINGLE_TARGET_AND_EXACT_IMPORTED_AUDIT',str(ARTIFACT),'Final size is 271563 bytes']:ck(token in log,'joblog',token)
order=['01-compile','01-replay','04-full-imported-audit','04-endpoint-inventory-validation']
ck([Path(x['path']).stem for x in b['stage_receipts']]==order,'stages','actual serial sequence')
stages={};state={n:None for n in EXPECTED};total=0.;last=dt(b['started_at_utc']);buildroot=None
ck(set(b['produced_objects'])==set(EXPECTED),'objects','exact original outputs')
for entry in b['stage_receipts']:
 f=A/'attempt'/Path(entry['path']).name;r=rd(f);ck(sha(f)==entry['sha256'] and r['status']==entry['status'],'stages','receipt identity')
 if f.name=='04-endpoint-inventory-validation.json':ck(r['status']=='PASSED' and not r['errors'],'stages','endpoint inventory passes');continue
 stages[r['stage']]=r;ck(r['process_exit_code']==0 and not any(r[k] for k in ['timed_out','unreaped_process','warning_seen','launch_error','integrity_error']),'stages','genuine clean exit')
 ck(r['address_space_limit_bytes']==2147483648 and 0<r['timeout_seconds']<=60,'stages','strict resource bounds')
 ck(r['manifest_sha256']==mh and r['seal_sha256']==sh and r['allocation_reference']==f'github-actions:{RUN}:1','stages','exact seal and allocation')
 ck(r['source_hashes_before']==r['source_hashes_after']==EXPECTED and r['object_hashes_before']==state,'stages','input stability')
 ck(dt(r['started_at_utc'])>=last and dt(r['finished_at_utc'])>=dt(r['started_at_utc']),'stages','strict chronological order');last=dt(r['finished_at_utc'])
 total+=r['native_wall_seconds'];ck(math.isclose(total,r['aggregate_native_wall_seconds'],abs_tol=1e-9),'stages','native wall sum')
 env=r['environment'];buildroot=buildroot or r['cwd'];ck(env['LEAN_NUM_THREADS']==env['KERNEL_REPLAY_JOBS']=='1' and env['LC_ALL']=='C' and r['cwd']==buildroot==env['LEAN_PATH'],'stages','serial coherent environment')
 dn={i for n in r['modules'] for i in next(t for t in m['targets'] if t['module']==n)['imports']};expected_deps={n:(dep[n]['object_sha256'] if n in dep else state[n]) for n in dn}; ck(all(v is not None for v in expected_deps.values()),'stages','prior target imports already compiled')
 ck(r['direct_dependency_hashes_before']==r['direct_dependency_hashes_after']==expected_deps,'stages','unchanged accepted direct imports')
 lf=A/'attempt/logs'/Path(r['raw_log']).name;ck(sha(lf)==r['raw_log_sha256'],'stages','raw log binding')
 flags=['-j1','-DautoImplicit=false','-DElab.async=false','-DwarningAsError=true']
 if r['kind']=='compile':
  n=r['modules'][0];q=n.replace('.','/');ck(r['command']==[rm['toolchain']['lean']['path']]+flags+['-o',q+'.olean',q+'.lean'] and state[n] is None,'commands','fresh exact compile');state[n]=b['produced_objects'][n]
 elif r['kind']=='replay':
  n=r['modules'][0];ck(r['command']==[rm['toolchain']['checker']['path'],'-v',n] and lf.read_text()=='replaying '+n+'\n','commands','official same-object replay')
 else:ck(r['kind']=='audit' and r['modules']==list(EXPECTED) and r['command']==[rm['toolchain']['lean']['path']]+flags+['ImportedAudit.lean'],'commands','full imported audit')
 ck(r['object_hashes_after']==state,'objects','coherent unchanged output state')
ck(math.isclose(total,b['aggregate_native_wall_seconds'],abs_tol=1e-9) and total<60 and state==b['produced_objects'],'execution','final aggregate and objects')
auditlog=A/'attempt/logs/04-full-imported-audit.log';observed={}
for match in re.finditer(r"'([^']+)' depends on axioms: \[([^]]*)\]",auditlog.read_text(),re.S):
 n=match.group(1);ck(n not in observed,'axioms','unique endpoint');observed[n]=sorted(s.strip() for s in match.group(2).split(',') if s.strip())
validation=rd(A/'attempt/04-endpoint-inventory-validation.json')
ck(list(observed)==m['endpoint_inventory']==validation['requested_endpoints'],'axioms','sole exact endpoint name')
ck(observed==b['imported_endpoint_axioms']==validation['observed_axioms'] and validation['object_hashes']==state and validation['raw_log_sha256']==sha(auditlog),'axioms','same objects and three audit representations')
ck(all(set(a)<=set(ALLOWED) for a in observed.values()) and sorted(validation['allowed_axioms'])==ALLOWED,'axioms','only standard axioms')
ck(re.findall(r'^#print axioms (\S+)\s*$',(A/'original/short-bundle-006-imported-audit.lean.txt').read_text(),re.M)==m['endpoint_inventory'],'axioms','exact imported audit program')


endpoint=m['endpoint_inventory'][0]
audit_program=(A/'original/short-bundle-006-imported-audit.lean.txt').read_text()
ck(re.findall(r'^#check @(\S+)\s*$',audit_program,re.M)==[endpoint] and 'set_option pp.all true in\n#check @'+endpoint in audit_program,'type','exact full-type command')
text=auditlog.read_text();offset=text.index("'"+endpoint+"' depends on axioms:");printed_type=text[:offset]
ck(printed_type.startswith(endpoint+' : ∀ (t L W : Nat)\n') and '(d e g : Nat → Nat)' in printed_type,'type','full quantified header')
for token in ['DecimalDigits.Canonical','Direct196Nongrowth.GlobalFrontier.NongrowthRun','FoldedDecimal.nextColumns (DecimalDigits.columnSum h U) U i','FoldedDecimal.nextColumns (DecimalDigits.columnSum g W) W i','@Exists.{1} (Nat → Nat) fun (h : Nat → Nat)','@Exists.{1} Nat fun (U : Nat)','(instOfNatNat 110)','(instOfNatNat 196)','(instOfNatNat 5)','(instOfNatNat 10)']:
 ck(token in printed_type,'type','original printed type '+token)

def stageinfo(s):
 r=stages[s];f=A/'attempt'/(s+'.json');l=A/'attempt/logs'/Path(r['raw_log']).name
 return dict(receipt=str(f),receipt_sha256=sha(f),original_receipt_member=str(f.relative_to(A)),original_receipt=r,command=r['command'],exit_code=r['process_exit_code'],native_wall_seconds=r['native_wall_seconds'],log=str(l),log_sha256=sha(l))
modules=[]
for i,t in enumerate(m['targets'],1):
 n=t['module'];q=n.replace('.','/');sm='target-sources/'+q+'.lean.txt';om='attempt/produced-objects/'+q+'.olean';ck(sha(A/om)==state[n],'objects','original bytes '+n)
 dst=[]
 for member,suffix in [(sm,'.lean'),(om,'.olean')]:
  f=R/'accepted'/(q+suffix);f.parent.mkdir(parents=True,exist_ok=True)
  if not f.exists():os.link(A/member,f)
  ck(f.read_bytes()==(A/member).read_bytes() and f.stat().st_ino==(A/member).stat().st_ino,'cache','exact hardlink');dst.append(f)
 modules.append(dict(module=n,source_path=str(dst[0]),source_sha256=t['source_sha256'],source_bytes=dst[0].stat().st_size,source_archive_member=sm,object_path=str(dst[1]),object_sha256=state[n],object_bytes=dst[1].stat().st_size,object_archive_member=om,imports=t['imports'],endpoints=t['endpoints'],endpoint_axioms={e:observed[e] for e in t['endpoints']},stages=dict(compile=stageinfo(f'{i:02d}-compile'),replay=stageinfo(f'{i:02d}-replay')),verification_status='COMPILED_OFFICIAL_SAME_OBJECT_REPLAYED_FULL_IMPORTED_AUDIT_PASSED'))
binding=save(R/'accepted-input-bindings.json',dict(schema='p196-hosted006-original-input-bindings-v1',source_commit=COMMIT,run_id=RUN,original_manifest_sha256=sha(A/'original/short-bundle-006-manifest.json.txt'),accepted_dependency_count=154,dependencies=[{**{k:d[k] for k in ['module','source_sha256','object_sha256','source_bytes','object_bytes','imports','acceptance_record_sha256']},'providers':c['dependencies'][d['module']]} for d in m['dependencies']],acceptance_records=list(records.values()),archives=c['archives'],actual_download_records=h['downloads'],standard_imports=m['standard_imports'],runtime=c['runtime'],new_native_commands_run=[],scope='Original accepted dependencies retained by source/object and original receipt identity; no new dependency proof execution.'))
files={str(f.relative_to(R)):info(f) for f in sorted(R.glob('original-*')) if f.is_file()};files.update({'artifact/'+str(f.relative_to(A)):info(f) for f in sorted(A.rglob('*')) if f.is_file()})
evidence=save(R/'original-evidence-files.json',dict(schema='p196-hosted006-original-evidence-index-v1',run_id=RUN,source_commit=COMMIT,files=files))
intake=save(R/'accepted-cache-intake.json',dict(schema='p196-hosted006-accepted-cache-intake-v1',status='EXACT_SOURCE_OBJECT_INTAKE_OF_ORIGINAL_PASSED_GATE',intake_recorded_at_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),source_commit=COMMIT,run_id=RUN,job_id=JOB,artifact_id=ARTIFACT,artifact_path=str(zp),artifact_sha256=ZIP,artifact_bytes=len(zb),original_zip_members_compared_to_extraction=28,accepted_cache=str(R/'accepted'),modules=modules,endpoint_count=1,allowed_axioms=ALLOWED,original_native_process_count=3,original_native_wall_seconds=total,original_bundle_result_sha256=sha(A/'attempt/bundle-result.json'),original_hosted_result_sha256=sha(A/'hosted-result.json'),original_controller_sha256=sha(A/'original/run_short_bundle_006.py'),original_frozen_manifest_sha256=sha(A/'original/short-bundle-006-manifest.json.txt'),original_relocated_manifest_sha256=mh,original_relocated_seal_sha256=sh,full_theorem_type=dict(endpoint=endpoint,printed_log_prefix=printed_type,printed_log_prefix_sha256=hashlib.sha256(printed_type.encode()).hexdigest(),original_audit_log_sha256=sha(auditlog),audit_program_sha256=sha(A/'original/short-bundle-006-imported-audit.lean.txt')),imported_audit={**stageinfo('04-full-imported-audit'),'endpoint_axioms':observed,'validation_receipt':str(A/'attempt/04-endpoint-inventory-validation.json'),'validation_receipt_sha256':sha(A/'attempt/04-endpoint-inventory-validation.json')},original_evidence_index=evidence,original_input_bindings=binding,original_evidence_files=files,inspection=dict(helper=info(__file__),passed_check_count=sum(counts.values()),passed_checks_by_category=dict(counts),no_new_proof_execution=True),new_compilations=0,new_replays=0,new_endpoint_audits=0,native_commands_run_by_intake=[],plan006_modified=False,root_checkpoint_sources_or_objects_modified=False,storage='Exact hardlinks from unchanged durable original artifact extraction.',scope='One fixed target only. Under the same supplied actual196 four-run, zero paired coefficients at indices1 and3, and coefficient4 equal10, the identical t-5 predecessor and t-4 incoming canonical words retain both full column transports, prescribed prefix, coefficient4 values9, and all stated carry bits. This does not assert branch occurrence, exclude the branch, or resolve P196.'))
transfer=save(R/'original-zip-transfer-metadata.json',dict(schema='p196-hosted006-original-zip-transfer-v1',run_id=RUN,job_id=JOB,source_commit=COMMIT,artifact_id=ARTIFACT,artifact_name=am['name'],local_original_zip=str(zp),bytes=len(zb),sha256=ZIP,git_blob_sha1=hashlib.sha1(b'blob '+str(len(zb)).encode()+b'\0'+zb).hexdigest(),remote_repository='taco-jpg/p196-algorithm',suggested_remote_path='research/checkpoints/serotine11-entry-refinements-20261224/verification/hosted006-run51666686215/original-ci-artifact.zip',accepted_intake=intake,original_evidence_index=evidence,original_input_bindings=binding,github_api_mutations_performed=[],publication_status='PREPARED_FOR_PARENT_UPLOAD_NOT_PUBLISHED_BY_THIS_INTAKE'))
print(json.dumps(dict(status='ACCEPTED_ORIGINAL_ONE_TARGET_ONE_ENDPOINT',checks=sum(counts.values()),checks_by_category=dict(counts),original_native_wall_seconds=total,new_native_processes=0,accepted_intake=intake,transfer=transfer,objects=state),indent=2))
