#!/usr/bin/env python3
"""Independent DATA validation of existing U12 R4 attempt4; no native execution."""
from pathlib import Path
import hashlib,json,re,sys
M='P196.Direct196Nongrowth.ElevenFiveFourMirroredTwelveImmediateSelected'
REL=M.replace('.','/')
NAMES=[M+'.physical_after_twelve_covered_point',M+'.physical_twelve_alias_selected_exit']
SOURCE={'bytes':13673,'sha256':'3dc60d863610dd967ebc363ca369587d3a9338973a968068d3c19781fcff53a1','git_blob':'dff23fc31b1e34d423a3513909b320459fd6ae2a'}
AUDIT={'bytes':4840,'sha256':'43af1fe3fc39c52d15dd1d9eef6e35733962697edb144459c44e98af85976d3b','git_blob':'1e43b12a5715e1aa201eb0e046539c15429a08d7'}
OBJECT={'bytes':2815040,'sha256':'06125656e8d708caf16cac48a6b0d69b889499a13b3c7523f2ac9d293a9ac1c6','git_blob':'36b3c7aef22356576ba1230891a27614cd08328e'}
OWNER='123ee3bdae8f450cbfca60722511bfedd38d713a'
LIMITS={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200}
PIN_KEYS=('bytes','sha256','git_blob')
FOUNDATION=[
('P196/Foundations/LychrelDigitSums.lean',218799,'ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57','8a865176625283648a8a20dd2411ed77670eb0a2'),
('P196/Foundations/LychrelDigitSums.olean',13922984,'a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4','63f80c5d3211e3835241337b7622593246519fb3'),
('P196/Foundations/LychrelDigitSums.trace',24198,'9af53c037aa6845257c9320960ec6bda44cdcbae6968922b9ec5cfb065966eea','13b62a10abdbdb59c2e643241577588be9d7c70a')]
def pin(value):
 raw=value.encode() if isinstance(value,str) else value
 return dict(bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest())
def small(record):return {k:record[k] for k in PIN_KEYS}
def header(source,name):
 token='theorem '+name+'\n';i=source.index(token)+len(token)
 return source[i:source.index(' := by\n',i)].strip()
def arguments(text):
 names=[];i=0
 while i<len(text):
  while i<len(text) and text[i].isspace():i+=1
  if i==len(text) or text[i] not in '({[':break
  o=text[i];c={'(':')','{':'}','[':']'}[o];start=i+1;depth=1;i+=1
  while depth:
   if text[i]==o:depth+=1
   elif text[i]==c:depth-=1
   i+=1
  names+=text[start:i-1].split(':',1)[0].split()
 return names
def review(I,raw,program):
 checks=[]
 def C(ok,name,evidence=None):
  if not ok:raise AssertionError(name)
  x=dict(name=name,passed=True)
  if evidence is not None:x['evidence']=evidence
  checks.append(x)
 def text_record(row,name):
  got=pin(row['content'])
  for k in PIN_KEYS:C(got[k]==row[k],name+' '+k)
  if 'full_bytes_read' in row:C(row['full_bytes_read'] and row['stable_before_after'],name+' complete stable read')
  return got
 def binary_record(row,expected,name):
  for k in PIN_KEYS:C(row[k]==expected[k],name+' observed '+k)
  C(row['full_bytes_read'] and row['stable_before_after'],name+' complete stable binary read')
 C(I['schema']=='p196-u12-r4-original-full2-review-inputs-v1','Exact input schema')
 D=I['collected'];X=I['context'];A=D['attempts']['4'];F=A['files'];S=D['shared']
 C(D['actions']==dict(native_executions=0,provider_original_acquisitions=0,ref_actions=0),'Collector launched no native/provider/ref')
 text_record(I['collector_program'],'Exact collector program')
 C(D['collector']==small(I['collector_program']),'Actual collection program bound')
 for n,attempt in D['attempts'].items():
  for name,row in attempt['files'].items():text_record(row,'Attempt'+n+' '+name)
 for name,row in S.items():text_record(row,'Shared '+name)
 for name in ('source_review','source_repair','source_review_program','source_review_reproduction','preparation_failure','source_policy'):text_record(X[name],'Context '+name)
 text_record(I['storage_recovery'],'Root immutable storage recovery record')
 source=F['work/'+REL+'.lean']['content'];audit=F['ImportedAudit.lean']['content'];meta=json.loads(F['ENDPOINTS.json']['content'])
 act=json.loads(F['ACTIVATION.json']['content']);result=json.loads(F['RESULT.json']['content']);reuse=json.loads(F['evidence/dependency-reuse.json']['content'])
 C(pin(source)==SOURCE,'Actual source exact current R4')
 C(pin(audit)==AUDIT,'Actual complete audit exact unchanged full2')
 C(small(F['ACTIVATION.json'])['git_blob']=='127b19c8ad3fae21b78e89768f510f7d6c421ad5','Genuine attempt4 activation identity')
 C(act['module']==result['module']==M and act['source_commit']==result['source_commit']==OWNER,'Exact module/source owner')
 C(act['output']==A['directory'] and A['directory'].endswith('/attempt4'),'Fresh attempt4 directory')
 C(act['scope']==dict(new_modules=1,full_endpoints=2,max_native=3,old_modules=1,old_native=0,closure=2),'Exact one-new/full2/old1 scope')
 C(result['activation_blob']==small(F['ACTIVATION.json'])['git_blob'],'Result binds actual activation')
 C(result['status']=='PASS_NATIVE_PENDING_INDEPENDENT_ADMISSION' and result['error'] is None,'Original passed pending independent admission')
 C(result['native_processes']==3 and result['old_native']==0 and result['acceptance_credit']==0,'Original exactly3 new stages/old0/no premature admission')
 C(result['full_endpoints']==2 and act['endpoint_names']==NAMES,'Exact endpoint set')
 C(result['source_sha256']==SOURCE['sha256'] and result['audit_sha256']==AUDIT['sha256'],'Result input identities')
 C(act['github_run'] is None and result['github_run'] is None,'Actual local original; no invented hosted run')
 for kind,name in [('source','provider_source'),('audit','provider_audit'),('endpoints','provider_metadata'),('source_packet','source_packet')]:
  row=S[name];C(small(row)=={k:act[kind][k] for k in PIN_KEYS},'Activation provider pin '+kind)
  C(row['path']==act[kind]['local_path'],'Activation provider path '+kind)
 C(S['provider_source']['content']==source and S['provider_audit']['content']==audit and S['provider_metadata']['content']==F['ENDPOINTS.json']['content'],'Entire staged source/audit/metadata equal providers')
 packet=json.loads(S['source_packet']['content'])
 C(small(S['source_packet'])['git_blob']=='4b2a06dedb3bbbe2ff79a47ac42e096d6192719e','Exact current source-owner packet')
 for name,body in [('ElevenFiveFourMirroredTwelveImmediateSelected.lean.txt',source),('ImportedAudit.lean.txt',audit),('ENDPOINTS.json',F['ENDPOINTS.json']['content'])]:
  row=packet['files'][name];text_record(row,'Current packet '+name);C(row['content']==body,'Exact packet body '+name)
 C(packet['compiler_repair_packet']==X['source_repair']['git_blob']=='740cb78dca2d9e0e434f3efa215c05135cc0fa71','Compiler repair packet authority')
 repair=json.loads(X['source_repair']['content']);peer=json.loads(X['source_review']['content'])
 C(repair['source_text']==source and repair['audit_text']==audit,'Original source/audit equal exact two-edit repair')
 C(act['review']==X['source_review']['git_blob']=='b8bc7a43db25914073d0811d93858aa2ccce97ae','Independent R4 delta review bound')
 C(peer['status']=='PASS_SOURCE_DELTA_PUBLIC_API_STATIC_ONLY' and peer['check_count']==178 and peer['finding_count']==11 and not peer['source_correction_required'],'Completed178+11 source approval')
 C(peer['source']==SOURCE and peer['audit']==AUDIT and all(x['passed'] for x in peer['checks']),'Source approval exact complete checked bytes')
 C(peer['program']==small(X['source_review_program']),'Source review checker identity')
 C(meta['module']==M and meta['source']==SOURCE and meta['audit']==AUDIT and meta['full_endpoint_count']==2,'Current full2 metadata exact')
 C(meta['imports']==['P196.Foundations.LychrelDigitSums'],'Literal Foundation-only closure')
 policy={};exec(compile(X['source_policy']['content'],'pinned_source_policy.py','exec'),policy)
 for name,body,imports in [('source',source,['P196.Foundations.LychrelDigitSums']),('audit',audit,[M])]:
  clean=policy['strip'](body)
  C(policy['imports'](body)==imports,'Exact imports '+name)
  C(not list(policy['banned_matches'](clean)) and not list(policy['meta_matches'](clean)),'Source-policy pass '+name)
 C(re.findall(r'^#print axioms (.+)$',audit,re.M)==NAMES,'Both exact imported axiom queries')
 table=[]
 for index,count in enumerate((15,25)):
  e=meta['endpoints'][index];name=e['name'];h=header(source,name);args=arguments(h);p=peer['full_endpoint_table'][index]
  C(e['fully_qualified_name']==NAMES[index] and h==e['source_type']==p['complete_public_type'],'Complete actual public type '+name)
  C(args==e['argument_names']==p['argument_names'] and len(args)==count==e['argument_count'],'Full argument list '+name)
  C(e['audit_example']==p['complete_expanded_audit_example'] and e['audit_example'] in audit,'Complete imported expanded example '+name)
  table.append(dict(name=name,fully_qualified_name=NAMES[index],argument_count=count,argument_names=args,complete_public_type=h,complete_expanded_audit_example=e['audit_example'],source=SOURCE,object=OBJECT,axioms=['propext','Classical.choice','Quot.sound']))
 C(len(re.findall(r'^example\b',audit,re.M))==2,'No skipped full type endpoint')
 obj=A['binaries']['work/'+REL+'.olean'];binary_record(obj,OBJECT,'Actual new same object')
 C(set(A['binaries'])=={'work/'+REL+'.olean'},'Only the one new target object in binary target inventory')
 C('work/'+REL+'.trace' in A['absent'],'No target trace invented')
 C(set(A['relative_inventory'])==set(F)|{'work/'+REL+'.olean'}|{'work/'+x[0] for x in FOUNDATION},'Entire original16-file inventory exact')
 C(len(F)==12,'All12 original text members retained')
 C(reuse['old_native']==0 and len(reuse['files'])==3 and len(D['dependencies'])==3,'Only copied accepted Foundation source/object/trace')
 for row,expected,activation in zip(D['dependencies'],FOUNDATION,act['dependencies']):
  path,size,sha,git=expected;want=dict(bytes=size,sha256=sha,git_blob=git)
  C(row['descriptor']==activation and activation['path']==path,'Literal dependency descriptor '+path)
  C({k:activation[k] for k in PIN_KEYS}==want,'Accepted dependency identity '+path)
  for where in ('provider','copy'):
   rec=row[where]
   if 'content' in rec:text_record(rec,where+' '+path)
   binary_record(rec,want,where+' full bytes '+path)
  C(row['provider']['path']==activation['original_local_path'] and row['copy']['path']==A['directory']+'/work/'+path,'Actual copy paths '+path)
  C(reuse['files'][path]==dict(source=activation['original_local_path'],destination=row['copy']['path'],bytes=size,sha256=sha),'Original dependency reuse receipt '+path)
 C(set(reuse['files'])=={x[0] for x in FOUNDATION},'No extra old supplier')
 C(small(S['driver'])=={k:act['driver'][k] for k in PIN_KEYS} and S['driver']['git_blob']=='c67f92f0f24640dec5431268f8af2211831bee20','Unchanged bound original driver')
 C(S['helper']['git_blob']=='1168180f307e7f4dd05e81a8a07198923e75fbac' and S['helper']['sha256']==act['stage_helper_sha256'],'Exact original stage helper')
 C(S['control']['git_blob']=='7fc407c66850c87e064884a8818a0335fde26683','Exact original runtime control')
 C("assert not output.exists()" in S['driver']['content'] and "os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})" in S['driver']['content'],'Original freshness and single-CPU binding retained')
 control=json.loads(S['control']['content']);receipt=json.loads(S['runtime_receipt']['content']);manifest=json.loads(S['runtime_manifest']['content']);runtime=X['expected_runtime']
 C(control['toolchain']==receipt['toolchain']==manifest['toolchain']==runtime['toolchain'],'Exact Lean4.19 runtime toolchain')
 C(control['checker_commit']==receipt['checker_commit']==manifest['checker_commit']==runtime['checker_commit'],'Exact official checker source commit')
 C(S['runtime_receipt']['sha256']==control['runtime']['export_receipt_sha256']==runtime['export_receipt_sha256'],'Exact accepted runtime receipt')
 C(S['runtime_manifest']['sha256']==receipt['manifest_sha256']==control['runtime']['manifest_sha256']==runtime['manifest_sha256'],'Complete accepted runtime manifest')
 C(receipt['status']=='PASS_TOOL_EXPORT' and receipt['p196_compilations']==receipt['p196_replays']==0 and manifest['p196_compilations']==manifest['p196_replays']==0,'Runtime is a tool-only export')
 C(len(manifest['files'])==len({x['path'] for x in manifest['files']})==receipt['file_records']==5145,'Complete unique runtime member inventory')
 members={x['path']:x for x in manifest['files']}
 for key,field,pathfield in [('compiler','lean_sha256','lean_path'),('checker','checker_sha256','checker_path')]:
  observed=D['executables'][key];member=members[manifest[pathfield]]
  C(observed['path']==act[key] and observed['full_bytes_read'] and observed['stable_before_after'],'Actual executable stable read '+key)
  C(observed['sha256']==member['sha256']==receipt[field]==manifest[field]==control['runtime'][field]==runtime[field],'Exact executable identity across all authorities '+key)
  C(observed['bytes']==member['bytes'] and member['type']=='file' and int(observed['mode'],8)==member['mode'],'Exact executable bytes/mode '+key)
 C(act['runtime_receipt']==S['runtime_receipt']['path'] and act['runtime_control']==S['control']['path'],'Actual runtime receipt/control paths')
 work=A['directory']+'/work';source_path=work+'/'+REL+'.lean';object_path=work+'/'+REL+'.olean';audit_path=A['directory']+'/ImportedAudit.lean'
 commands={'compile':[act['compiler'],'-DwarningAsError=true','-j1','-o',object_path,source_path],'replay':[act['checker'],M],'audit':[act['compiler'],'-DwarningAsError=true','-j1',audit_path]}
 stage_table=[]
 for index,stage in enumerate(('compile','replay','audit')):
  rec=json.loads(F['evidence/'+stage+'.json']['content']);log=F['evidence/'+stage+'.log']['content']
  C(result['stages'][index]==rec,'Complete result contains actual '+stage+' receipt')
  C(rec['stage']==stage and rec['status']=='PASS' and rec['exit_code']==0,'Successful actual '+stage)
  C(rec['command']==commands[stage],'Exact native command '+stage)
  C(rec['cwd']==work and rec['LEAN_PATH']==work and rec['LEAN_NUM_THREADS']=='1','Exact actual cwd/LEAN_PATH/thread '+stage)
  C(rec['limits']==LIMITS,'Unchanged8GiB/1200CPU/1200wall '+stage)
  C(rec['source_sha256']==SOURCE['sha256'] and rec['audit_source_sha256']==AUDIT['sha256'],'Exact source/audit snapshots '+stage)
  C(rec['dependency_reuse_sha256']==F['evidence/dependency-reuse.json']['sha256'],'Exact dependency snapshot '+stage)
  C(rec['log_sha256']==pin(log)['sha256'],'Whole raw original log '+stage)
  C(rec['object_sha256']==OBJECT['sha256'] and rec['object_bytes']==OBJECT['bytes'],'Actual object binding '+stage)
  if stage!='compile':C(rec['input_object_sha256']==OBJECT['sha256'],'Same input object '+stage)
  else:C('input_object_sha256' not in rec,'Compile begins without a target object')
  C(isinstance(rec['seconds'],(float,int)) and 0<rec['seconds']<1200,'Within unchanged wall limit '+stage)
  stage_table.append(dict(stage=stage,receipt=small(F['evidence/'+stage+'.json']),log=small(F['evidence/'+stage+'.log']),command=rec['command'],seconds=rec['seconds'],exit_code=rec['exit_code'],object=OBJECT))
 C(len(result['stages'])==3,'Exactly three original stages')
 axiom_pattern=re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",re.S)
 parsed={}
 for stage in ('compile','audit'):
  log=F['evidence/'+stage+'.log']['content'];found=axiom_pattern.findall(log)
  C(len(found)==2 and [x[0] for x in found]==NAMES,'Complete exact two axiom outputs '+stage)
  C(not axiom_pattern.sub('',log).strip(),'No unexamined diagnostics or extra text '+stage)
  vals={name:[a.strip() for a in axioms.split(',')] for name,axioms in found}
  C(all(v==['propext','Classical.choice','Quot.sound'] for v in vals.values()),'Only exact standard3 axioms '+stage)
  parsed[stage]=vals
 C(F['evidence/replay.log']['content']=='','Official checker succeeded with empty original log')
 C(parsed['audit']==result['axioms']==parsed['compile'],'Result axiom data matches both exact logs')
 history=[]
 for n,code,label,sha in [('1',-9,'R2_COMPILE_FAILURE_CAUSE_UNDETERMINED','542c416475f78a4429e1e13f96fbf44e81f9617f30fc846181e75ff23e5bc119'),('2',1,'R3_STRICT_LINT_AND_REDUNDANT_TACTIC_FAILURE','1a3c0aa0ac29ce9549622fae0c0b080fe7c1eb3dc74bb7ef1e171ffe241c5c40')]:
  prev=D['attempts'][n];pf=prev['files'];pr=json.loads(pf['RESULT.json']['content']);pc=json.loads(pf['evidence/compile.json']['content'])
  C(pr['status']=='FAILED' and pr['native_processes']==1 and pr['old_native']==0 and pr['acceptance_credit']==0,'Preserved failed original '+n)
  C(pr['stages']==[pc] and pc['exit_code']==code and pr['source_sha256']==pf['work/'+REL+'.lean']['sha256']==sha,'Exact previous source/failure '+n)
  C(pc['log_sha256']==pf['evidence/compile.log']['sha256'],'Complete previous raw log '+n)
  C(pr['activation_blob']==pf['ACTIVATION.json']['git_blob'],'Previous activation identity '+n)
  C(not prev['binaries'] and all('evidence/'+s+'.json' in prev['absent'] for s in ('replay','audit')),'No object/later-stage credit '+n)
  history.append(dict(attempt=int(n),status=label,activation=small(pf['ACTIVATION.json']),source=small(pf['work/'+REL+'.lean']),compile_receipt=small(pf['evidence/compile.json']),compile_log=small(pf['evidence/compile.log']),result=small(pf['RESULT.json']),new_native=1,old_native=0,admitted=False))
 C(D['attempts']['1']['files']['evidence/compile.log']['content']=='','R2 killed compile retains empty log/no inferred cause')
 oldlog=D['attempts']['2']['files']['evidence/compile.log']['content']
 C(':75:5: error: unused variable '+chr(96)+'hub'+chr(96) in oldlog and ':280:4: error: no goals to be solved' in oldlog and 'sorryAx' in oldlog,'Both R3 diagnostics and failed-source sorryAx retained')
 prep=json.loads(X['preparation_failure']['content']);pa=json.loads(S['attempt3_activation']['content']);partial=D['attempt3_partial']
 C(X['preparation_failure']['git_blob']==act['prior_preparation_failure']['failure_record']=='666f403090e96495b6f8fa0d9276ff72ed118ace','Exact preserved preparation-failure record')
 C(S['attempt3_activation']['git_blob']==prep['activation']==act['prior_preparation_failure']['activation']=='d8589490578e8429c344b5baf7b8ca4996fc2f98','Distinct attempted3 activation')
 C(prep['status']=='PREPARATION_FAILED_BEFORE_NATIVE' and prep['native_processes']==0 and prep['proof_verdict'] is None,'Attempt3 is pre-native, not a failed Lean proof')
 trace=prep['actual_tool_result']['output']
 C(prep['actual_tool_result']['exit_code']==1 and 'OSError: [Errno 28] No space left on device' in trace and 'handle.write(data)' in trace and 'line 10, in <module>' in trace,'Actual ENOSPC traceback before stage launch')
 driver=S['driver']['content']
 C(driver.index('h.install(new,old.read_bytes())')<driver.index('h.run_stage(stage,command'),'Pinned driver places failed dependency install before every native invocation')
 C(pa['output']==partial['directory'] and pa['output']!=act['output'],'Fresh original4 does not resume partial3')
 C(all(partial['absent'].values()),'No target source/object or stage receipt in preserved partial3')
 C(len(partial['inventory'])==2,'Only partial Foundation source/object in attempt3')
 C(partial['inventory'][0]['sha256']==FOUNDATION[0][2] and partial['inventory'][1]['bytes']==8388608 and partial['inventory'][1]['sha256']=='5b05869f1dbd11f2593d097fe1fe3de439dbf2b26dd339726bd38058c5e1aed5','Exact preserved partial old object is not used in original4')
 history.append(dict(attempt=3,status='PREPARATION_ENOSPC_BEFORE_NATIVE',activation=small(S['attempt3_activation']),failure_record=small(X['preparation_failure']),partial_files=[{k:v for k,v in x.items() if k!='content'} for x in partial['inventory']],new_native=0,old_native=0,admitted=False))
 storage=json.loads(I['storage_recovery']['content'])
 C(I['storage_recovery']['bytes']==act['storage_recovery']['bytes'] and I['storage_recovery']['sha256']==act['storage_recovery']['sha256'],'Storage recovery evidence bound by new activation')
 C(storage['native_processes']==storage['source_changes']==storage['runtime_changes']==storage['deleted_paths']==0 and storage['replaced_duplicate_paths']==1563,'Reclamation remains data-only with every pathname retained')
 C(act['prior_failure']['R2_activation']==history[0]['activation']['git_blob'] and act['prior_failure']['R3_activation']==history[1]['activation']['git_blob'],'Both actual compiler failures are linked in fresh activation')
 C(I['actions']==dict(native_executions=0,provider_original_acquisitions=0,ref_actions=0),'Independent review runs no native/provider/ref')
 findings=[
  'The exact current R4 source and complete two-endpoint audit were independently bound to the original attempt4 staged files, source providers, source-owner packet, independent178+11 delta review, and genuine127b activation.',
  'The complete15/25 public types and explicit imported expanded examples are retained. The unchanged full audit checks both endpoints, not only axiom names.',
  'Original compile, official same-object replay and imported audit all exited0 in their original order under unchanged8GiB/1200CPU/1200wall/one-thread settings.',
  'The actual new2815040-byte object was read completely and matches the output of all three stages and both replay/audit input-object hashes.',
  'Compile and imported-audit logs each contain exactly the two expected endpoint outputs with propext, Classical.choice and Quot.sound only. The official replay log is empty with exit0.',
  'The current target imports only the accepted Foundation. Its original provider and staged source/object/trace were independently read and match all three accepted pins and the original reuse receipt.',
  'The exact original driver/helper/runtime control are retained; their freshness, thread, resource and object-snapshot guards remain unchanged.',
  'The full accepted runtime manifest and receipt bytes are bound. Current compiler/checker binaries were completely rehashed and match the manifest, receipt and runtime control. Other library members rely on the accepted manifest instead of a new filesystem-wide hash census.',
  'R2 attempt1 remains a killed compile with empty log and undetermined cause; R3 attempt2 remains its two strict compiler diagnostics with failed-source sorryAx. Neither has target object/replay/audit or admission credit.',
  'Attempt3 failed while copying accepted dependencies. Its actual ENOSPC traceback is before the pinned driver native loop, and the partial8MiB old object remains separately preserved. It is not classified as a Lean compile failure.',
  'Attempt4 uses a distinct fresh output and complete accepted Foundation object. No bytes from the partial attempt3 object enter the successful closure.',
  'The hardlink recovery is retained as storage provenance. This review authenticates its receipt and the fresh copied bytes, without independently claiming exact physical reclamation from scoped inode accounting.',
  'This result establishes complete original evidence for the one generic module/full2 endpoints. It does not assert an actual196 conclusion or perform final Root admission.'
 ]
 return dict(schema='p196-independent-u12-r4-original-full2-review-v1',status='PASS_ORIGINAL_FULL2_DATA_PENDING_ROOT_ADMISSION',reviewer='direct196_frontier',program=pin(program),inputs=pin(raw),collector_program=small(I['collector_program']),source_owner=OWNER,module=M,activation=small(F['ACTIVATION.json']),source=SOURCE,audit=AUDIT,object=OBJECT,metadata=small(F['ENDPOINTS.json']),source_packet=small(S['source_packet']),independent_source_review=small(X['source_review']),result=small(F['RESULT.json']),full_endpoint_count=2,argument_counts=[15,25],check_count=len(checks),checks=checks,finding_count=len(findings),findings=findings,endpoint_object_table=table,original_stage_table=stage_table,axioms=parsed['audit'],dependency_table=[dict(path=x[0],bytes=x[1],sha256=x[2],git_blob=x[3],new_native=0) for x in FOUNDATION],runtime=dict(control=small(S['control']),receipt=small(S['runtime_receipt']),manifest=small(S['runtime_manifest']),compiler=small(D['executables']['compiler']),checker=small(D['executables']['checker']),toolchain=runtime['toolchain'],checker_commit=runtime['checker_commit'],other_runtime_members_freshly_rehashed=False),previous_attempts=history,storage_recovery=small(I['storage_recovery']),original_scope=dict(new_modules=1,full_endpoints=2,new_native=3,old_modules=1,old_native=0),independent_binary_reads_qualified=True,binary_payloads_in_inputs=False,original_objects_remain_at_collected_paths=True,proposal=dict(eligible_for_root_admission=True,module=M,endpoints=NAMES,actual196_conclusion=False,acceptance_performed=False),actions=dict(native_executions=0,provider_original_acquisitions=0,ref_actions=0,acceptance_credit=0))
if __name__=='__main__':
 if len(sys.argv)!=3:raise SystemExit('Usage: python3 check_original.py INPUTS.json REVIEW.json')
 raw=Path(sys.argv[1]).read_bytes();report=review(json.loads(raw),raw,Path(__file__).read_bytes())
 output=(json.dumps(report,ensure_ascii=False,indent=2)+'\n').encode()
 with Path(sys.argv[2]).open('xb') as f:f.write(output)
 print(json.dumps(dict(status=report['status'],checks=report['check_count'],findings=report['finding_count'],report=pin(output))))
