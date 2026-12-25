"""Independent original-evidence validation; never executes any proof/controller."""
from pathlib import Path
import base64, hashlib, json, re

D=Path('/workspace/scratch/ab208c869d0b/research_cache/original_frozen18_r1_0e5b')
checks=[];pins={};bodies={}
def eq(a,b,label):
    if a!=b:raise AssertionError(label+': '+repr(a)[:200]+' != '+repr(b)[:200])
    checks.append(label)
def ok(value,label):
    if not value:raise AssertionError(label)
    checks.append(label)
def pin(data):
    if isinstance(data,str):data=data.encode()
    return {'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()}
def plain(p):return {k:p[k] for k in ['bytes','sha256']}
def local(path):return json.loads((D/path).read_text())
def raw(path):
    if path in bodies:return bodies[path]
    response=local('raw/'+path+'.response.json')
    if 'structuredContent' in response:response=response['structuredContent']
    encoding=response['encoding']
    data=base64.b64decode(response['content'],validate=False) if encoding=='base64' else response['content'].encode()
    p=pin(data);eq(p['git_blob'],response['sha'],'Original returned Git blob '+path)
    bodies[path]=data;pins[path]=p
    return data
def J(path):return json.loads(raw(path))
def text(path):return raw(path).decode('utf-8')
def describe(path):return {'commit':carrier,'path':report_root+'/'+path,'encoding':'raw',**plain(pins[path])}
def render(row):
    if row['audit_layout']=='interleaved':
        return row['audit_header']+'\n'.join(e+'\n#print axioms '+n+'\n' for e,n in zip(row['type_examples'],row['endpoints']))
    return row['audit_header']+'\n'.join(row['type_examples'])+'\n'+''.join('#print axioms '+n+'\n' for n in row['endpoints'])

s=local('FROZEN_INTAKE_PROJECTION.json');meta=local('ACTUAL_PUBLICATION.json')
carrier=meta['carrier'];report_root=meta['root'];P=J('publication-manifest.json')
ctl=J('prepared-control.json');root=J('result.json');runtime=J('runtime-receipt.json')
run=local('workflow_run_final.json');commit=local('carrier_commit.json')
eq(run['id'],s['run'],'Actual workflow run ID');eq(run['head_sha'],s['candidate'],'Actual exact candidate head')
eq(run['head_branch'],s['branch'],'Actual branch');eq(run['event'],'push','Original push event')
eq(run['run_attempt'],1,'First attempt of this repaired candidate');eq(run['status'],'completed','Observed workflow completion')
eq(commit['sha'],carrier,'Actual publication carrier')
eq([x['sha'] for x in commit['parents']],[s['candidate']],'Carrier directly preserves the activated candidate')
eq(P['source_commit'],s['candidate'],'Publication candidate');eq(P['workflow_run'],s['run'],'Publication run')
eq(P['workflow_attempt'],1,'Publication first attempt');eq(P['branch'],s['branch'],'Publication branch')
eq(P['validation_errors'],[],'No publisher validation error')
eq(P['scope'],s['scope']['groups'],'Publication full frozen scope')
eq(root['source_commit'],s['candidate'],'Root result candidate');eq(int(root['workflow_run']),s['run'],'Root result run')
eq(ctl['dependencies'],s['expected_original_dependencies'],'Exact full35 original identity map')
eq(len(ctl['dependencies']),35,'Original dependency count35')
eq([ctl['dependency_compilations'],ctl['dependency_replays']],[0,0],'No old proof execution in preparation')
for key in ['runtime','toolchain','checker_commit']:eq(ctl[key],s[key],'Frozen '+key)
eq(len(ctl['modules']),18,'All18 prepared targets')
prepared=[]
for row in s['modules']:
    prepared.append({'module':row['module'],'source_sha256':row['source']['sha256'],'source_bytes':row['source']['bytes'],
      'original_source_commit':row['source']['original_commit'],'imports':row['imports'],'endpoints':row['endpoints'],
      'type_examples':row['type_examples'],'audit_path':row['audit_path'],'audit_header':row['audit_header'],
      'audit_layout':row['audit_layout'],'audit_bytes':row['audit']['bytes'],'audit_sha256':row['audit']['sha256']})
eq(ctl['modules'],prepared,'All18 intended source/import/type/audit rows')
for path,p in s['manifest']['files'].items():eq(P['files']['frozen-input/'+path],p,'Published frozen payload '+path)
eq(P['files']['frozen-input/payload_manifest.json'],plain(s['manifest_pin']),'Published frozen manifest')
eq(P['files']['frozen-input/input.json'],plain(s['input_pin']),'Published frozen input')
eq(P['files']['control.json'],plain(pins['prepared-control.json']),'Prepared control second publication copy')
for path,p in ctl['files'].items():
    published='actual-files/'+path[5:] if path.startswith('work/') else 'import-provenance/'+path[11:] if path.startswith('provenance/') else 'frozen-input/'+path
    eq(P['files'][published],p,'Published preparation material '+path)
eq(runtime['status'],'EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH','Copied runtime status')
for key,expected in [('artifact_id',s['runtime_artifact']['id']),('artifact_sha256',s['runtime_artifact']['sha256']),
                     ('manifest_sha256',s['runtime']['manifest_sha256']),('export_receipt_sha256',s['runtime']['export_receipt_sha256'])]:
    eq(runtime[key],expected,'Runtime '+key)
eq([runtime[k] for k in ['native_processes_launched','runtime_builds','p196_compilations','p196_replays','proof_acceptance_credit']],[0]*5,'Runtime transfer gives no proof credit')
eq(runtime['destination'],'/workspace/scratch/ffba608bf883/native_runtime','Exact runtime destination')
k=len(P['accepted_modules']);eq(len(root['accepted_modules']),k,'Root and publisher accepted-prefix count')
ok(0<=k<=18,'Accepted-prefix count bounded')
eq([x['module'] for x in P['accepted_modules']],[x['module'] for x in s['modules'][:k]],'Exactly the initial topological prefix')
eq(P['accepted_endpoints'],[e for x in s['modules'][:k] for e in x['endpoints']],'Complete accepted-prefix endpoint list')
eq([x['module'] for x in P['module_statuses']],[x['module'] for x in s['modules']],'All18 published status rows ordered')
PASS='STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS'
eq([x['status'] for x in P['module_statuses'][:k]],[PASS]*k,'Accepted-prefix statuses are all PASS')
eq([x['status'] for x in P['module_statuses'][k+1:]],['NOT_COMPLETED']*max(0,17-k),'No target bypassed a failed predecessor')
if k==18:
    eq(P['status'],'EIGHTEEN_MODULES_TWENTY_SIX_ENDPOINTS_PASS','Complete publication status')
    eq(root['status'],P['status'],'Complete root status')
    eq([root['native_processes'],root['dependency_compilations'],root['dependency_replays']],[54,0,0],'Complete54 new, zero old stages')
    eq(root['endpoints'],P['accepted_endpoints'],'Complete root endpoint list')
    eq(root['scope'],s['scope']['groups'],'Complete root scope')
else:
    eq(P['status'],'FAILED','Partial run publication status')
    eq(root['status'],'FAILED','Partial root status')
    eq(root['failed_module'],s['modules'][k]['module'],'First unaccepted target failed')
    eq(root['scope'],'Only separately completed module results retain acceptance','Partial-result credit boundary')
    eq(P['module_statuses'][k]['status'],'FAILED','Failed target status is retained')
global_checks=list(checks)
accepted_ledgers=[]

for index,row in enumerate(s['modules'][:k]):
    check_start=len(checks);module=row['module'];folder=f'modules/{index:02d}-'+module.split('.')[-1];M=folder+'/'
    F='actual-files/'+module.replace('.','/')
    module_paths=[M+x for x in ['result.json','ImportedAudit.lean','evidence/control.json','evidence/dependency-reuse.json',
                 'evidence/compile.json','evidence/compile.log','evidence/replay.json','evidence/replay.log','evidence/audit.json','evidence/audit.log']]
    full16=['publication-manifest.json','prepared-control.json','runtime-receipt.json','result.json',F+'.lean',F+'.olean']+module_paths
    eq(len(full16),16,'Full16 file inventory '+module)
    for path in full16:
        raw(path)
        if path!='publication-manifest.json':eq(plain(pins[path]),P['files'][path],'Actual published byte/hash '+path)
    mr=J(M+'result.json');mc=J(M+'evidence/control.json');reuse=J(M+'evidence/dependency-reuse.json')
    eq(mr['status'],PASS,'Actual accepted module status '+module)
    eq(mr['module'],module,'Actual module name '+module)
    eq(mr['source_commit'],s['candidate'],'Actual module candidate '+module)
    eq(int(mr['workflow_run']),s['run'],'Actual module run '+module)
    eq(mr['original_source_commit'],row['source']['original_commit'],'Actual mathematical source owner '+module)
    eq(mr['scope'],s['module_scopes'][index],'Module-specific mathematical scope '+module)
    eq(mr['mathematical_group'],s['module_groups'][index],'Module-specific group '+module)
    eq(plain(pins[F+'.lean']),{k:row['source'][k] for k in ['bytes','sha256']},'Exact immutable source '+module)
    eq(plain(pins[M+'ImportedAudit.lean']),{k:row['audit'][k] for k in ['bytes','sha256']},'Exact full audit '+module)
    eq(text(M+'ImportedAudit.lean'),render(row),'Expanded intended full-type audit '+module)
    for key,val in [('source_sha256',row['source']['sha256']),('audit_sha256',row['audit']['sha256']),
                    ('endpoints',row['endpoints']),('explicit_type_examples',row['type_examples']),
                    ('full_type_examples',len(row['endpoints'])),('control_sha256',pins['prepared-control.json']['sha256']),
                    ('driver_sha256',s['manifest']['files'][s['driver']]['sha256']),
                    ('object_sha256',pins[F+'.olean']['sha256']),('object_bytes',pins[F+'.olean']['bytes'])]:
        eq(mr[key],val,'Actual module '+key+' '+module)
    eq([mr['native_processes'],mr['dependency_compilations'],mr['dependency_replays']],[3,0,0],'Exactly3 new zero-old stages '+module)
    eq(mc,prepared[index],'Actual complete module control '+module)
    eq(reuse['original_dependencies'],s['expected_original_dependencies'],'All35 original dependency identities '+module)
    eq([reuse['dependency_compilations'],reuse['dependency_replays']],[0,0],'Reuse has no old execution '+module)
    prior=[{key:root['accepted_modules'][j][key] for key in ['module','source_sha256','object_sha256','result_sha256']} for j in range(index)]
    eq(reuse['accepted_prior_targets'],prior,'Exact already-verified prior-target context '+module)
    prior_root=root['accepted_modules'][index]
    eq({key:v for key,v in prior_root.items() if key not in ('result_path','result_sha256')},mr,'Root embeds exact module result '+module)
    eq(prior_root['result_sha256'],pins[M+'result.json']['sha256'],'Root accepted module result pin '+module)
    eq(prior_root['result_path'],M+'result.json','Root module result path '+module)
    published={'module':module,'source_sha256':row['source']['sha256'],'object_sha256':pins[F+'.olean']['sha256'],
       'result_sha256':pins[M+'result.json']['sha256'],'result_path':M+'result.json',
       'endpoints':row['endpoints'],'explicit_type_examples':row['type_examples']}
    eq(P['accepted_modules'][index],published,'Publisher exact independently accepted module record '+module)
    records=[J(M+'evidence/'+stage+'.json') for stage in ['compile','replay','audit']]
    eq(mr['records'],records,'Exact original stage receipt array '+module)
    cwd=records[0]['cwd'];ok(cwd.startswith('/home/runner/work/_temp/') and cwd.endswith('/work'),'Controlled original work directory '+module)
    source_path=cwd+'/'+module.replace('.','/')+'.lean';object_path=source_path[:-5]+'.olean'
    audit_path=cwd[:-5]+'/'+M+'ImportedAudit.lean'
    compiler='/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean'
    checker='/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker'
    commands=[[compiler,'-DwarningAsError=true','-j1','-o',object_path,source_path],[checker,'-v',module],
              [compiler,'-DwarningAsError=true','-j1',audit_path]]
    for j,stage in enumerate(['compile','replay','audit']):
        record=records[j]
        eq(record['stage'],stage,'Stage identity '+module+' '+stage)
        eq(record['command'],commands[j],'Exact strict command '+module+' '+stage)
        eq([record['cwd'],record['LEAN_PATH'],record['LEAN_NUM_THREADS']],[cwd,cwd,'1'],'Original path and thread '+module+' '+stage)
        eq(record['limits'],{'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200},'Unchanged exact caps '+module+' '+stage)
        eq([record['exit_code'],record['status']],[0,'PASS'],'Observed successful stage '+module+' '+stage)
        for key,val in [('source_sha256',row['source']['sha256']),('audit_source_sha256',row['audit']['sha256']),
                        ('dependency_reuse_sha256',pins[M+'evidence/dependency-reuse.json']['sha256']),
                        ('log_sha256',pins[M+'evidence/'+stage+'.log']['sha256']),
                        ('object_sha256',pins[F+'.olean']['sha256']),('object_bytes',pins[F+'.olean']['bytes'])]:
            eq(record[key],val,'Stage '+key+' '+module+' '+stage)
        if j: eq(record['input_object_sha256'],pins[F+'.olean']['sha256'],'Replay/audit SAME emitted object '+module+' '+stage)
        else:ok('input_object_sha256' not in record,'New target had no preexisting emitted object '+module)
        ok(isinstance(record['seconds'],(int,float)) and 0<=record['seconds']<=1200,'Successful elapsed bound '+module+' '+stage)
    eq(text(M+'evidence/replay.log'),'replaying '+module+'\n','Exact original replay log '+module)
    for stage in ['compile','audit']:
        log=text(M+'evidence/'+stage+'.log');matches=re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log,re.S)
        axes={name:[a.strip() for a in ax.split(',') if a.strip()] for name,ax in matches}
        eq(len(matches),len(row['endpoints']),'No duplicate or missing axiom output '+module+' '+stage)
        eq(set(axes),set(row['endpoints']),'Full endpoint axiom output '+module+' '+stage)
        eq(axes,mr['axioms'],'Exact actual axiom record '+module+' '+stage)
        for name,ax in axes.items():ok(set(ax)<=set(s['allowed_axioms']),'Allowed imported axioms '+name+' '+stage)
        ok(not re.search(r'sorryAx|error:|warning:|panic|stack overflow|out of memory',log,re.I),'Clean actual proof log '+module+' '+stage)
    accepted={
      'status':'READY_ORIGINAL_ACCEPTANCE','module':module,'folder':folder,'driver_filename':s['driver'],
      'expected_control_schema':ctl['schema'],'expected_original_source_commit':s['candidate'],
      'expected_original_workflow_run':str(s['run']),'expected_source_sha256':row['source']['sha256'],
      'expected_audit_sha256':row['audit']['sha256'],'expected_audit_header':row['audit_header'],
      'expected_endpoints':row['endpoints'],'expected_type_examples':row['type_examples'],'expected_imports':row['imports'],
      'expected_original_dependency_count':35,'expected_dependencies':list(s['expected_original_dependencies']),
      'original_dependencies':s['expected_original_dependencies'],'original_source_commit':row['source']['original_commit'],
      'original_module_order':[x['module'] for x in s['modules']],'carrier_commit':carrier,'publication_root':report_root,
      'source_commit':s['candidate'],'workflow_run':str(s['run']),
      'files':{'publication-manifest.json':describe('publication-manifest.json'),'control.json':describe('prepared-control.json'),
               'runtime-receipt.json':describe('runtime-receipt.json')},
      'module_files':{path[len(M):]:describe(path) for path in module_paths},'source':describe(F+'.lean'),'object':describe(F+'.olean'),
      'original_batch_index':index,'original_accepted_prior_targets':prior}
    ledger={'schema':'p196-r91-original-batch-module-intake-ledger-v1','status':'PASS_FULL16_ORIGINAL_BATCH_MODULE_SOURCE_OBJECT_RECEIPTS_FULL_TYPES',
      'original_candidate':s['candidate'],'original_source_owner':row['source']['original_commit'],
      'actual_acceptance':{'carrier':carrier,'root':report_root,'workflow_run':s['run'],'job':s['job'],'module_index':index},
      'scope':s['scope'],'independent_intake':{'raw_pins':{path:pins[path] for path in full16},'same_object':plain(pins[F+'.olean']),
       'full_type_examples':row['type_examples'],'commands':commands,'seconds':[r['seconds'] for r in records],
       'axioms':mr['axioms'],'audit_log':text(M+'evidence/audit.log'),'original_dependency_count':35,
       'accepted_prior_targets':prior,'shared_batch_checks':global_checks,'module_checks':checks[check_start:],
       'checks_passed':len(global_checks)+len(checks)-check_start,'native_executions_by_reviewer':0},
      'accepted_import':accepted,'original_object_git_blob':pins[F+'.olean']['git_blob'],'controller_review':s['controller_review'],
      'frozen_input_and_manifest':{'input':s['input_pin'],'manifest':s['manifest_pin']},
      'reviewer_native_executions':0,'reviewer_ref_mutations':0,'p196_status':'UNRESOLVED'}
    accepted_ledgers.append(ledger)

failure=None
if k<18:
    row=s['modules'][k];module=row['module'];folder=f'modules/{k:02d}-'+module.split('.')[-1];M=folder+'/'
    F='actual-files/'+module.replace('.','/');start=len(checks)
    available=[path for path in P['files'] if path.startswith(M) or path in [F+'.lean',F+'.olean']]
    ok(M+'result.json' in available and F+'.lean' in available,'Failed module original result and source exist')
    for path in available:raw(path);eq(plain(pins[path]),P['files'][path],'Failure actual raw byte/hash '+path)
    result=J(M+'result.json');eq(result['status'],'FAILED','Actual failed module result')
    eq(result['module'],module,'Actual failed module identity');eq(result['source_commit'],s['candidate'],'Failure candidate')
    eq(int(result['workflow_run']),s['run'],'Failure original run')
    eq(plain(pins[F+'.lean']),{key:row['source'][key] for key in ['bytes','sha256']},'Failure exact source owner bytes')
    eq(plain(pins[M+'ImportedAudit.lean']),{key:row['audit'][key] for key in ['bytes','sha256']},'Failure exact full audit bytes')
    eq(text(M+'ImportedAudit.lean'),render(row),'Failure full-type audit regeneration')
    eq(J(M+'evidence/control.json'),prepared[k],'Failure exact intended source/type/control')
    reuse=J(M+'evidence/dependency-reuse.json')
    eq(reuse['original_dependencies'],s['expected_original_dependencies'],'Failure original35 context remains exact')
    prior=[{key:x[key] for key in ['module','source_sha256','object_sha256','result_sha256']} for x in root['accepted_modules']]
    eq(reuse['accepted_prior_targets'],prior,'Failure sees only genuine completed earlier targets')
    eq([reuse['dependency_compilations'],reuse['dependency_replays']],[0,0],'Failure executes no old module')
    stages=[stage for stage in ['compile','replay','audit'] if M+'evidence/'+stage+'.json' in available]
    ok(bool(stages),'Failure has an actual stage receipt')
    eq(stages,['compile','replay','audit'][:len(stages)],'Failure stages are an initial prefix')
    records=[J(M+'evidence/'+stage+'.json') for stage in stages]
    eq(result['completed_records'],records[:-1],'Successful prior stages retained exactly in failed module')
    eq([x['status'] for x in records[:-1]],['PASS']*(len(records)-1),'Only actual prior stages passed')
    ok(records[-1]['status'] in ['FAIL','TIMEOUT'],'Last actual stage records a failure')
    launched=sum('launch_error' not in x for x in records)
    eq(root['native_processes'],3*k+launched,'Exact total proof launches including only attempted failure stages')
    eq(result['native_processes_total'],root['native_processes'],'Failed module total proof count')
    cwd=records[0]['cwd'];ok(cwd.startswith('/home/runner/work/_temp/') and cwd.endswith('/work'),'Failure controlled work directory')
    source_path=cwd+'/'+module.replace('.','/')+'.lean';object_path=source_path[:-5]+'.olean';audit_path=cwd[:-5]+'/'+M+'ImportedAudit.lean'
    compiler='/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean';checker='/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker'
    commands=[[compiler,'-DwarningAsError=true','-j1','-o',object_path,source_path],[checker,'-v',module],[compiler,'-DwarningAsError=true','-j1',audit_path]]
    for j,(stage,record) in enumerate(zip(stages,records)):
        eq(record['stage'],stage,'Failure stage identity '+stage);eq(record['command'],commands[j],'Failure exact command '+stage)
        eq([record['cwd'],record['LEAN_PATH'],record['LEAN_NUM_THREADS']],[cwd,cwd,'1'],'Failure exact environment '+stage)
        eq(record['limits'],{'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200},'Failure unchanged caps '+stage)
        for key,val in [('source_sha256',row['source']['sha256']),('audit_source_sha256',row['audit']['sha256']),
                        ('dependency_reuse_sha256',pins[M+'evidence/dependency-reuse.json']['sha256']),
                        ('log_sha256',pins[M+'evidence/'+stage+'.log']['sha256'])]:eq(record[key],val,'Failure receipt '+key+' '+stage)
        if record['status']=='TIMEOUT':eq(record['exit_code'],124,'Exact timeout exit124 '+stage)
        if record['status']=='PASS':eq(record['exit_code'],0,'Retained prior stage exit0 '+stage)
    if F+'.olean' not in available:
        ok(all('object_sha256' not in x for x in records),'No emitted object is claimed when absent')
    else:
        for record in records:
            if 'object_sha256' in record:eq(record['object_sha256'],pins[F+'.olean']['sha256'],'Failure preserved actual object identity')
    failure={'module_index':k,'module':module,'accepted':False,'native_processes':launched,
      'last_stage':stages[-1],'last_stage_status':records[-1]['status'],'exit_code':records[-1].get('exit_code'),
      'wall_seconds':records[-1]['seconds'],'log_bytes':pins[M+'evidence/'+stages[-1]+'.log']['bytes'],
      'source_location_inferred':False,'object_present':F+'.olean' in available,
      'source':pins[F+'.lean'],'audit':pins[M+'ImportedAudit.lean'],'raw_paths':available,
      'raw_pins':{path:pins[path] for path in available},'records':records,'result':result,
      'actual_diagnostic':text(M+'evidence/'+stages[-1]+'.log'),'checks':checks[start:]}

jobs=local('workflow_jobs_final.json')['jobs']
eq(len(jobs),1,'Single genuine original workflow job')
job=jobs[0]
eq(job['id'],s['job'],'Original job ID')
eq(job['run_id'],s['run'],'Original job belongs to exact run')
eq(job['status'],'completed','Original job completed')
eq(job['conclusion'],run['conclusion'],'Workflow and job outcomes agree')
eq(run['conclusion'],'success' if k==18 else 'failure','Workflow outcome matches actual full or partial publication')
pubsteps=[x for x in job['steps'] if x['name']=='Publish every actual outcome on the isolated branch']
eq(len(pubsteps),1,'Single actual evidence publication step')
eq([pubsteps[0]['status'],pubsteps[0]['conclusion']],['completed','success'],'Actual evidence publisher completed successfully')
publisher=meta['publisher']
eq(publisher['status'],root['status'],'Publisher actual root outcome')
eq(publisher['commit'],carrier,'Publisher exact original carrier')
eq(publisher['path'],report_root,'Publisher exact original report root')
eq(publisher['accepted_modules'],k,'Publisher actual accepted-prefix count')
eq(publisher['accepted_endpoint_count'],sum(len(x['endpoints']) for x in s['modules'][:k]),'Publisher actual accepted endpoint count')
eq(publisher['main_changed'],False,'Evidence publication changed no main branch')
joblog=local('workflow_job_log_response.json')['content'];published=[]
for line in joblog.splitlines():
    start=line.find('{')
    if start<0:continue
    try:entry=json.loads(line[start:])
    except json.JSONDecodeError:continue
    if isinstance(entry,dict) and 'commit' in entry and 'path' in entry:published.append(entry)
eq(published,[publisher],'Exactly one complete original publisher log record')
ok(carrier in joblog,'Complete raw job log retains actual carrier')
ok(report_root in joblog,'Complete raw job log retains actual report root')

for path,p in pins.items():
    if path!='publication-manifest.json':eq(plain(p),P['files'][path],'Final observed raw pin '+path)
summary={'schema':'p196-r91-original-batch-intake-ledger-v1',
 'status':'PASS_INDEPENDENT_ORIGINAL_EVIDENCE_CUSTODY',
 'original_candidate':s['candidate'],'actual_carrier':carrier,'report_root':report_root,
 'run':s['run'],'job':s['job'],'scope':s['scope'],'gate_status':root['status'],
 'accepted_modules':k,'accepted_endpoints':sum(len(x['endpoints']) for x in s['modules'][:k]),
 'native_processes':root['native_processes'],'old_native_processes':0,
 'accepted_module_ledgers':accepted_ledgers,'failure':failure,
 'raw_pins':pins,'observed_original_file_count':len(pins),'controller_review':s['controller_review'],
 'checks_passed':len(checks),'checks':checks,'reviewer_native_executions':0,'reviewer_ref_mutations':0,
 'actual_run_identity':{'run':run['id'],'head':run['head_sha'],'branch':run['head_branch'],'event':run['event'],'attempt':run['run_attempt'],'status':run['status'],'conclusion':run['conclusion'],'job':job['id'],'carrier':carrier,'carrier_tree':commit['tree']['sha'],'parents':[x['sha'] for x in commit['parents']]},
 'p196_status':'UNRESOLVED'}
(D/'original_intake_ledger.json').write_text(json.dumps(summary,ensure_ascii=False,indent=2)+'\n')
for index,ledger in enumerate(accepted_ledgers):
    dest=D/'accepted_modules'/f'{index:02d}.json';dest.parent.mkdir(exist_ok=True)
    dest.write_text(json.dumps(ledger,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'accepted_modules':k,'accepted_endpoints':summary['accepted_endpoints'],'checks':len(checks),
 'raw_files':len(pins),'failure':None if failure is None else {key:failure[key] for key in ['module_index','module','last_stage','last_stage_status','exit_code','wall_seconds','log_bytes','object_present']},
 'ledger':pin((D/'original_intake_ledger.json').read_bytes())},indent=2))


