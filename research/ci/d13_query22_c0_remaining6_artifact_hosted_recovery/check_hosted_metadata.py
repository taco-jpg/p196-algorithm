from pathlib import Path
import ast, hashlib, json, os, re, subprocess, tempfile
import yaml

B=Path(__file__).resolve().parent
checks=[]
def check(label,ok):
    checks.append({'check':label,'pass':bool(ok)})
    if not ok:raise AssertionError(label)
def identity(raw):
    return {'blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),
            'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw)}
def pin_ok(label,p):
    raw=(B/p['path']).read_bytes()
    for key,val in identity(raw).items():check(label+' '+key,p[key]==val)
    return raw
def source_blocks(text):
    return {n.name:ast.get_source_segment(text,n) for n in ast.parse(text).body
            if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
runtime=json.loads((B/'RUNTIME_INDEX.json').read_bytes())
plan=json.loads(pin_ok('runtime plan',runtime['plan']))
source=pin_ok('runtime transport',runtime['transport']).decode()
publisher=pin_ok('runtime publisher',runtime['publisher']).decode()
workflow=pin_ok('runtime workflow',runtime['workflow']).decode()
inputs=json.loads(pin_ok('runtime inputs',runtime['inputs']))
for name in ['TRANSPORT_DONOR_DELTA.json','TRANSPORT_LOCAL_DELTA.json','PUBLISHER_DELTA.json','WORKFLOW_DELTA.json','PLAN_DONOR_DELTA.json']:
    d=json.loads((B/name).read_bytes())
    before={'TRANSPORT_DONOR_DELTA.json':'DONOR_TRANSPORT.py','TRANSPORT_LOCAL_DELTA.json':'LOCAL_SOURCE01_TRANSPORT.py',
            'PUBLISHER_DELTA.json':'DONOR_PUBLISHER.py','WORKFLOW_DELTA.json':'DONOR_WORKFLOW.yml','PLAN_DONOR_DELTA.json':'DONOR_PLAN.json'}[name]
    after={'TRANSPORT_DONOR_DELTA.json':'recover_objects.py','TRANSPORT_LOCAL_DELTA.json':'recover_objects.py',
           'PUBLISHER_DELTA.json':'publish_recovery.py','WORKFLOW_DELTA.json':'workflow.yml','PLAN_DONOR_DELTA.json':'PLAN.json'}[name]
    old=(B/before).read_text(); new=(B/after).read_text(); current=old
    check(name+' baseline identity',identity(old.encode())==d['before'])
    check(name+' derivative identity',identity(new.encode())==d['after'])
    for i,e in enumerate(d['edits']):
        at=e['offset'];check(name+' forward '+str(i),current[at:at+len(e['before'])]==e['before'])
        current=current[:at]+e['after']+current[at+len(e['before']):]
    check(name+' full forward',current==new)
    for i,e in enumerate(reversed(d['edits'])):
        at=e['offset'];check(name+' inverse '+str(i),current[at:at+len(e['after'])]==e['after'])
        current=current[:at]+e['before']+current[at+len(e['after']):]
    check(name+' full inverse',current==old)
old=source_blocks((B/'DONOR_TRANSPORT.py').read_text());local=source_blocks((B/'LOCAL_SOURCE01_TRANSPORT.py').read_text());new=source_blocks(source)
reuse=json.loads((B/'FUNCTION_REUSE.json').read_bytes())
for n in reuse['unchanged_hosted_donor_functions']:check('literal hosted donor '+n,new[n]==old[n])
for n in reuse['unchanged_local_source01_functions']:check('literal reviewed local '+n,new[n]==local[n])
tree=ast.parse(source)
constants={n.targets[0].id:ast.literal_eval(n.value) for n in tree.body if isinstance(n,ast.Assign)
           and isinstance(n.targets[0],ast.Name) and isinstance(n.value,(ast.Constant,ast.List,ast.Tuple,ast.Dict))}
for key,pkey in [('BRANCH','branch'),('OUTPUT','runner_output_name'),('REPORT_PREFIX','report_prefix'),('OPERATION','operation_id'),('GUARD','guard_label')]:
    check('exact source/plan '+key,constants[key]==plan[pkey])
for key,expected in [('ARTIFACT_ID',17985250800),('ARTIFACT_BYTES',151273878),('ARTIFACT_SHA256','c1278b9bbef2b25ea98d5e037a2638ec5d547bde9950b69412c58efe1f8704cd'),('MAX_OBJECT_BYTES',33554432),('MAX_SELECTED_BYTES',201326592),('MAX_DIRECTORY_ENTRIES',20000)]:
    check('fixed constant '+key,constants[key]==expected)
check('fresh guard distinct',plan['guard_label']!=plan['prior_local_guard'] and plan['prior_local_guard']=='query22_c0_remaining6_original_archive_recovery01')
check('plan inactive',plan['guard_consumed'] is False and plan['candidate'] is None and plan['accepted_context'] is None)
check('original receipt sole parent',plan['parent']==plan['original']['receipt']=='555cfb010bfc582ca10b9608c75ee35d01a059d5')
check('original proof count six',plan['original']['native_targets_passed']==6 and plan['original']['endpoint_audits_passed']==15)
check('original publication failure',plan['original']['publication_exit_code']==1 and plan['original']['publication_manifest_exists'] is False)
for i,p in enumerate(inputs['metadata_files']):pin_ok('saved metadata '+str(i),p)
check('all105 saved metadata inputs retained',len(inputs['metadata_files'])==105)
for key in ['local_failure_handoff','local_failure_state06','native_metadata_qualification','publication_api']:pin_ok('plan '+key,plan[key])
prior=json.loads((B/plan['local_failure_handoff']['path']).read_bytes())
check('local spent counters preserved',prior['transport_counts']=={'provider':1,'materialization':1,'extraction':0,'selected_member_opens':0})
check('local empty retained ZIP',prior['retained_zip']['bytes']==0 and prior['retained_zip']['verified'] is False)
check('six exact target order',len(inputs['selected_objects'])==6 and [x['index'] for x in inputs['selected_objects']]==list(range(6)))
master=json.loads((B/inputs['master']['path']).read_bytes())
check('full original six completion order',master['completed_targets']==master['target_order']==[x['module'] for x in inputs['selected_objects']])
for i,item in enumerate(inputs['selected_objects']):
    check('original member '+str(i),item['archive_member']=='payload/lib/'+item['module'].replace('.','/')+'.olean')
    check('object identity '+str(i),item['object_sha256']==master['targets'][item['module']]['object_sha256'])
    check('source identity '+str(i),item['source']['sha256']==master['targets'][item['module']]['source_sha256'])
check('all6 names validated before opening any body',new['main'].index('members = selected_members') < new['main'].index('recover_member('))
check('download guard before request',new['download_once'].index("atomic_json(report / 'DOWNLOAD_ENTERED.json'") < new['download_once'].index('opener.open('))
check('member guard before sole open',new['recover_member'].index("atomic_json(report / ('MEMBER_'") < new['recover_member'].index('archive.open('))
check('one archive open site',source.count('archive.open(info,')==1)
check('no broad extraction API',not any(x in source for x in ('extractall(','.extract(','download-artifact')))
check('no subprocess in transport','subprocess' not in source and 'os.system(' not in source)
check('non-main publication module name',"'remaining6_exact_caller_publication_api'" in source and "api.main(" not in source)
check('old local materializer excluded','def materialize(' not in source and 'download_url' not in source)
check('archive downloaded once in main',new['main'].count('download_once(')==1)
check('original publication exit1 retained in manifest',"'original_publication_exit_code': 1" in new['main'])
api=source_blocks((B/'controls/exact_caller_publication_api.py').read_text())
base_api=source_blocks((B/'controls/ORIGINAL_PUBLICATION_HELPER.py').read_text())
for n in base_api:
    if n!='Inputs':check('unchanged original publication declaration '+n,api[n]==base_api[n])
check('exact caller-only source API pin',identity((B/'controls/exact_caller_publication_api.py').read_bytes())=={'blob':'e952c067388db31524919a4e753614cddd1cf383','sha256':'b8ede8e7cc58423a3efa6fffe8e6828bc542ef161bd4da7a64076b2705af954d','bytes':19900})
workflow_data=yaml.load(workflow,Loader=yaml.BaseLoader)
check('sole push event',set(workflow_data['on'])=={'push'})
check('exact single branch selector',workflow_data['on']['push']['branches']==[plan['branch']])
check('report push excluded by paths',workflow_data['on']['push']['paths']==[runtime['config']['package']+'/**',runtime['config']['workflow']])
check('single recover job',set(workflow_data['jobs'])=={'recover'})
job=workflow_data['jobs']['recover']
check('workflow timeout15 unchanged',job['timeout-minutes']=='15')
check('workflow plan pin exact',job['env']['PLAN_SHA256']==runtime['plan']['sha256'])
check('workflow branch exact',job['env']['EXPECTED_BRANCH']==plan['branch'])
check('contents write actions read',workflow_data['permissions']=={'contents':'write','actions':'read'})
check('concurrency no cancellation',workflow_data['concurrency']['cancel-in-progress']=='false')
check('no dependency/toolchain installation',not any('elan' in str(step) or 'lake build' in str(step) for step in job['steps']))
shell_count=0
for i,step in enumerate(job['steps']):
    if 'run' in step:
        shell_count+=1
        with tempfile.NamedTemporaryFile(mode='w',suffix='.sh') as script:
            script.write(step['run']);script.flush()
            result=subprocess.run(['bash','-n',script.name],capture_output=True,text=True)
            check('shell parse '+str(i),result.returncode==0)
        if "python3 -I - <<'PY'" in step['run']:
            inline=step['run'].split("python3 -I - <<'PY'\n",1)[1].rsplit('\nPY',1)[0]
            it=ast.parse(inline);check('embedded Python AST',True)
            frozen=next(ast.literal_eval(n.value) for n in it.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='checks' for t in n.targets))
            for path,p in frozen.items():
                relative=path.removeprefix(runtime['config']['package']+'/');raw=(B/relative).read_bytes()
                check('workflow preflight '+relative,hashlib.sha256(raw).hexdigest()==p['sha256'] and len(raw)==p['bytes'])
            check('package-relative INPUTS are joined to root',"path=root/pin['path']" in inline)
uploads=[step for step in job['steps'] if step.get('uses')=='actions/upload-artifact@v4']
check('two separate uploads',len(uploads)==2)
archive=next(step for step in uploads if 'compression-level' in step['with'])
check('archive retention compression0',archive['with']['compression-level']=='0')
check('archive retained without broad member extraction','private/original.zip' in archive['with']['path'] and 'ARCHIVE_RETENTION.json' in archive['with']['path'])
check('original ZIP excluded from carrier report upload',all('private/original.zip' not in step['with']['path'] for step in uploads if step is not archive))
for text,label in [(source,'transport'),(publisher,'publisher'),((B/'controls/exact_caller_publication_api.py').read_text(),'API')]:ast.parse(text);check(label+' AST-only parse',True)
findings=[
 'This is a separately prepared hosted acquisition. Both spent local slots and the complete first response remain historical; no local retry or guard reactivation occurs.',
 'Ten donor functions remain literal, including the single HTTP request/redirect control and credential stripping. Seven reviewed local functions remain literal, including six-name validation, member recovery and original metadata/new_target API.',
 'The six source/object identities derive only from saved strict/replay/audit records. Native pass is not accepted-byte custody and no context is advanced.',
 'All105 saved metadata inputs, the exact caller-only allowance and original Inputs/new_target bodies are retained. Default metadata8MiB and object32MiB limits do not change.',
 'The dedicated workflow has one exact branch/path selector, one15-minute job, no toolchain installation and no Lean invocation. All proof/solver/ref APIs are absent from the transport.',
 'A whole or partial original ZIP is retained in a separate compression0 artifact, together with actual verification/failure states. No inherited ZIP member body is opened.',
 'The publisher is a literal donor derivative restricted to the new report prefix. Its bounded retries affect fresh report metadata only.',
 'The first metadata builder stopped on three omitted documentary input aliases. Those already saved bytes were copied exactly; the builder resumed by comparing existing outputs, without any transport body or source correction.'
]
report={'schema':'p196.remaining6.hosted-recovery-author-checks.v1','status':'PASS_SOURCE_METADATA_ONLY_ACQUISITION_UNAUTHORIZED',
        'checks':checks,'check_count':len(checks),'failed':0,'findings':findings,'finding_count':len(findings),
        'syntax':{'python_asts':3,'workflow_yaml':1,'shell_blocks':shell_count,'embedded_python_asts':1},
        'runtime':identity((B/'RUNTIME_INDEX.json').read_bytes()),
        'operations':{'transport_invocations':0,'archive_downloads':0,'member_opens':0,'API_new_target_calls':0,'proof_calls':0,'ref_actions':0}}
raw=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
with (B/'AUTHOR_REVIEW.json').open('xb') as f:f.write(raw);f.flush();os.fsync(f.fileno())
print(json.dumps({'status':report['status'],'checks':len(checks),'findings':len(findings),'report':identity(raw),'syntax':report['syntax']}))
