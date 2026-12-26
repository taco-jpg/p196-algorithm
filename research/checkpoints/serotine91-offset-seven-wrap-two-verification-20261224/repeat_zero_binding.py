"""Pure-data validation and copy-only restoration of accepted RepeatZero.

The selected object is original index 3 of the accepted five-module run. Its
complete original Foundation context and three accepted-prefix identities remain
bound; only Foundation and RepeatZero are restored into the new native job.
No process, network or acceptance mutation occurs in this module.
"""
import hashlib
import json
import math
from pathlib import PurePosixPath

REPEAT_ZERO = 'P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero'
FOUNDATION = 'P196.Foundations.LychrelDigitSums'
REPEAT_ZERO_SOURCE_SHA = 'a70374f4cdeb3b224a1569ebf39c87d82b6271201f4790b6537e1235cddb38db'
REPEAT_ZERO_AUDIT_SHA = 'bfe57b09863d78e8a07220baa874559c647123ea46c2a3bc80ec29d6dafa38da'
REPEAT_ZERO_CONTROL_SHA = '69d2e80a75d46cf79677ac19f3bc2b7fdbd7fa9d7155557aa049db47d9c7a06f'
REPEAT_ZERO_DRIVER_SHA = '4e94a5203b01edbeab698e7280cb6be75c7ad77452f0a68f54378099704c61cd'
REPEAT_ZERO_APPROVAL_SHA = '7e772cfe7bac7a61f6f8d1e8fb9c06ac81e66dbe4b11fe9e28d1294498cbf8f2'
ORIGINAL_MODULES = ["P196.Direct196Nongrowth.ElevenFiveFourMirroredUpperSixteen","P196.Direct196Nongrowth.ElevenFiveFourMirroredTwelveExclusion","P196.Direct196Nongrowth.ElevenFiveFourMirroredFourteenAdvance","P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero","P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenAdvance"]
ORIGINAL_COUNTS = [1, 1, 2, 2, 2]
ORIGINAL_INDEX = 3
ORIGINAL_GROUP = 'five_four_five_repeat_zero2'
REQUIRED = ('source','object','audit','module_result','root_result','module_control',
            'prepared_control','dependency_reuse','compile','compile_log','replay',
            'replay_log','audit_record','audit_log','runtime_receipt','root_acceptance')
LIMITS = {'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200}
COMPILER = '/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean'
CHECKER = '/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker'

def require(ok, message):
    if not ok: raise ValueError(message)

def pin(raw):
    return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}

def require_ready(spec):
    require(spec.get('status') == 'READY_WITH_GENUINE_REPEAT_ZERO_FULL2', 'Cohort is not ready')
    bound=spec.get('accepted_repeat_zero')
    require(isinstance(bound,dict), 'Actual accepted RepeatZero receipt is missing')
    require(bound.get('status') == 'ROOT_ACCEPTED_ORIGINAL_REPEAT_ZERO_FULL2', 'RepeatZero is not accepted')
    require(bound.get('module') == REPEAT_ZERO and bound.get('native_reruns') == 0,
            'Exact original RepeatZero module and zero reruns required')
    require(bound.get('original_imports') == [FOUNDATION]
            and bound.get('original_endpoint_count') == 2
            and bound.get('original_native_processes') == 3,
            'Whole original Foundation-only full2 context is required')
    require(bound.get('source_candidate')=='4745e0a6c18319c934634f1482749f4b6c4d6b89'
            and bound.get('carrier')=='b58f695bf45521ae0d488f3d48eeaf3f8440b993'
            and str(bound.get('workflow_run'))=='51901177548'
            and bound.get('original_job')==160464767267 and bound.get('original_attempt')==1,
            'Exact accepted original run and custody carrier required')
    require(bound.get('original_batch_index')==3 and bound.get('original_batch_modules')==ORIGINAL_MODULES
            and bound.get('original_endpoint_counts')==ORIGINAL_COUNTS
            and bound.get('original_batch_native_processes')==15
            and len(bound.get('original_accepted_prefix',[]))==3,
            'Complete original five-module context and selected prefix required')
    for key in ('source_candidate','carrier'):
        value=bound.get(key)
        require(isinstance(value,str) and len(value)==40
                and all(c in '0123456789abcdef' for c in value), 'Exact original commit absent')
    require(str(bound.get('workflow_run','')).isdigit(), 'Exact original workflow run absent')
    require(set(bound.get('files',{})) == set(REQUIRED), 'Complete sixteen-file original binding required')
    identity=bound.get('identity',{})
    require(identity.get('source_sha256')==REPEAT_ZERO_SOURCE_SHA
            and identity.get('status')=='ACCEPTED_NATIVE_COMPILE_REPLAY_TYPE_AXIOM_AUDIT',
            'Exact accepted RepeatZero accepted identity differs')
    require(isinstance(identity.get('object_sha256'),str) and len(identity['object_sha256'])==64,
            'Original accepted object identity absent')
    require(bound.get('root_approval',{}).get('decision')=='ACCEPTED_ORIGINAL_FULL2'
            and bound['root_approval'].get('module')==REPEAT_ZERO,
            'Root original full2 approval must be explicitly bound')
    return bound

def validate_repeat_zero(spec, material, expected_row, parse_axioms):
    bound=require_ready(spec)
    require(set(material)==set(REQUIRED), 'Original raw member set differs')
    for role,raw in material.items():
        descriptor=bound['files'][role]
        require(pin(raw)=={k:descriptor[k] for k in ('bytes','sha256','git_blob')},
                'Original immutable bytes differ: '+role)
        path=PurePosixPath(descriptor['path'])
        require(not path.is_absolute() and '..' not in path.parts and path.as_posix()==descriptor['path'],
                'Unsafe original provenance path')
        if role!='root_acceptance':
            require(descriptor['commit']==bound['carrier'], 'Mixed original custody carriers')
    require(bound['root_approval']['artifact']==bound['files']['root_acceptance'],
            'Root approval artifact binding differs')
    require(pin(material['root_acceptance'])['sha256']==REPEAT_ZERO_APPROVAL_SHA,
            'Exact published Root acceptance receipt differs')
    approval=json.loads(material['root_acceptance'])
    source, obj, audit=material['source'],material['object'],material['audit']
    require(pin(source)['sha256']==REPEAT_ZERO_SOURCE_SHA and len(source)==10983,
            'Original accepted RepeatZero source differs')
    require(pin(obj)['sha256']==bound['identity']['object_sha256']
            and len(obj)==bound['object_bytes'] and len(obj)>0, 'Accepted object differs')
    require(pin(audit)['sha256']==REPEAT_ZERO_AUDIT_SHA and len(audit)==3039,
            'Original whole full2 audit differs')
    expected_audit=expected_row['audit_header']+'\n'.join(expected_row['type_examples'])+'\n'+''.join(
        '#print axioms '+n+'\n' for n in expected_row['endpoints'])
    require(audit.decode()==expected_audit, 'Full2 audit intended types differ')
    require(pin(material['prepared_control'])['sha256']==REPEAT_ZERO_CONTROL_SHA,
            'Original full prepared control differs')
    control=json.loads(material['prepared_control'])
    require([r['module'] for r in control['modules']]==ORIGINAL_MODULES
            and [len(r['endpoints']) for r in control['modules']]==ORIGINAL_COUNTS
            and control['modules'][ORIGINAL_INDEX]==expected_row
            and control['dependencies']=={FOUNDATION:spec['dependencies'][FOUNDATION]}
            and control['dependency_compilations']==control['dependency_replays']==0,
            'Original complete module/import context differs')
    require(control['runtime']==spec['runtime'] and control['toolchain']==spec['toolchain']
            and control['checker_commit']==spec['checker_commit'], 'Original runtime binding differs')
    require(control['files']['mirrored_generic_five_gate.py']['sha256']==REPEAT_ZERO_DRIVER_SHA,
            'Original actual driver differs')
    require(json.loads(material['module_control'])==expected_row, 'Original full module row differs')
    reuse=json.loads(material['dependency_reuse'])
    require(reuse['original_dependencies']==control['dependencies']
            and reuse['accepted_prior_targets']==bound['original_accepted_prefix']
            and len(reuse['accepted_prior_targets'])==3
            and reuse['dependency_compilations']==reuse['dependency_replays']==0,
            'Original whole dependency context differs')
    records=[json.loads(material[x]) for x in ('compile','replay','audit_record')]
    work=PurePosixPath(records[0]['cwd'])
    require(work.is_absolute() and str(work).endswith('/r91-mirrored-generic-five-run/work'),
            'Original work path differs')
    src=work/(REPEAT_ZERO.replace('.','/')+'.lean'); ob=src.with_suffix('.olean')
    au=work.parent/'modules/03-ElevenFiveFourFiveRepeatZero/ImportedAudit.lean'
    commands=[[COMPILER,'-DwarningAsError=true','-j1','-o',str(ob),str(src)],
              [CHECKER,'-v',REPEAT_ZERO],[COMPILER,'-DwarningAsError=true','-j1',str(au)]]
    for index,(stage,log) in enumerate(zip(('compile','replay','audit'),('compile_log','replay_log','audit_log'))):
        record=records[index]
        require(record['stage']==stage and record['status']=='PASS' and record['exit_code']==0,
                'An original proof stage did not pass')
        require(record['command']==commands[index] and record['cwd']==str(work)
                and record['LEAN_PATH']==str(work) and record['LEAN_NUM_THREADS']=='1'
                and record['limits']==LIMITS, 'Original command/runtime limits differ')
        require(record['source_sha256']==REPEAT_ZERO_SOURCE_SHA
                and record['audit_source_sha256']==REPEAT_ZERO_AUDIT_SHA
                and record['object_sha256']==bound['identity']['object_sha256']
                and record['object_bytes']==len(obj), 'Original source/audit/object binding differs')
        require(record['log_sha256']==pin(material[log])['sha256']
                and record['dependency_reuse_sha256']==pin(material['dependency_reuse'])['sha256'],
                'Original raw log or dependency receipt differs')
        require(isinstance(record['seconds'],(float,int)) and math.isfinite(record['seconds'])
                and record['seconds']>=0, 'Invalid original duration')
        if stage=='compile': require('input_object_sha256' not in record, 'Original compile reused an existing target')
        else: require(record['input_object_sha256']==record['object_sha256'], 'Original same-object replay/audit differs')
    result=json.loads(material['module_result']); root=json.loads(material['root_result'])
    require(result['status']=='STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS'
            and result['module']==REPEAT_ZERO and result['records']==records,
            'Original full module result differs')
    for key,value in [('source_sha256',REPEAT_ZERO_SOURCE_SHA),('audit_sha256',REPEAT_ZERO_AUDIT_SHA),
                      ('object_sha256',bound['identity']['object_sha256']),('object_bytes',len(obj)),
                      ('control_sha256',REPEAT_ZERO_CONTROL_SHA),('driver_sha256',REPEAT_ZERO_DRIVER_SHA),
                      ('native_processes',3),('full_type_examples',2),('dependency_compilations',0),('dependency_replays',0)]:
        require(result[key]==value, 'Original module binding differs: '+key)
    require(result['source_commit']==bound['source_candidate']
            and str(result['workflow_run'])==str(bound['workflow_run'])
            and result['original_source_packet_blob']=='07c30409b9e0c658643645cca7d9a8386204ba0a'
            and result['independent_source_review_blob']=='7b7cf96b0ccc96171cdf96831d0c1d976e5faabc',
            'Original candidate/run/source-review authority differs')
    require(result['endpoints']==expected_row['endpoints']
            and result['explicit_type_examples']==expected_row['type_examples'], 'Original full2 intended types differ')
    axioms=parse_axioms(material['audit_log'].decode(),expected_row['endpoints'])
    require(result['axioms']==axioms, 'Original full2 axiom receipt differs')
    require(root['status']=='FIVE_MODULES_EIGHT_ENDPOINTS_PASS' and root['native_processes']==15
            and root['dependency_compilations']==root['dependency_replays']==0
            and root['source_commit']==bound['source_candidate']
            and str(root['workflow_run'])==str(bound['workflow_run'])
            and root['endpoints']==[e for row in control['modules'] for e in row['endpoints']]
            and len(root['endpoints'])==8 and len(root['accepted_modules'])==5,
            'Original root result is not the complete full2 pass')
    selected=root['accepted_modules'][ORIGINAL_INDEX]
    require(all(selected[k]==v for k,v in result.items())
            and selected['result_sha256']==pin(material['module_result'])['sha256']
            and selected['result_path']=='modules/03-ElevenFiveFourFiveRepeatZero/result.json',
            'Original selected accepted result differs')
    runtime=json.loads(material['runtime_receipt'])
    require(runtime['status']=='EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH'
            and runtime['artifact_id']==17786433755
            and runtime['manifest_sha256']==spec['runtime']['manifest_sha256']
            and runtime['export_receipt_sha256']==spec['runtime']['export_receipt_sha256']
            and runtime['native_processes_launched']==runtime['runtime_builds']==runtime['p196_compilations']==runtime['p196_replays']==0,
            'Original exact runtime provenance differs')
    require(approval['schema']=='p196-r129-generic-five-root-original-acceptance-v1'
            and approval['status']=='PASS_EXACT_ORIGINAL_FULL5_EIGHT_ENDPOINTS'
            and approval['owned_groups_after']==approval['owned_groups_before']+5
            and approval['source_candidate']==bound['source_candidate']
            and str(approval['workflow_run'])==str(bound['workflow_run'])
            and approval['job']==bound['original_job'] and approval['attempt']==1
            and approval['original_custody_commit']==bound['carrier']
            and approval['native_processes_executed_by_review']==approval['proof_reruns']==0,
            'Published Root decision is not this exact original full-five acceptance')
    accepted=approval['accepted']
    entries=sorted(accepted.values(),key=lambda entry:entry['original_index'])
    require(len(entries)==5 and [entry['module'] for entry in entries]==ORIGINAL_MODULES
            and [entry['original_index'] for entry in entries]==list(range(5)),
            'Published original acceptance order differs')
    for index,(entry,row,item) in enumerate(zip(entries,control['modules'],root['accepted_modules'])):
        require(entry['status']=='ACCEPTED_ORIGINAL_COMPILE_REPLAY_FULL_TYPE_AUDIT'
                and entry['module']==row['module'] and entry['source_candidate']==bound['source_candidate']
                and str(entry['run'])==str(bound['workflow_run']) and entry['job']==bound['original_job']
                and entry['attempt']==1 and entry['native_reruns']==entry['proof_reruns']==0,
                'Published original module decision differs')
        require(entry['source']['bytes']==row['source_bytes']
                and entry['source']['sha256']==row['source_sha256']
                and entry['audit']['bytes']==row['audit_bytes']
                and entry['audit']['sha256']==row['audit_sha256']
                and entry['full_types']==row['type_examples'] and entry['endpoints']==row['endpoints']
                and entry['imports']==row['imports'], 'Published full source/type metadata differs')
        require(item['status']=='STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS'
                and item['module']==entry['module'] and item['source_sha256']==entry['source']['sha256']
                and item['audit_sha256']==entry['audit']['sha256']
                and item['object_sha256']==entry['object']['sha256']
                and item['object_bytes']==entry['object']['bytes']
                and item['result_sha256']==entry['result']['sha256']
                and item['records']==entry['records'] and item['axioms']==entry['axioms']
                and item['endpoints']==entry['endpoints'] and item['explicit_type_examples']==entry['full_types']
                and item['control_sha256']==REPEAT_ZERO_CONTROL_SHA
                and item['driver_sha256']==REPEAT_ZERO_DRIVER_SHA
                and item['native_processes']==3 and item['dependency_compilations']==item['dependency_replays']==0
                and item['source_commit']==bound['source_candidate']
                and str(item['workflow_run'])==str(bound['workflow_run'])
                and item['result_path']=='modules/%02d-' % index+row['module'].split('.')[-1]+'/result.json',
                'Whole original accepted-prefix/result binding differs')
        expected_prefix=[{'module':prior['module'],'source_sha256':prior['source']['sha256'],
                          'object_sha256':prior['object']['sha256'],'result_sha256':prior['result']['sha256']}
                         for prior in entries[:index]]
        require(entry['prior_accepted_original_targets']==expected_prefix,
                'Published original module prefix differs')
    entry=accepted[ORIGINAL_GROUP]
    require(entry is entries[ORIGINAL_INDEX] and entry==bound['original_accepted_import']
            and entry['imports']==[FOUNDATION]
            and entry['prior_accepted_original_targets']==reuse['accepted_prior_targets']
            and entry['original_dependency_reuse']==pin(material['dependency_reuse'])
            and entry['records']==records and entry['axioms']==axioms,
            'Selected original full2 context or independent acceptance differs')
    for key,raw in (('source',source),('object',obj),('audit',audit),('result',material['module_result'])):
        require(entry[key]==pin(raw),'Selected Root original byte identity differs: '+key)
    return {'status':'EXACT_ORIGINAL_REPEAT_ZERO_FULL2_BATCH_CONTEXT_VALIDATED_COPY_ONLY',
            'module':REPEAT_ZERO,'identity':bound['identity'],'source_candidate':bound['source_candidate'],
            'workflow_run':str(bound['workflow_run']),'original_batch_index':ORIGINAL_INDEX,
            'original_batch_modules':ORIGINAL_MODULES,'original_endpoint_counts':ORIGINAL_COUNTS,
            'original_accepted_prefix':bound['original_accepted_prefix'],
            'restored_modules':[FOUNDATION,REPEAT_ZERO],
            'original_files':{k:pin(v) for k,v in material.items()},
            'native_processes':0,'dependency_compilations':0,'dependency_replays':0}
