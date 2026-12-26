"""Pure-data original InletCore R1 binding for the distinct three-target cohort.

No process, network or acceptance mutation occurs in this module. The author-time
input has accepted_inlet=null and is deliberately rejected before any old file copy.
"""
import hashlib
import json
import math
from pathlib import PurePosixPath

INLET = 'P196.Direct196Nongrowth.ElevenFiveFourMirroredInletCore'
FOUNDATION = 'P196.Foundations.LychrelDigitSums'
INLET_SOURCE_SHA = 'db1c5a164ecd1182a227663e01001e26d5844847ba1fc7e149358e6374a58a86'
INLET_AUDIT_SHA = 'd5af7127971f69d87244b6b61e7132461b33e1b812e33a7168c9456b36b6cdd3'
INLET_CONTROL_SHA = 'd3b55d66df8dc57182777186493ebdba59fd3c508b78f347f27d1b9a4b76e7c7'
INLET_DRIVER_SHA = '565660ad3e3da33b700db69a528ccade3af9b5bb7d96aeee54d5c8eb4aa83cd9'
INLET_APPROVAL_SHA = '9b11ca61e0fbaad8a19be541f264e2b3661f2fdc65a2bb6f65bb63d29885c0a2'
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
    require(spec.get('status') == 'READY_WITH_GENUINE_INLET_R1', 'Cohort is not ready')
    bound=spec.get('accepted_inlet')
    require(isinstance(bound,dict), 'Actual accepted InletCore R1 receipt is missing')
    require(bound.get('status') == 'ROOT_ACCEPTED_ORIGINAL_INLET_R1_FULL2', 'InletCore is not accepted')
    require(bound.get('module') == INLET and bound.get('native_reruns') == 0,
            'Exact original InletCore module and zero reruns required')
    require(bound.get('original_imports') == [FOUNDATION]
            and bound.get('original_endpoint_count') == 2
            and bound.get('original_native_processes') == 3,
            'Whole original Foundation-only full2 context is required')
    for key in ('source_candidate','carrier'):
        value=bound.get(key)
        require(isinstance(value,str) and len(value)==40
                and all(c in '0123456789abcdef' for c in value), 'Exact original commit absent')
    require(str(bound.get('workflow_run','')).isdigit(), 'Exact original workflow run absent')
    require(set(bound.get('files',{})) == set(REQUIRED), 'Complete sixteen-file original binding required')
    identity=bound.get('identity',{})
    require(identity.get('source_sha256')==INLET_SOURCE_SHA
            and identity.get('status')=='ACCEPTED_NATIVE_COMPILE_REPLAY_TYPE_AXIOM_AUDIT',
            'Exact repaired InletCore accepted identity differs')
    require(isinstance(identity.get('object_sha256'),str) and len(identity['object_sha256'])==64,
            'Original accepted object identity absent')
    require(bound.get('root_approval',{}).get('decision')=='ACCEPTED_ORIGINAL_FULL2'
            and bound['root_approval'].get('module')==INLET,
            'Root original full2 approval must be explicitly bound')
    return bound

def validate_inlet(spec, material, expected_row, parse_axioms):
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
    require(pin(material['root_acceptance'])['sha256']==INLET_APPROVAL_SHA,
            'Exact published Root acceptance receipt differs')
    approval=json.loads(material['root_acceptance'])
    source, obj, audit=material['source'],material['object'],material['audit']
    require(pin(source)['sha256']==INLET_SOURCE_SHA and len(source)==11180,
            'Original accepted R1 source differs')
    require(pin(obj)['sha256']==bound['identity']['object_sha256']
            and len(obj)==bound['object_bytes'] and len(obj)>0, 'Accepted object differs')
    require(pin(audit)['sha256']==INLET_AUDIT_SHA and len(audit)==3062,
            'Original whole full2 audit differs')
    expected_audit=expected_row['audit_header']+'\n'.join(expected_row['type_examples'])+'\n'+''.join(
        '#print axioms '+n+'\n' for n in expected_row['endpoints'])
    require(audit.decode()==expected_audit, 'Full2 audit intended types differ')
    require(pin(material['prepared_control'])['sha256']==INLET_CONTROL_SHA,
            'Original full prepared control differs')
    control=json.loads(material['prepared_control'])
    require(control['modules']==[expected_row]
            and control['dependencies']=={FOUNDATION:spec['dependencies'][FOUNDATION]}
            and control['dependency_compilations']==control['dependency_replays']==0,
            'Original complete module/import context differs')
    require(control['runtime']==spec['runtime'] and control['toolchain']==spec['toolchain']
            and control['checker_commit']==spec['checker_commit'], 'Original runtime binding differs')
    require(control['files']['mirrored_inlet_core_gate.py']['sha256']==INLET_DRIVER_SHA,
            'Original actual driver differs')
    require(json.loads(material['module_control'])==expected_row, 'Original full module row differs')
    reuse=json.loads(material['dependency_reuse'])
    require(reuse['original_dependencies']==control['dependencies']
            and reuse['accepted_prior_targets']==[]
            and reuse['dependency_compilations']==reuse['dependency_replays']==0,
            'Original whole dependency context differs')
    records=[json.loads(material[x]) for x in ('compile','replay','audit_record')]
    work=PurePosixPath(records[0]['cwd'])
    require(work.is_absolute() and str(work).endswith('/r91-mirrored-inlet-run/work'),
            'Original work path differs')
    src=work/(INLET.replace('.','/')+'.lean'); ob=src.with_suffix('.olean')
    au=work.parent/'modules/00-ElevenFiveFourMirroredInletCore/ImportedAudit.lean'
    commands=[[COMPILER,'-DwarningAsError=true','-j1','-o',str(ob),str(src)],
              [CHECKER,'-v',INLET],[COMPILER,'-DwarningAsError=true','-j1',str(au)]]
    for index,(stage,log) in enumerate(zip(('compile','replay','audit'),('compile_log','replay_log','audit_log'))):
        record=records[index]
        require(record['stage']==stage and record['status']=='PASS' and record['exit_code']==0,
                'An original proof stage did not pass')
        require(record['command']==commands[index] and record['cwd']==str(work)
                and record['LEAN_PATH']==str(work) and record['LEAN_NUM_THREADS']=='1'
                and record['limits']==LIMITS, 'Original command/runtime limits differ')
        require(record['source_sha256']==INLET_SOURCE_SHA
                and record['audit_source_sha256']==INLET_AUDIT_SHA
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
            and result['module']==INLET and result['records']==records,
            'Original full module result differs')
    for key,value in [('source_sha256',INLET_SOURCE_SHA),('audit_sha256',INLET_AUDIT_SHA),
                      ('object_sha256',bound['identity']['object_sha256']),('object_bytes',len(obj)),
                      ('control_sha256',INLET_CONTROL_SHA),('driver_sha256',INLET_DRIVER_SHA),
                      ('native_processes',3),('full_type_examples',2),('dependency_compilations',0),('dependency_replays',0)]:
        require(result[key]==value, 'Original module binding differs: '+key)
    require(result['source_commit']==bound['source_candidate']
            and str(result['workflow_run'])==str(bound['workflow_run'])
            and result['original_source_packet_blob']=='377e30c65a956d64fcc6db3d93454d0e8b3a7d91'
            and result['independent_source_review_blob']=='7f52d3624c9c85e3f84ca5c0182809b433afc97d',
            'Original candidate/run/source-review authority differs')
    require(result['endpoints']==expected_row['endpoints']
            and result['explicit_type_examples']==expected_row['type_examples'], 'Original full2 intended types differ')
    axioms=parse_axioms(material['audit_log'].decode(),expected_row['endpoints'])
    require(result['axioms']==axioms, 'Original full2 axiom receipt differs')
    require(root['status']=='ONE_MODULE_TWO_ENDPOINTS_PASS' and root['native_processes']==3
            and root['dependency_compilations']==root['dependency_replays']==0
            and root['source_commit']==bound['source_candidate']
            and str(root['workflow_run'])==str(bound['workflow_run'])
            and root['endpoints']==expected_row['endpoints'] and len(root['accepted_modules'])==1,
            'Original root result is not the complete full2 pass')
    selected=root['accepted_modules'][0]
    require(all(selected[k]==v for k,v in result.items())
            and selected['result_sha256']==pin(material['module_result'])['sha256']
            and selected['result_path']=='modules/00-ElevenFiveFourMirroredInletCore/result.json',
            'Original selected accepted result differs')
    runtime=json.loads(material['runtime_receipt'])
    require(runtime['status']=='EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH'
            and runtime['artifact_id']==17786433755
            and runtime['manifest_sha256']==spec['runtime']['manifest_sha256']
            and runtime['export_receipt_sha256']==spec['runtime']['export_receipt_sha256']
            and runtime['native_processes_launched']==runtime['runtime_builds']==runtime['p196_compilations']==runtime['p196_replays']==0,
            'Original exact runtime provenance differs')
    entry=approval['entry']; root_binding=approval['root_binding']
    require(approval['schema']=='p196-r129-original-native-acceptance-v1'
            and approval['group']=='five_four_mirrored_inlet_core2'
            and approval['owned_groups_after']==approval['owned_groups_before']+1
            and entry['status']=='ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL_TYPE_AXIOM_AUDIT'
            and entry['module']==INLET and entry['proof_reruns']==0,
            'Published Root decision is not this original full2 acceptance')
    require(entry['source_owner_commit']==bound['source_candidate']
            and str(entry['run'])==str(bound['workflow_run'])
            and entry['source_sha256']==INLET_SOURCE_SHA
            and entry['audit_sha256']==INLET_AUDIT_SHA
            and entry['object_sha256']==bound['identity']['object_sha256']
            and entry['object_bytes']==len(obj),
            'Published Root decision source/run/object binding differs')
    require(entry['endpoints']==expected_row['endpoints']
            and entry['full_types']==expected_row['type_examples']
            and entry['records']==records and entry['axioms']==axioms,
            'Published Root decision full types/stages/axioms differ')
    accepted=entry['accepted_import']
    require(accepted['module']==INLET and accepted['imports']==[FOUNDATION]
            and bound['original_accepted_import']==accepted
            and all(accepted[k]==pin(v) for k,v in (
                ('source',source),('object',obj),('audit',audit),('result',material['module_result']))),
            'Published Root exact original import descriptor differs')
    require(root_binding['status']=='PASS_EXACT_ORIGINAL_NATIVE_AND_FULL2_BINDINGS'
            and root_binding['module']==INLET
            and root_binding['source_commit']==bound['source_candidate']
            and str(root_binding['workflow_run'])==str(bound['workflow_run'])
            and root_binding['records']==records and root_binding['axioms']==axioms
            and root_binding['endpoints']==expected_row['endpoints'],
            'Published Root independent original bindings differ')
    return {'status':'EXACT_ORIGINAL_INLET_R1_FULL2_VALIDATED_COPY_ONLY',
            'module':INLET,'identity':bound['identity'],'source_candidate':bound['source_candidate'],
            'workflow_run':str(bound['workflow_run']),'original_files':{k:pin(v) for k,v in material.items()},
            'native_processes':0,'dependency_compilations':0,'dependency_replays':0}
