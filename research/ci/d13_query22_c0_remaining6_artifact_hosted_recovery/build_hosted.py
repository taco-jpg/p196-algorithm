from pathlib import Path
import ast, difflib, hashlib, json, os

B=Path(__file__).resolve().parent
PACKAGE='research/ci/d13_query22_c0_remaining6_artifact_hosted_recovery'
SLUG='d13-query22-c0-remaining6-artifact-hosted-recovery'
BRANCH='research/'+SLUG+'-ci'
GUARD='query22_c0_remaining6_original_archive_hosted_recovery01'
OPERATION='remaining6-52130021205-exact-six-originals-hosted01'
PARENT='555cfb010bfc582ca10b9608c75ee35d01a059d5'
PARENT_TREE='1e174fb416bc8fe2c36e2c0e53ee229a99ad46f6'
def ident(raw):
    return {'blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),
            'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw)}
def write(name,value):
    raw=value.encode() if isinstance(value,str) else (json.dumps(value,sort_keys=True,indent=2)+'\n').encode()
    p=B/name;p.parent.mkdir(parents=True,exist_ok=True)
    if p.exists():
        assert p.read_bytes()==raw, 'Existing prepared metadata differs: '+name
    else:
        with p.open('xb') as f:f.write(raw);f.flush();os.fsync(f.fileno())
    return {'path':name,**ident(raw)}
def pin(name):return {'path':name,**ident((B/name).read_bytes())}
def blocks(text):
    return {n.name:ast.get_source_segment(text,n) for n in ast.parse(text).body
            if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def delta(before,after):
    edits=[];offset=0; current=before
    left=before.splitlines(keepends=True);right=after.splitlines(keepends=True)
    shift=0
    for tag,a,b,c,d in difflib.SequenceMatcher(a=left,b=right,autojunk=False).get_opcodes():
        if tag=='equal':continue
        at=sum(len(x) for x in left[:a])+shift
        old=''.join(left[a:b]);new=''.join(right[c:d])
        assert current[at:at+len(old)]==old
        current=current[:at]+new+current[at+len(old):]
        edits.append({'offset':at,'before':old,'after':new})
        shift+=len(new)-len(old)
    assert current==after
    for e in reversed(edits):
        at=e['offset'];assert current[at:at+len(e['after'])]==e['after']
        current=current[:at]+e['before']+current[at+len(e['after']):]
    assert current==before
    return {'before':ident(before.encode()),'after':ident(after.encode()),'edits':edits,'forward_exact':True,'inverse_exact':True}

donor=(B/'DONOR_TRANSPORT.py').read_text()
local=(B/'LOCAL_SOURCE01_TRANSPORT.py').read_text()
D,L=blocks(donor),blocks(local)
read=L['read_controls']
read=read[:read.index("    auth, auth_sha = private_document")]
read=read.replace('def read_controls(args):','def read_controls(plan_sha):').replace('args.plan_sha256','plan_sha')
read=read.replace("plan['mode'] == 'LOCAL_TRANSPORT_ONLY'","plan['mode'] == 'HOSTED_TRANSPORT_ONLY'")
read=read.replace("plan['local_output'] == str(OUTPUT) and plan['original_layout'] == str(ORIGINAL_LAYOUT)",
                  "plan['branch'] == BRANCH and plan['runner_output_name'] == OUTPUT and\n         plan['report_prefix'] == REPORT_PREFIX and plan['original_layout'] == str(ORIGINAL_LAYOUT)")
read=read.replace("'Local output scope mismatch'","'Hosted output scope mismatch'")
read+='''    prior = json.loads(exact_pin(verify_text_pin(plan['local_failure_handoff']), plan['local_failure_handoff']))
    need(prior['status'] == 'PROVIDER_RETURNED_CACHE_MATERIALIZATION_FAILED_NO_RETRY_BYTES_PENDING'
         and prior['transport_counts'] == {'provider': 1, 'materialization': 1, 'extraction': 0, 'selected_member_opens': 0}
         and prior['original_counts'] == {'log': 1, 'carrier': 0, 'decode': 0}
         and prior['accepted_byte_targets'] == 0, 'Closed local attempt qualification differs')
    need(plan['prior_local_guard'] == 'query22_c0_remaining6_original_archive_recovery01'
         and plan['prior_local_guard'] != GUARD and plan['guard_consumed'] is False
         and plan['new_transport_budgets']['archive_download_invocations'] == 1
         and plan['new_transport_budgets']['selected_member_body_opens'] == 6,
         'Distinct hosted recovery plan mismatch')
    return plan, inputs, master, caller, prior
'''
retain=L['retain_archive'].replace("'file_id': state.get('cached_file_id')", "'artifact_id': ARTIFACT_ID")
head='''#!/usr/bin/env python3
"""One separately guarded hosted archive acquisition; six original members, no proof execution."""
from pathlib import Path, PurePosixPath
import base64, binascii, gzip, hashlib, importlib.util, json, os, re, resource, signal, stat, sys
import time, urllib.error, urllib.parse, urllib.request, zipfile

HERE = Path(__file__).resolve().parent
ROOT = HERE
REPO = HERE.parents[2]
REPOSITORY = 'taco-jpg/p196-algorithm'
BRANCH = '''+repr(BRANCH)+'''
OUTPUT = '''+repr(SLUG)+'''
REPORT_PREFIX = 'reports/research/'''+SLUG+''''
OPERATION = '''+repr(OPERATION)+'''
GUARD = '''+repr(GUARD)+'''
ARTIFACT_ID = 17985250800
ARTIFACT_BYTES = 151273878
ARTIFACT_SHA256 = 'c1278b9bbef2b25ea98d5e037a2638ec5d547bde9950b69412c58efe1f8704cd'
ORIGINAL_RUN = 52130021205
ORIGINAL_JOB = 161194412166
ORIGINAL_CANDIDATE = '915c9d6eb6e3ad39867baf469dbdd011ce468283'
ORIGINAL_RECEIPT = '555cfb010bfc582ca10b9608c75ee35d01a059d5'
ORIGINAL_LAYOUT = Path('/home/runner/work/_temp/d13-query22-c0-fixed-remaining6-seventeen-zero-successor-source02-chain')
MAX_OBJECT_BYTES = 33554432
MAX_SELECTED_BYTES = 201326592
MAX_DIRECTORY_ENTRIES = 20000
'''
main='''def main():
    need(os.environ.get('GITHUB_REPOSITORY') == REPOSITORY, 'Repository mismatch')
    need(os.environ.get('GITHUB_REF_NAME') == BRANCH and os.environ.get('GITHUB_EVENT_NAME') == 'push',
         'Recovery branch or event mismatch')
    need(os.environ.get('GITHUB_RUN_ATTEMPT') == '1', 'No recovery rerun is permitted')
    need(re.fullmatch(r'[0-9a-f]{40}', os.environ.get('GITHUB_SHA', '')), 'Missing recovery commit')
    run_id = os.environ.get('GITHUB_RUN_ID', '')
    need(run_id.isdecimal(), 'Invalid recovery run id')
    plan_sha = os.environ.get('PLAN_SHA256', '')
    need(re.fullmatch(r'[0-9a-f]{64}', plan_sha), 'Missing exact plan hash')
    plan, inputs, master, caller, prior = read_controls(plan_sha)
    resource.setrlimit(resource.RLIMIT_CPU, (300, 310))
    resource.setrlimit(resource.RLIMIT_AS, (1073741824, 1073741824))
    signal.signal(signal.SIGALRM, deadline)
    signal.alarm(600)
    out = Path(os.environ['RUNNER_TEMP']) / OUTPUT
    safe_parents(out)
    need(not out.exists(), 'Recovery output already exists')
    out.mkdir()
    private = out / 'private'
    private.mkdir()
    report = relative_file(REPO, REPORT_PREFIX + '/' + run_id + '_1_transport')
    need(not report.exists(), 'Recovery report already exists')
    report.mkdir(parents=True)
    state = {'schema': 'p196.remaining6.hosted-transport-original-recovery.v1',
             'status': 'RUNNING', 'phase': 'METADATA_VERIFIED',
             'operation_id': OPERATION, 'guard_label': GUARD,
             'recovery_source_commit': os.environ['GITHUB_SHA'],
             'recovery_run_id': int(run_id), 'recovery_attempt': 1,
             'original_run_id': ORIGINAL_RUN, 'original_job_id': ORIGINAL_JOB,
             'original_receipt': ORIGINAL_RECEIPT, 'original_master': inputs['master'],
             'original_caller': inputs['caller'], 'plan_sha256': plan_sha,
             'artifact_id': ARTIFACT_ID, 'artifact_sha256': ARTIFACT_SHA256,
             'original_publication_exit_code': 1, 'original_hosted_publication_synthesized': False,
             'prior_local_recovery': {'handoff': plan['local_failure_handoff'],
                 'guard_permanently_spent': plan['prior_local_guard'],
                 'provider_invocations': 1, 'cache_materialization_invocations': 1,
                 'member_opens': 0, 'bytes_received': 0, 'retry': False},
             'archive_download_invocations': 0, 'extraction_invocations': 0,
             'member_open_invocations': {}, 'inherited_member_bodies_opened': 0,
             'compiler_calls': 0, 'checker_calls': 0, 'audit_calls': 0,
             'restoration_calls': 0, 'solver_calls': 0, 'ref_actions': 0,
             'publication_helper_main_invocations': 0, 'publication_api_new_target_invocations': 0,
             'carrier_roundtrip_decode_invocations': 0, 'recovered': {},
             'accepted_context': None, 'started_unix': time.time()}
    atomic_json(report / 'RECOVERY_INTENT.json', state, exclusive=True)
    atomic_json(report / 'RECOVERY_STATE.json', state)
    archive_path = private / 'original.zip'
    try:
        download_once(archive_path, report, state, {'plan_sha256': plan_sha})
        state['extraction_invocations'] = 1
        state['phase'] = 'EXTRACTION_ENTERED'
        atomic_json(report / 'EXTRACTION_ENTERED.json', state, exclusive=True)
        atomic_json(report / 'RECOVERY_STATE.json', state)
        stage_original_layout(inputs, report)
        with zipfile.ZipFile(archive_path, 'r') as archive:
            members = selected_members(archive, inputs['selected_objects'], report)
            for item, info in members:
                recover_member(archive, item, info, private, report, state)
        need(list(state['recovered']) == [x['module'] for x in inputs['selected_objects']],
             'Recovered exact six-target order mismatch')
        validate_recovered_with_exact_api(inputs, master, caller, state, report, private)
        state['status'] = 'SIX_ORIGINAL_OBJECTS_VERIFIED_TRANSPORT_ONLY'
        state['phase'] = 'COMPLETE'
        atomic_json(report / 'recovered-objects' / 'manifest.json', {
            'schema': 'p196.original-zip-byte-recovery.v1', 'status': state['status'],
            'original_run': ORIGINAL_RUN, 'original_job': ORIGINAL_JOB, 'original_attempt': 1,
            'original_receipt': ORIGINAL_RECEIPT, 'original_master': inputs['master'],
            'original_caller': inputs['caller'], 'artifact': plan['artifact'],
            'recovery_source_commit': os.environ['GITHUB_SHA'], 'recovery_run_id': int(run_id),
            'recovery_attempt': 1, 'plan_sha256': plan_sha, 'guard_label': GUARD,
            'prior_local_recovery': state['prior_local_recovery'],
            'recovered': state['recovered'], 'original_publication_exit_code': 1,
            'original_hosted_publication_synthesized': False, 'compiler_or_replay_invoked': False,
            'new_mathematical_credit': False, 'carrier_roundtrip_decode_invocations': 0,
            'accepted_context': None}, exclusive=True)
    except BaseException as error:
        state['status'] = 'HOSTED_TRANSPORT_RECOVERY_FAILED_NO_RETRY'
        state['error_type'] = type(error).__name__
        reason = getattr(error, 'reason', None)
        state['sanitized_reason_type'] = type(reason).__name__ if reason is not None else None
        code = getattr(error, 'code', None)
        state['http_status'] = code if type(code) is int else None
        errnum = getattr(reason, 'errno', None)
        state['reason_errno'] = errnum if type(errnum) is int else None
        state['error_detail'] = 'Signed URLs, credentials and response bodies are excluded.'
        raise RuntimeError('Hosted transport failed without retry: ' + state['error_type']) from None
    finally:
        retain_archive(report, archive_path, state)
        state['completed_unix'] = time.time()
        atomic_json(report / 'RECOVERY_STATE.json', state)
        records = [record_file(p, report) for p in sorted(report.rglob('*'))
                   if p.is_file() and p.name != 'REPORT_FILES.json']
        atomic_json(report / 'REPORT_FILES.json', {'files': records,
                    'original_archive_retained_privately': True, 'signed_url_published': False,
                    'separate_archive_retention_artifact_planned': True})
        signal.alarm(0)
        print(json.dumps({'status': state['status'], 'recovered_modules': list(state['recovered']),
                          'archive_download_invocations': state['archive_download_invocations'],
                          'member_open_invocations': state['member_open_invocations'],
                          'publication_api_new_target_invocations': state['publication_api_new_target_invocations'],
                          'proof_calls': 0}), flush=True)

if __name__ == '__main__':
    main()
'''
parts=[head]
same_donor=['need','digest','fsync_directory','atomic_json','relative_file','verify_text_pin','record_file','deadline','SafeRedirect','download_once']
parts += [D[name] for name in same_donor]
same_local=['selected_members','recover_member','exact_pin','safe_parents','copy_exact','stage_original_layout','validate_recovered_with_exact_api']
parts += [L[name] for name in same_local]
parts += [read,retain,main]
source='\n\n'.join(parts)
ast.parse(source)
transport=write('recover_objects.py',source)
transport_delta=write('TRANSPORT_DONOR_DELTA.json',delta(donor,source))
local_delta=write('TRANSPORT_LOCAL_DELTA.json',delta(local,source))
new_blocks=blocks(source)
function_receipt={'unchanged_hosted_donor_functions':{n:new_blocks[n]==D[n] for n in same_donor},
                  'unchanged_local_source01_functions':{n:new_blocks[n]==L[n] for n in same_local},
                  'local_read_controls_exact_changes':'Remove local-cache authorization/file-reference phase; bind fresh hosted branch/operation/guard and immutable spent-local failure.',
                  'archive_retention_change':'Only file_id field becomes exact artifact_id; retained archive remains separately uploaded.'}
assert all(function_receipt['unchanged_hosted_donor_functions'].values()) and all(function_receipt['unchanged_local_source01_functions'].values())
write('FUNCTION_REUSE.json',function_receipt)

publisher_old=(B/'DONOR_PUBLISHER.py').read_text()
publisher=publisher_old.replace('d13-query22-c0-remaining7-artifact-recovery',SLUG).replace('Remaining7 object transport recovery','Remaining6 original hosted transport recovery')
ast.parse(publisher)
publisher_pin=write('publish_recovery.py',publisher)
write('PUBLISHER_DELTA.json',delta(publisher_old,publisher))

old_plan=json.loads((B/'DONOR_PLAN.json').read_bytes())
local_plan=json.loads(Path('/tmp/d13-packet-remaining6-recovery/source01/PLAN.json').read_bytes())
plan={'schema':'p196.remaining6.hosted-recovery-plan.v1','status':'PREPARED_REQUIRES_ROOT_ADMISSION_AND_FRESH_ACTIVATION',
      'repository':'taco-jpg/p196-algorithm','branch':BRANCH,'parent':PARENT,'parent_tree':PARENT_TREE,
      'guard_label':GUARD,'guard_consumed':False,'operation_id':OPERATION,'mode':'HOSTED_TRANSPORT_ONLY',
      'activation_owner':'/root','original_byte_custody_owner':'/root/packet_core','candidate':None,
      'runner_output_name':SLUG,'report_prefix':'reports/research/'+SLUG,
      'original_layout':local_plan['original_layout'],'artifact':local_plan['artifact'],'original':local_plan['original'],
      'inputs':pin('INPUTS.json'),'transport':transport,'publisher':publisher_pin,
      'native_metadata_qualification':pin('NATIVE_METADATA_QUALIFICATION.json'),
      'publication_api':pin('controls/exact_caller_publication_api.py'),
      'prior_local_guard':'query22_c0_remaining6_original_archive_recovery01',
      'local_failure_handoff':pin('LOCAL_FAILURE_HANDOFF.json'),'local_failure_state06':pin('LOCAL_FAILURE_STATE06.json'),
      'prior_local_counts':{'provider':1,'materialization':1,'members':0,'bytes_received':0,'original_log':1,'original_carriers':0,'original_decodes':0},
      'new_transport_budgets':{'archive_download_invocations':1,'archive_retries':0,'extraction_invocations':1,
                             'selected_member_body_opens':6,'per_selected_member_open':1,'member_retries':0,
                             'inherited_member_body_opens':0,'publication_api_new_target_calls':6,
                             'publication_helper_main_calls':0,'carrier_roundtrip_decodes':0,
                             'compiler_calls':0,'checker_calls':0,'audit_calls':0,'restoration_calls':0,'solver_calls':0,'ref_actions_from_transport':0},
      'limits':local_plan['limits'],'selected_input_context':local_plan['selected_input_context'],
      'canonical_registry_qualification':local_plan['canonical_registry_qualification'],
      'publication':{'prefix':'reports/research/'+SLUG,'lane':'transport','metadata_push_retries':3,
                     'transport_or_proof_retries':0,'original_publication_exit_code':1,'original_hosted_manifest_synthesized':False},
      'archive_retention':{'separate_artifact':True,'compression_level':0,'retention_days':30,
                           'retain_full_or_partial':True,'inherited_member_opens_by_retention':0,
                           'path':'${RUNNER_TEMP}/'+SLUG+'/private/original.zip','states':['DOWNLOAD_ENTERED.json','ARCHIVE_VERIFIED.json','ARCHIVE_RETENTION.json','RECOVERY_STATE.json']},
      'donor':{'candidate':'95a729cae51aea5eccb069e8c06ce0a1172ce47d','transport':pin('DONOR_TRANSPORT.py'),
               'workflow':pin('DONOR_WORKFLOW.yml'),'publisher':pin('DONOR_PUBLISHER.py'),
               'peer':pin('DONOR_PEER.json'),'peer_handoff':pin('DONOR_PEER_HANDOFF.json')},
      'local_reviewed_source01':{'transport':pin('LOCAL_SOURCE01_TRANSPORT.py'),'peer':{'blob':'6f14d8fa8db5fcc4f8ad05de78ef93a68df661aa','sha256':'f5b179eb8358ada3181da88eda832321f7d408f8373d14f6ba32304d8668a5a1','bytes':13352}},
      'intake_protocol':['Root independently admits exact candidate and consumes a distinct guard before one exact ref activation.',
                        'Packet authenticates the unique run/job/attempt and reserves each eligible new carrier/decode before its sole request.',
                        'The original log remains closed and is not requested again; local provider/materialization failures remain permanently spent.',
                        'No context is extended until original recovered bytes and unchanged bounded decode evidence are closed and Root admitted.'],
      'accepted_context':None,'operations_so_far':{'archive_acquisition':0,'member_opens':0,'api_calls':0,'proof_calls':0,'ref_actions':0}}
plan_pin=write('PLAN.json',plan)
workflow_old=(B/'DONOR_WORKFLOW.yml').read_text()
workflow=workflow_old.replace('d13-query22-c0-remaining7-artifact-recovery',SLUG)
workflow=workflow.replace('d13_query22_c0_remaining7_artifact_recovery',PACKAGE.rsplit('/',1)[1])
workflow=workflow.replace('d13-query22-c0-remaining7-object-recovery','d13-query22-c0-remaining6-hosted-object-recovery').replace('d13-query22-c0-remaining7-original-archive-preserved','d13-query22-c0-remaining6-hosted-original-archive-preserved')
workflow=workflow.replace('Recover only five original object bytes','Recover only six original object bytes')
workflow=workflow.replace(old_plan['transport']['sha256'],transport['sha256']).replace('922402d8ad4b329ea085155eebaa5dd0f1ebaec3402750c6a407d9acc9ea24ab',plan_pin['sha256'])
checks={PACKAGE+'/'+p['path']:{'sha256':p['sha256'],'bytes':p['bytes']} for p in [plan_pin,transport,publisher_pin,pin('INPUTS.json'),pin('NATIVE_METADATA_QUALIFICATION.json'),pin('controls/exact_caller_publication_api.py'),pin('LOCAL_FAILURE_HANDOFF.json'),pin('LOCAL_FAILURE_STATE06.json')]}
lines=workflow.splitlines(keepends=True)
for index,line in enumerate(lines):
    if line.startswith('          checks='):lines[index]='          checks='+json.dumps(checks,separators=(',',':'))+'\n'
workflow=''.join(lines)
workflow=workflow.replace("              path=Path(pin['path'])","              path=root/pin['path']")
workflow=workflow.replace("          data=json.loads((root/'INPUTS.json').read_text())", "          plan=json.loads((root/'PLAN.json').read_text())\n          assert plan['branch']==os.environ['EXPECTED_BRANCH'] and plan['guard_label']=="+repr(GUARD)+"\n          assert plan['operation_id']=="+repr(OPERATION)+" and plan['mode']=='HOSTED_TRANSPORT_ONLY'\n          data=json.loads((root/'INPUTS.json').read_text())")
archive_line='            reports/research/'+SLUG+'/${{ github.run_id }}_1_transport/ARCHIVE_VERIFIED.json\n'
assert workflow.count(archive_line)==1
workflow=workflow.replace(archive_line,archive_line+'            reports/research/'+SLUG+'/${{ github.run_id }}_1_transport/ARCHIVE_RETENTION.json\n')
workflow_pin=write('workflow.yml',workflow)
write('WORKFLOW_DELTA.json',delta(workflow_old,workflow))
write('PLAN_DONOR_DELTA.json',delta((B/'DONOR_PLAN.json').read_text(),(B/'PLAN.json').read_text()))

inputs=json.loads((B/'INPUTS.json').read_bytes())
for record in inputs['metadata_files']:
    assert ident((B/record['path']).read_bytes())=={k:record[k] for k in ('blob','sha256','bytes')},record['path']
assert len(inputs['selected_objects'])==6
runtime={'schema':'p196.remaining6.hosted-recovery-runtime.v1','status':'FROZEN_SOURCE_CONTROL_NATIVE_INACTIVE',
         'config':{'package':PACKAGE,'branch':BRANCH,'workflow':'.github/workflows/research-'+SLUG+'-ci.yml','guard':GUARD,'operation':OPERATION,'parent':PARENT,'parent_tree':PARENT_TREE},
         'plan':plan_pin,'transport':transport,'publisher':publisher_pin,'workflow':workflow_pin,'inputs':pin('INPUTS.json'),
         'donor':plan['donor'],'local_source01':plan['local_reviewed_source01'],'local_failure':plan['local_failure_handoff'],
         'function_reuse':pin('FUNCTION_REUSE.json'),'transport_donor_delta':transport_delta,'transport_local_delta':local_delta,
         'publisher_delta':pin('PUBLISHER_DELTA.json'),'workflow_delta':pin('WORKFLOW_DELTA.json'),'plan_delta':pin('PLAN_DONOR_DELTA.json'),
         'metadata_files':inputs['metadata_files'],'selected_objects':inputs['selected_objects'],
         'operations':{'provider_archive':0,'member_open':0,'proof':0,'ref':0,'transport_body_invocation':0}}
runtime_pin=write('RUNTIME_INDEX.json',runtime)
request={'schema':'p196.remaining6.hosted-recovery-review-request.v1','status':'REQUEST_FULL_INDEPENDENT_SOURCE_CONTROL_REVIEW',
         'runtime':runtime_pin,'plan':plan_pin,'transport':transport,'workflow':workflow_pin,
         'scope':['Complete exact donor/local forward and inverse deltas; all unchanged function bodies.',
                  'One fresh hosted operation/guard/branch, exact artifact identity and six selected paths; prior local guard and failures retained.',
                  'Unchanged non-main new_target API with its exact 8,403,803-byte caller exception, default8MiB and object32MiB unchanged.',
                  'Selected-body-only ZIP safety, durable before-call guards, no broad artifact extraction, no retry.',
                  'Original publication failure and full/partial ZIP retention, separate recovered carriers and final candidate inheritance.'],
         'originals':'No original endpoint, archived body, codec, transport or proof routine may run during this review.',
         'current_context_extended':False,'candidate':None}
request_pin=write('REVIEW_REQUEST.json',request)
print(json.dumps({'runtime':runtime_pin,'request':request_pin,'transport':transport,'plan':plan_pin,'workflow':workflow_pin,'donor_delta_regions':len(json.loads((B/'TRANSPORT_DONOR_DELTA.json').read_text())['edits']),'local_delta_regions':len(json.loads((B/'TRANSPORT_LOCAL_DELTA.json').read_text())['edits']),'metadata_count':len(inputs['metadata_files'])}))
