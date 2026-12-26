"""Exact original83 plus six CHECKED NG9 pairs; DATA-only current-host admission."""
import copy,hashlib,json,re
from pathlib import Path
_original=Path(__file__).resolve().parent/'original83_intake_adapter.py'
if _original.is_symlink() or hashlib.sha256(_original.read_bytes()).hexdigest()!='8f79ce6fca8d64d88433589576b97dc1975230f6a54c1cb7d09035124c5316e2':
    raise ValueError('Exact original83 admission reader changed')
import original83_intake_adapter as base
need,read,sha,canonical,file_json,external=base.need,base.read,base.sha,base.canonical,base.file_json,base.external
METADATA_SHA=base.METADATA_SHA
RUNTIME_SHA,RUNTIME_ROOT=base.RUNTIME_SHA,base.RUNTIME_ROOT
host_identity=base.host_identity
ORIGINAL83_ROWS_SHA='bc43ee4ec096e5b25912ade9a7520ac6e1edda2d1560d3bde179a84c29dbe96e'
BASELINE_SHA='85975fd3c774999b2484d78794ab0a11756bc31ad57644a4597972a09732cbea'
RESULT_SHA='eac882f0905cba9d456ea0567c2f0b366fddb7c3296b1e91c3ba1eb22c54c2c7'
CHECKED_SHA='ef130c517b41534d33c3e99557281bf5c0692662ebf4502305dbaaabffcbea61'
CARRIER_SHA='689e61a44e7b3065dd84071c07c6f2bc19d82d2d3d3b1078f27b2a4e3a3f41df'
ORIGINAL_FRAMES_SHA='cd02286b5a9d80e3fa82c794def8f405b89c6600d01601de73960bfcefc9b95a'
ORIGINAL_SOURCE='41249a1fae5564afcddd39eff5edfa4f8bfce719'
HOST_SCHEMA='manager231-ng9-remaining3-current-host-admission-v1'
HOST_STATUS='EXACT89_ORIGINAL_PAIRS_READY_NO_NATIVE'
PREFIX_MODULES=[
 'P196Research82.BWideCThreeFourteenOneZeroOneCut',
 'P196Research82.BWideCThreeFourteenOneOneCut',
 'P196Research82.BWideCThreeNongrowingOneReduction',
 'P196Research82.BWideCThreeFiveColumnTerminalCut',
 'P196Research82.BWideCThreeFourteenOneZeroZeroCut',
 'P196Research82.BWideCThreeNongrowingFourteenFirstBit']
REMAINING_MODULES=[
 'P196Research82.BWideCThreeNongrowingZeroOne',
 'P196Research82.BWideCThreeNongrowingZeroZeroOne',
 'P196Research82.BWideCThreeNongrowingBitClassification']

def event(value):
    if 'structuredContent' in value:value=value['structuredContent']
    if 'event' in value:value=value['event']
    need(isinstance(value,dict) and type(value.get('seq')) is int
         and value.get('actor')=='agent:231' and value.get('sender',{}).get('kind')=='agent'
         and value['sender'].get('number')==231,'Missing genuine manager231 event')
    return value

def checked_ng9_prefix(packet,c,require_bound=True):
    baseline_record=c['original83_baseline_manifest_record']
    need(baseline_record['bytes']==273574 and baseline_record['sha256']==BASELINE_SHA,
         'Exact original NG9 inactive83 baseline required')
    baseline=file_json(packet,baseline_record)
    need(baseline['activation_enabled'] is False and baseline['accepted_input_count']==83
         and sha(canonical(baseline['accepted_imports']))==ORIGINAL83_ROWS_SHA,
         'Original83 baseline identities changed')
    metadata_raw=read(base.io.member(packet,'evidence/EXISTING83_METADATA_RECORDS.json'))
    need(sha(metadata_raw)==METADATA_SHA,'Original83 metadata bytes changed')
    original83=base.projected_rows(json.loads(metadata_raw))
    need(original83==baseline['accepted_imports'],'Original77 plus old delta6 projection changed')
    need(c['resource_limits']==baseline['resource_limits']
         and c['fixed_outer_and_export_bounds']==baseline['fixed_outer_and_export_bounds']
         and c['delta6_trace_records']==baseline['delta6_trace_records']
         and c['old_dependency_builds']==c['old_dependency_replays']==0,
         'Original runtime/resource/export/old-trace policy changed')
    binding=c['accepted_ng9_prefix']
    need(binding['schema']=='manager231-ng9-checked-prefix6-input-binding-v1'
         and binding['original83_rows_sha256']==ORIGINAL83_ROWS_SHA
         and binding['custody_carrier']=={'bytes':6951335,'sha256':CARRIER_SHA}
         and binding['repeat_compile_or_replay'] is False
         and binding['canonical_keys_created'] is False
         and binding['trace_ids_created'] is False,'NG9 prefix6 custody boundary changed')
    result_record=binding['independent_terminal_result_record']
    need(result_record['bytes']==379639 and result_record['sha256']==RESULT_SHA,
         'Exact completed independent NG9 result required')
    result=file_json(packet,result_record)
    need(result['schema']=='manager231-ng9-original-terminal-independent-audit-v1'
         and result['status']=='PASS_SCOPED_NG9_VERIFIED_TOPOLOGICAL_PREFIX_OVERALL_FAILED_OR_BLOCKED'
         and result['accepted_module_count']==6 and result['accepted_endpoint_count']==12
         and result['failed_checks']==0 and result['blockers']==[]
         and result['canonical_acceptance'] is False and result['p196_decided'] is False
         and result['partial_prefix_only'] is True
         and result['original_native_status']=='FAILED_NOT_ACCEPTED'
         and result['actual_native_stage_count']==19 and result['native_invocations_by_auditor']==0,
         'Independent scoped prefix cannot be relabeled as full NG9 success')
    need(result['local_execution_inputs']['complete_frames']=={'bytes':31841570,'sha256':ORIGINAL_FRAMES_SHA}
         and result['cleanup_observation']['outer_reaped'] is True
         and result['cleanup_observation']['outer_pipe_complete'] is True,
         'Original frame/cleanup custody changed')
    targets=baseline['targets'][:6];accepted=result['accepted_modules']
    need([t['module'] for t in targets]==[r['module'] for r in accepted]==PREFIX_MODULES
         and sum(len(t['endpoints']) for t in targets)==12
         and sum(sum(t['full_audit_argument_counts']) for t in targets)==108,
         'Exact six-module/twelve-endpoint prefix changed')
    for t,r in zip(targets,accepted):
        need(r['source_bytes']==t['source_bytes'] and r['source_sha256']==t['source_sha256']
             and r['audit_bytes']==t['audit_bytes'] and r['audit_sha256']==t['audit_sha256']
             and r['endpoints']==t['endpoints']
             and r['full_imported_types']==t['expected_imported_types']
             and r['full_public_declarations']==t['expected_public_declarations']
             and r['full_audit_argument_counts']==t['full_audit_argument_counts']
             and r['source_original_label']=='INPUT/'+t['source_path']
             and r['object_original_label']=='INPUT/'+t['source_path'][:-5]+'.olean'
             and r['complete_imported_type_audit'] is True and r['same_object_official_replay'] is True
             and r['canonical_kernel_key'] is None and r['trace_sha256'] is None,
             'Accepted source/object/full-type provenance changed: '+t['module'])
        need(set(r['observed_axioms'])==set(t['endpoints'])
             and all(set(a)<=set(base.io.ALLOWED) for a in r['observed_axioms'].values()),
             'Scoped result axiom boundary changed')
    checked_record=binding['checked_acceptance_record'];checked=None
    if checked_record is None:
        need(binding['checked_acceptance_event'] is None,'Missing checked record has an event number')
        if require_bound:need(False,'Genuine root CHECKED prefix6/12 remains unbound')
    else:
        need(checked_record['bytes']==29458 and checked_record['sha256']==CHECKED_SHA,
             'Exact genuine checked8492 capsule required')
        checked=file_json(packet,checked_record);e=event(checked['actual_checked_event'])
        need(checked['schema']=='manager231-ng9-actual-checked-prefix6-12-custody-v1'
             and checked['status']=='CHECKED_SCOPED_ORIGINAL_PREFIX6_12'
             and checked['accepted_module_count']==6 and checked['accepted_endpoint_count']==12
             and checked['full_audit_arguments']==108 and checked['accepted_modules']==accepted
             and checked['actual_result']['bytes']==379639 and checked['actual_result']['sha256']==RESULT_SHA
             and checked['actual_result']['git_blob']=='59f5a1daf9f3b480feba6cea092a919ddbc05e3e'
             and checked['canonical_kernel_keys'] is None and checked['trace_sha256'] is None
             and checked['p196_decided'] is False and checked['future_authority'] is None,
             'Checked capsule/result/no-canonical-state join changed')
        need(e['seq']==binding['checked_acceptance_event']==8492 and e['replyTo']==8476
             and e['kind']=='result' and e['payload']['verification']['status']=='checked'
             and e['payload']['verification']['commit']==ORIGINAL_SOURCE
             and checked['original_run']=={'run_id':51861381333,'run_attempt':1,'job_id':160336934876,
                'source_commit':ORIGINAL_SOURCE,'attempt_id':'ng9_gh51861381333_a1_21240300',
                'grant_event':8460,'after_completion_observation':8475,'owned_cleanup_release':8476},
             'Genuine checked prefix must bind the original run and completed cleanup')
    rows=[]
    for t,r in zip(targets,accepted):
        rows.append({'module':t['module'],'imports':copy.deepcopy(t['imports']),
          'source_path':t['source_path'],'source_bytes':r['source_bytes'],'source_sha256':r['source_sha256'],
          'object_path':t['source_path'][:-5]+'.olean','object_bytes':r['object_bytes'],'object_sha256':r['object_sha256'],
          'accepted_kernel_key_provenance':None,'canonical_kernel_key':None,'trace_sha256':None,
          'acceptance_kind':'CHECKED_SCOPED_NG9_ORIGINAL_PAIR_NOT_REPROVED' if checked else 'PENDING_ROOT_CHECKED_EVENT_NOT_ACCEPTED',
          'checked_acceptance_event':8492 if checked else None,
          'checked_acceptance_sha256':CHECKED_SHA if checked else None,
          'independent_terminal_result_sha256':RESULT_SHA,
          'original_module_receipt_sha256':r['module_receipt_sha256']})
    need(binding['rows']==rows,'Exact six appended row projection changed')
    known={r['module'] for r in original83}
    for row in rows:
        need(row['module'] not in known and set(row['imports'])<=known|{'Std'},
             'New prefix rows collide or lose their original topological order')
        known.add(row['module'])
    need(len(known)==89,'Distinct original83 plus NG9 prefix6 required')
    return {'original83':original83,'baseline':baseline,'targets':targets,'result':result,'checked':checked,'rows':rows}

def accepted_rows(args,c,require_bound=True):
    packet=args.packet if hasattr(args,'packet') else Path(args)
    p=checked_ng9_prefix(packet,c,require_bound=require_bound)
    rows=p['original83']+p['rows']
    need(c['accepted_imports']==rows and c['accepted_input_count']==89,
         'Exact original83 plus separately checked NG9 six-row projection changed')
    return copy.deepcopy(rows)

def validate_pair_materialization(m,directory,c,packet=None):
    packet=Path(__file__).resolve().parent if packet is None else Path(packet)
    p=checked_ng9_prefix(packet,c,require_bound=True)
    need(m['schema']=='manager231-ng9-original-pair-byte-materialization-v1'
         and m['status']=='EXACT_BYTES_RESTORED_NO_NATIVE_NO_ACCEPTANCE'
         and m['carrier']=={'bytes':6951335,'sha256':CARRIER_SHA}
         and m['pair_count']==6 and m['original_frames_recovered']==118
         and m['native_calls']==m['provider_acquisitions']==m['Library_transfers']==m['accepted_new_count']==0
         and m['root_checked_event'] is None and m['independent_terminal_result'] is None
         and m['new_canonical_kernel_key'] is None and m['new_trace_sha256'] is None,
         'Byte materializer cannot replace checked acceptance or fabricate provenance')
    root=Path(directory)
    need(root.is_absolute() and root.is_dir() and not root.is_symlink()
         and m['destination']==str(root),'Exact six-pair materialization directory changed')
    expected=[]
    for t,row in zip(p['targets'],p['rows']):
        for kind in ('source','object'):
            expected.append({'path':row[kind+'_path'],'bytes':row[kind+'_bytes'],
                             'sha256':row[kind+'_sha256'],'kind':kind,'module':row['module']})
        expected.append({'path':t['audit_path'],'bytes':t['audit_bytes'],'sha256':t['audit_sha256'],
                         'kind':'audit','module':t['module']})
    need(m['files']==expected and len({r['path'] for r in expected})==18,
         'Six original pairs/audits differ from exact byte materializer output')
    return m

def validate_receipt(h,c):
    packet=Path(__file__).resolve().parent
    p=checked_ng9_prefix(packet,c,require_bound=True)
    need(h['schema']==HOST_SCHEMA and h['status']==HOST_STATUS
         and h['native_calls']==h['old_compilations']==h['old_replays']==0
         and h['new_proof_acceptance'] is False and h['canonical_keys_created'] is False,
         'Exact89 DATA-only host admission is missing')
    inactive=copy.deepcopy(c);inactive['activation_enabled']=False
    need(h['inactive_manifest_sha256']==sha(canonical(inactive))
         and h['controller_sha256']==next(r['sha256'] for r in c['files'] if r['path']=='gate.py')
         and h['native_scope_sha256']==c['native_scope_sha256']
         and h['accepted_imports']==c['accepted_imports']==p['original83']+p['rows']
         and h['accepted_input_count']==89 and h['host_identity']==host_identity(),
         'Current89 admission scope or host differs')
    old=external(h['original83_host_admission']);base.validate_receipt(old,p['baseline'])
    need(c['accepted_imports'][:83]==old['accepted_imports']
         and h['original83_metadata_sha256']==METADATA_SHA
         and h['original83_rows_sha256']==ORIGINAL83_ROWS_SHA
         and h['original95_selected_count']==old['original95_selected_count']==77
         and h['delta6_selected_count']==old['delta6_selected_count']==6
         and h['ng9_prefix6_selected_count']==6
         and h['independent_ng9_result_sha256']==RESULT_SHA
         and h['checked_ng9_acceptance_sha256']==CHECKED_SHA
         and h['checked_ng9_acceptance_event']==8492,
         'Original77 plus old delta6 plus distinct NG9 prefix6 changed')
    m=external(h['ng9_prefix6_materialization'])
    validate_pair_materialization(m,h['ng9_prefix6_directory'],c,packet=packet)
    root=Path(h['inputs_root'])
    need(root.is_absolute() and root.is_dir() and not root.is_symlink(),'Current89 donor root is missing')
    expected=sorted([{'path':r[k+'_path'],'bytes':r[k+'_bytes'],'sha256':r[k+'_sha256']}
                     for r in c['accepted_imports'] for k in ('source','object')],key=lambda r:r['path'])
    need(len(expected)==178 and len({r['path'] for r in expected})==178
         and h['source_object_files']==expected,'Exact89 source/object map changed')
    need(h['runtime_root']==RUNTIME_ROOT and h['runtime_receipt_sha256']==RUNTIME_SHA
         and h['runtime_validation']==old['runtime_validation'] and h['selected_targets']==c['targets']
         and [t['module'] for t in c['targets']]==REMAINING_MODULES
         and len(c['targets'])==3 and sum(len(t['endpoints']) for t in c['targets'])==12
         and sum(sum(t['full_audit_argument_counts']) for t in c['targets'])==154
         and h['actual_hosted_run']==old['actual_hosted_run']
         and h['delta6_original_traces']==old['delta6_original_traces']==c['delta6_trace_records']
         and h['traces_inside_native_project'] is False,'Runtime/remaining3 target/old trace separation changed')
    return h

def validate(a,c,require_bound=True):
    absent=a is None or a.get('host_admission_path') is None or a.get('host_admission_sha256') is None
    if absent:
        if require_bound:need(False,'Actual89 current-host admission remains unbound')
        return None
    raw=read(Path(a['host_admission_path']))
    need(sha(raw)==a['host_admission_sha256'],'Actual89 admission receipt changed')
    return validate_receipt(json.loads(raw),c)
