"""Exact CHECKED9112 original-pair admission. Current source allocation and host authority remain separate."""
import copy,hashlib,json,re
from pathlib import Path
_PARENT=Path(__file__).resolve().parent/'prefix89_intake_adapter.py'
if _PARENT.is_symlink() or hashlib.sha256(_PARENT.read_bytes()).hexdigest()!='9679f90191389780a1111a07df865c3575c42f814cac8dfec16736ed55d94d88':
    raise ValueError('Exact original89 reader changed')
import prefix89_intake_adapter as parent
need,read,sha,canonical,file_json=parent.need,parent.read,parent.sha,parent.canonical,parent.file_json
BASE89_SHA='90cadbd9c3af98702e71b83bdbe7e14c6bde319eeda8c15861a7971221bef83b'
ZEROONE='P196Research82.BWideCThreeNongrowingZeroOne'
ZEROONE_SOURCE_SHA='0b958fcc7ddb35d603e2e907fe88dde850a45c61a7190bfaaaf240678211826e'
ZEROONE_OBJECT_SHA='1d37de8fd21d8edbde0784d692eca1618b735dc96ba84564f537a82df18f0147'
HOST_SCHEMA='manager257-ng9-remaining2-current-host-admission-v1'
HOST_STATUS='EXACT90_ORIGINAL_PAIRS_READY_NO_NATIVE'

def parent_view(packet,c):
    r=c['original89_manifest_record']
    need(r['bytes']==250206 and r['sha256']==BASE89_SHA,'Exact original89 manifest required')
    old=file_json(packet,r)
    need(old['activation_enabled'] is False and old['accepted_input_count']==89,
         'Historical source manifest is not host admission')
    class Args:pass
    a=Args();a.packet=packet
    rows=parent.accepted_rows(a,old,require_bound=True)
    need(c['accepted_imports'][:89]==rows and c['accepted_ng9_prefix']==old['accepted_ng9_prefix'],
         'Original77 plus old delta6 plus checked NG9 six changed')
    for key in ('resource_limits','fixed_outer_and_export_bounds','delta6_trace_records',
                'delta6_transport','original83_metadata_sha256','original83_baseline_manifest_record'):
        need(c[key]==old[key],'Original89 provenance or limits changed: '+key)
    return old,rows

CHECKED_RECORD_SHA="8674089140e9a8bc5520a2e5d182bff0e3e16f421ff56548ac26d84683c0ff7d"
CHECKED_EVENT_SHA="dd0a141ebfb7ad7eb6cbfcf417b5566b0c7fe08fce5faece84f08dab981ebbb3"
ACTUAL_RESULT_SHA="9ba8e1e48e18c4c2bb2d83bfaa1f19ca619194d019194b55dd4d49192bf11703"
ACTUAL_REVIEW_SHA="6c3247faae419ec5b329607e73eef26276a8c5f1fca0a6503461544ea71cba36"
ORIGINAL_TERMINAL_METADATA_SHA="1b924800d9e2caf32b315a480895b17ac4c4a0fe71597721faab879b659a8c51"
CHECKED_RECORDS={"root_checked":{"path":"evidence/ng9_remaining2/checked9112/root_checked_record.json","bytes":18529,"sha256":"8674089140e9a8bc5520a2e5d182bff0e3e16f421ff56548ac26d84683c0ff7d","git_blob":"5d902ac9ef0b6dca8ca412fe888fd05bb876bd94"},"checked_event":{"path":"evidence/ng9_remaining2/checked9112/actual_checked_event.json","bytes":4264,"sha256":"dd0a141ebfb7ad7eb6cbfcf417b5566b0c7fe08fce5faece84f08dab981ebbb3","git_blob":"4108c66d65b0df73393a705460efc03173d878d4"},"terminal_result":{"path":"evidence/ng9_remaining2/checked9112/actual_terminal_result.json","bytes":97246,"sha256":"9ba8e1e48e18c4c2bb2d83bfaa1f19ca619194d019194b55dd4d49192bf11703","git_blob":"4b18687da95adbce2109b5845b22cf779eb0931d"},"independent_review":{"path":"evidence/ng9_remaining2/checked9112/independent_actual_review.json","bytes":6499,"sha256":"6c3247faae419ec5b329607e73eef26276a8c5f1fca0a6503461544ea71cba36","git_blob":"f6ecc7d6332fc80f301d806a53277fbfd8baa77e"},"terminal_metadata":{"path":"evidence/ng9_remaining2/checked9112/original_terminal_metadata.json","bytes":26739,"sha256":"1b924800d9e2caf32b315a480895b17ac4c4a0fe71597721faab879b659a8c51","git_blob":"cdbad731bc56a7933cd79139472441d06dec106d"},"scope":{"path":"evidence/ng9_remaining2/checked9112/exact_current90_scope.json","bytes":129339,"sha256":"f7bf0f5978c4ad4294a9317b86f0f5a2a0e4630d5cc587b2a3c7486e9ac02738","git_blob":"e87e2d0076304260be9f21de442344d0de944b76"}}

def checked_zeroone(packet,c):
    b=c["accepted_zeroone"]
    aliases={"root_checked":"checked_acceptance_record","checked_event":"checked_acceptance_event_record",
             "terminal_result":"independent_acceptance_result_record","independent_review":"independent_acceptance_review_record"}
    values={}
    for role,key in aliases.items():
        need(b[key]==CHECKED_RECORDS[role],"Exact genuine ZeroOne evidence descriptor changed: "+role)
        values[role]=file_json(packet,b[key])
    record,event,result,review=(values[k] for k in ("root_checked","checked_event","terminal_result","independent_review"))
    need(b["checked_acceptance_event"]==9112 and event["seq"]==9112 and event["kind"]=="result"
         and event["actor"]=="agent:257" and event["sender"]["kind"]=="agent" and event["sender"]["number"]==257
         and event["replyTo"]==9101 and event["payload"]["verification"]["status"]=="checked"
         and CHECKED_RECORDS["root_checked"]["git_blob"] in event["payload"]["refs"]
         and CHECKED_RECORD_SHA in event["payload"]["text"],"Genuine checked9112 event does not bind the complete root record")
    old,_=parent_view(packet,c);t=old["targets"][0]
    need(record["schema"]=="manager257-zeroone-scoped-acceptance-v1" and record["accepted"] is True
         and record["status"]=="CHECKED_SCOPED_ORIGINAL_ZEROONE_ONE_MODULE_FIVE_ENDPOINTS"
         and record["module"]==ZEROONE and record["counts"]=={"modules":1,"endpoints":5,"full_arguments":59}
         and record["prior_six_checked_event"]==8492 and record["prior_six_untouched"] is True
         and record["source_and_object_unchanged"] is True
         and record["new_recompilation_or_replay_of_accepted_module"] is False
         and record["canonical_acceptance"] is False and record["p196_decided"] is False,
         "Exact scoped ZeroOne acceptance changed")
    need(record["source"]=={k:b["source_record"][k] for k in ("bytes","sha256","git_blob")}
         and record["audit"]=={k:b["full_audit_record"][k] for k in ("bytes","sha256","git_blob")}
         and record["object"]["bytes"]==b["object"]["bytes"] and record["object"]["sha256"]==b["object"]["sha256"]
         and record["object"]["original_chunk_records"]==b["original_object_chunk_records"]
         and record["object"]["standalone_git_blob_published"] is False
         and record["full_actual_data_result"]["bytes"]==CHECKED_RECORDS["terminal_result"]["bytes"]
         and record["full_actual_data_result"]["sha256"]==ACTUAL_RESULT_SHA
         and record["independent_actual_review"]["operative"]=={k:CHECKED_RECORDS["independent_review"][k] for k in ("bytes","sha256","git_blob")},
         "Accepted original pair/result/review chain changed")
    need(result["schema"]=="manager231-ng9-remaining3-original-terminal-independent-audit-v1"
         and result["status"]=="PASS_SCOPED_NG9_REMAINING3_VERIFIED_TOPOLOGICAL_PREFIX_OVERALL_FAILED_OR_BLOCKED"
         and result["failed_checks"]==0 and result["blockers"]==[]
         and result["accepted_module_count"]==1 and result["accepted_endpoint_count"]==5
         and len(result["accepted_modules"])==1 and len(result["module_results"])==3
         and result["original_native_status"]=="FAILED_NOT_ACCEPTED" and result["partial_prefix_only"] is True
         and result["canonical_acceptance"] is False and result["p196_decided"] is False,
         "Actual result must preserve one accepted module and the failed aggregate")
    a=result["accepted_modules"][0]
    need(a["module"]==ZEROONE and a["source_bytes"]==46295 and a["source_sha256"]==ZEROONE_SOURCE_SHA
         and a["object_bytes"]==5660992 and a["object_sha256"]==ZEROONE_OBJECT_SHA
         and a["audit_bytes"]==b["full_audit_record"]["bytes"] and a["audit_sha256"]==b["full_audit_record"]["sha256"]
         and a["module_receipt_sha256"]==b["module_receipt_record"]["sha256"]
         and a["endpoints"]==t["endpoints"] and a["full_audit_argument_counts"]==[7,12,12,14,14]
         and a["full_public_declarations"]==t["expected_public_declarations"]
         and a["full_imported_types"]==t["expected_imported_types"]
         and a["complete_imported_type_audit"] is True and a["same_object_official_replay"] is True
         and a["canonical_kernel_key"] is None and a["trace_sha256"] is None,
         "Complete original five-endpoint SAME-object/type audit changed")
    need(set(a["observed_axioms"])==set(t["endpoints"])
         and all(sorted(a["observed_axioms"][name])==["Classical.choice","Quot.sound","propext"] for name in t["endpoints"])
         and record["observed_axioms"]==a["observed_axioms"]
         and record["complete_public_types"]==a["full_public_declarations"]
         and record["complete_imported_types"]==a["full_imported_types"],
         "Full five original types or standard axiom lists changed")
    expected_suffix=["P196Research82.BWideCThreeNongrowingZeroZeroOne","P196Research82.BWideCThreeNongrowingBitClassification"]
    need(record["original_aggregate_status"]=="FAILED_NOT_ACCEPTED" and record["original_aggregate_failure_not_promoted"] is True
         and record["suffix_not_accepted"]==expected_suffix
         and result["module_results"][0]["accepted"] is True
         and [r["module"] for r in result["module_results"][1:]]==expected_suffix
         and all(r["accepted"] is False for r in result["module_results"][1:])
         and result["module_results"][1]["status"]=="FAILED_OR_INCOMPLETE_NATIVE_MODULE_NOT_ACCEPTED"
         and result["module_results"][2]["status"]=="NOT_REACHED_NO_ACCEPTANCE",
         "Failed or unreached suffix must not become accepted input")
    need(review["schema"]=="manager257-actual-zeroone-original-acceptance-independent-review-v1"
         and review["status"]=="PASS_ACTUAL_ORIGINAL_ZEROONE_1_MODULE_5_ENDPOINTS_59_ARGUMENTS"
         and review["failed_checks"]==0 and review["blockers"]==[] and review["root_checked_event"] is None
         and review["accepted_module"]==ZEROONE and review["accepted_module_count"]==1
         and review["accepted_endpoint_count"]==5 and review["full_audit_argument_count"]==59
         and review["actual_original_result"]=={k:CHECKED_RECORDS["terminal_result"][k] for k in ("bytes","sha256","git_blob")}
         and review["full_auditor_reexecutions"]==0 and review["native_calls"]==0
         and review["prior_six8492_untouched"] is True and review["scoped_cleanup_release"]==9037,
         "Exact independent interpretation is historical evidence, not a fabricated new audit")
    p=c["operational_predecessor"]
    need(p["original_terminal_metadata_record"]==CHECKED_RECORDS["terminal_metadata"],
         "Exact original terminal metadata descriptor required")
    meta=file_json(packet,p["original_terminal_metadata_record"])
    need(meta["actual_binding"]==record["original_binding"]==review["actual_native_binding"]
         and meta["actual_start_event"]==p["terminal_observation_event"]
         and meta["actual_terminal_release_event"]==p["release_event"]
         and p["terminal_observation_event"]["seq"]==9012 and p["terminal_observation_event"]["replyTo"]==9007
         and p["release_event"]["seq"]==9037 and p["release_event"]["replyTo"]==9012
         and p["new_zeroone_checked_event"]==9112 and p["spent_grant_event"]==9007
         and p["terminal_observation_semantics"]=="GENUINE_AFTER_COMPLETION_EVENT9012_NOT_PRESTART"
         and type(event["createdAt"]) is int and event["createdAt"]>p["release_event"]["createdAt"],
         "Original after-completion observation, cleanup, spent grant, and later checked event differ")
    need(b["native_rebuilds"]==b["native_replays"]==0 and b["new_canonical_kernel_key"] is None
         and b["new_trace_sha256"] is None,"Accepted object must only be copied")
    return a

def accepted_rows(args,c,require_bound=True):
    packet=args.packet if hasattr(args,'packet') else Path(args)
    old,rows=parent_view(packet,c);b=c['accepted_zeroone']
    need(b['schema']=='manager257-ng9-original-zeroone-checked-input-binding-v1'
         and b['source_record']['sha256']==ZEROONE_SOURCE_SHA
         and b['object']['bytes']==5660992 and b['object']['sha256']==ZEROONE_OBJECT_SHA
         and b['original_run']=={'run_id':51908732385,'run_attempt':1,'job_id':160488810628,
            'source_commit':'14b9fab3f09af5e9e2123146ac68845891fe9a0b',
            'attempt_id':'ng9r3_gh51908732385_a1_ef35f57c','spent_grant_event':9007},
         'Original ZeroOne pair/run identity changed')
    source=read(parent.base.io.member(packet,b['source_record']['path']))
    need(len(source)==46295 and sha(source)==ZEROONE_SOURCE_SHA,'Original ZeroOne source changed')
    receipt=file_json(packet,b['module_receipt_record'])
    need(receipt['module']==ZEROONE and receipt['source_bytes']==46295
         and receipt['source_sha256']==ZEROONE_SOURCE_SHA
         and receipt['object_bytes']==5660992 and receipt['object_sha256']==ZEROONE_OBJECT_SHA,
         'Original module receipt no longer pins the copied pair')
    checked_zeroone(packet,c)
    t=old['targets'][0]
    row={'module':ZEROONE,'imports':copy.deepcopy(t['imports']),
      'source_path':t['source_path'],'source_bytes':46295,'source_sha256':ZEROONE_SOURCE_SHA,
      'object_path':t['source_path'][:-5]+'.olean','object_bytes':5660992,'object_sha256':ZEROONE_OBJECT_SHA,
      'accepted_kernel_key_provenance':None,'canonical_kernel_key':None,'trace_sha256':None,
      'acceptance_kind':'CHECKED_SCOPED_NG9_ORIGINAL_PAIR_NOT_REPROVED',
      'checked_acceptance_event':9112,'checked_acceptance_sha256':CHECKED_RECORD_SHA,
      'independent_terminal_result_sha256':ACTUAL_RESULT_SHA,
      'original_module_receipt_sha256':b['module_receipt_record']['sha256']}
    need(b['row']==row and c['accepted_imports']==rows+[row]
         and c['accepted_input_count']==90 and c['actual_checked_input_count']==90
         and c['prospective_input_count']==90,'Exact root CHECKED90 projection changed')
    need([t['module'] for t in c['targets']]==[
         'P196Research82.BWideCThreeNongrowingZeroZeroOne',
         'P196Research82.BWideCThreeNongrowingBitClassification'],
         'Accepted ZeroOne must not remain a native target')
    return copy.deepcopy(rows+[row])

# Actual9112 admission still requires separately genuine current-host and source authority.
ORIGINAL89_ROWS_SHA='3b2977e4307e3aeb2676b2286bc75d61724077c30ee154de2089c626e0ae0e2b'
ZEROONE_CUSTODY_SHA='e3dab4447c00e18c346026a3b7438ffdd8edbcd7c4a07cd9a570aef6d423e5b3'
ZEROONE_CUSTODY_KEYS=('original_archive','original_reader_manifest','original_object_chunk_records',
    'source_record','module_receipt_record','original_run','object','original_dependency_snapshots',
    'original_stage_records','original_log_records','full_audit_record')
REMAINING_MODULES=['P196Research82.BWideCThreeNongrowingZeroZeroOne',
                   'P196Research82.BWideCThreeNongrowingBitClassification']
host_identity=parent.host_identity

def zeroone_custody(c):
    b=c['accepted_zeroone']
    value={k:b[k] for k in ZEROONE_CUSTODY_KEYS}
    need(sha(canonical(value))==ZEROONE_CUSTODY_SHA,
         'Exact original ZeroOne archive, chunks, pair, stages and snapshot custody changed')
    need(sha(canonical(c['accepted_imports'][:89]))==ORIGINAL89_ROWS_SHA,
         'Original89 input identities changed')
    return value

def pair_inventory(rows):
    expected=sorted([{'path':r[k+'_path'],'bytes':r[k+'_bytes'],'sha256':r[k+'_sha256']}
                     for r in rows for k in ('source','object')],key=lambda r:r['path'])
    need(len(rows)==90 and len(expected)==180 and len({r['path'] for r in expected})==180,
         'Exactly90 distinct original source/object pairs required')
    return expected

def validate_receipt_fields(h,c,old):
    zeroone_custody(c)
    inactive=copy.deepcopy(c);inactive['activation_enabled']=False
    need(h['schema']==HOST_SCHEMA and h['status']==HOST_STATUS
         and h['native_calls']==h['old_compilations']==h['old_replays']==0
         and h['zeroone_native_rebuilds']==h['zeroone_native_replays']==0
         and h['new_proof_acceptance'] is False and h['canonical_keys_created'] is False,
         'Exact90 DATA-only receipt fields changed')
    need(h['inactive_manifest_sha256']==sha(canonical(inactive))
         and h['controller_sha256']==next(r['sha256'] for r in c['files'] if r['path']=='gate.py')
         and h['native_scope_sha256']==c['native_scope_sha256']
         and h['accepted_imports']==c['accepted_imports'] and h['accepted_input_count']==90
         and h['original89_manifest_sha256']==BASE89_SHA
         and h['original89_rows_sha256']==ORIGINAL89_ROWS_SHA
         and h['original89_selected_count']==89 and h['zeroone_selected_count']==1
         and h['zeroone_original_custody_sha256']==ZEROONE_CUSTODY_SHA
         and h['zeroone_acceptance_binding_sha256']==sha(canonical(c['accepted_zeroone'])),
         'Current90 scope, parent or original ZeroOne binding changed')
    need(old['accepted_imports']==c['accepted_imports'][:89]
         and h['source_object_files']==pair_inventory(c['accepted_imports'])
         and h['actual_hosted_run']==old['actual_hosted_run'],
         'Original89 pairs or exact hosted source context changed')
    need(h['runtime_root']==old['runtime_root']==parent.RUNTIME_ROOT
         and h['runtime_receipt_sha256']==old['runtime_receipt_sha256']==parent.RUNTIME_SHA
         and h['runtime_validation']==old['runtime_validation']
         and h['selected_targets']==c['targets']
         and [t['module'] for t in c['targets']]==REMAINING_MODULES
         and len(c['targets'])==2 and sum(len(t['endpoints']) for t in c['targets'])==7
         and sum(sum(t['full_audit_argument_counts']) for t in c['targets'])==95
         and c['new_native_stage_count_max']==6
         and h['delta6_original_traces']==old['delta6_original_traces']==c['delta6_trace_records']
         and h['traces_inside_native_project'] is False,
         'Original runtime, remaining2 scope or trace separation changed')
    # Field consistency alone is not current-host admission.
    return None

def validate_receipt(h,c,packet=None):
    packet=Path(__file__).resolve().parent if packet is None else Path(packet)
    # Authenticate the complete genuine original acceptance BEFORE host or object access.
    accepted_rows(packet,c,require_bound=True)
    old_manifest,_=parent_view(packet,c)
    old=parent.external(h['original89_host_admission'])
    parent.validate_receipt(old,old_manifest)
    validate_receipt_fields(h,c,old)
    need(h['host_identity']==old['host_identity']==host_identity(),
         'Current90 admission belongs to another host or namespace')
    for value in (h['inputs_root'],h['zeroone_directory']):
        root=Path(value)
        need(root.is_absolute() and root.is_dir() and not root.is_symlink(),
             'Exact current90 donor directory is unavailable')
    return h

def validate(a,c,require_bound=True):
    need(c['current_host_admission'] is None and c['current_runtime_admission'] is None,
         'Source preparation cannot borrow a previous host or runtime admission')
    if not require_bound:
        need(a is None or (a.get('host_admission_path') is None
             and a.get('host_admission_sha256') is None),
             'Source-only validation cannot claim current90 host admission')
        return None
    packet=Path(__file__).resolve().parent
    accepted_rows(packet,c,require_bound=True)
    need(a is not None and a.get('host_admission_path') is not None
         and a.get('host_admission_sha256') is not None,
         'Actual90 current-host/runtime admission remains unbound')
    raw=read(Path(a['host_admission_path']))
    need(sha(raw)==a['host_admission_sha256'],'Actual90 admission receipt changed')
    return validate_receipt(json.loads(raw),c,packet=packet)
