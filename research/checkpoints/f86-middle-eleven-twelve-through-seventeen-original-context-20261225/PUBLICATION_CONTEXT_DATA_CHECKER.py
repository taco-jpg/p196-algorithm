"""Bounded DATA-only publication identity join; no prior suite or project execution."""
from pathlib import Path
import hashlib,json,sys

def verify_context_publication(directory):
    root=Path(directory); records=[]
    def read(name): return (root/name).read_bytes()
    def j(name): return json.loads(read(name))
    def fp(b): return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
    def ck(name,passed): records.append({'name':name,'passed':bool(passed)})
    cur=j('CURRENT_ORIGINAL_CONTEXT.json'); old=j('history/prepublication_CURRENT_ORIGINAL_CONTEXT.json')
    delta=j('CANDIDATE_IDENTITY_DELTA.json'); contract=j('CONTEXT_BINDING_CONTRACT.json')
    inv=json.loads(json.dumps(cur))
    ck('delta.three_operations',len(delta['context_operations'])==3)
    for op in delta['context_operations']:
        ck('forward'+op['pointer'],cur['candidate'][op['pointer'].split('/')[-1]]==op['after'])
        inv['candidate'][op['pointer'].split('/')[-1]]=op['before']
    ck('inverse.complete_context',inv==old)
    ck('current.commit',cur['candidate']['commit']=='fca2d5af37371f9940e5618714c47c3aec4aa411')
    ck('current.tree',cur['candidate']['tree']=='850f2531c397452080f178d85b144f2787b54c0b')
    ck('current.packet_tree',cur['candidate']['packet_tree']=='fc263290f7c9b94e9b9da347090f9f50b3c332d4')
    cinv=json.loads(json.dumps(contract)); cinv['status']=delta['contract_operation']['before']
    ck('inverse.complete_contract',cinv==j('history/prepublication_CONTEXT_BINDING_CONTRACT.json'))
    ck('current.contract_status',contract['status']==delta['contract_operation']['after'])
    ck('current.preactivation',cur['status']=='PREACTIVATION_SIX_NATIVE_CONTEXT_NOT_ACTUAL_EVIDENCE')
    ck('current.control_slots_pending',all(cur['authority'][k] is None for k in ['control_review_commit','control_review_sha256','current_original_code_context_review_commit']))
    ck('references.exact_twelve',len(cur['reference_bindings'])==12 and cur['reference_bindings']==old['reference_bindings'])
    for name,binding in cur['reference_bindings'].items(): ck('reference.whole_pin.'+name,fp(read('reference/'+name))==binding)
    ck('pins.full_text_exact',cur['reviewed_disabled_pins_text'].encode()==read('reference/gate_pins.json'))
    ck('actual.all_null',all(v is None for v in cur['actual'].values()))
    ck('ledger.same_zero',cur['current_original_ledger']==old['current_original_ledger'] and all(cur['current_original_ledger'][k]==0 for k in ['provider_log_requests','provider_artifact_requests','compact_decoder_invocations','verifier_invocations','native_runs_started']))
    ck('original_verifier.exact',cur['original_verifier']==j('ORIGINAL_API_CONTRACT.json')['verifier'])
    prior=j('history/prepublication_CONTEXT_DATA_CHECKS.json')
    ck('prior48.saved_not_rerun',prior['check_count']==48 and prior['failed']==[])
    failed=[x for x in records if not x['passed']]
    return {'schema':1,'status':'PASS_EXACT_PUBLISHED_CANDIDATE_CONTEXT_JOIN_PENDING_GENUINE_CONTROLS' if not failed else 'FAIL','check_count':len(records),'failed':failed,'checks':records,'historical_suite_reruns':0,'native_executions':0,'controller_executions':0,'original_verifier_executions':0,'compact_decoder_executions':0}

if __name__=='__main__':
    r=verify_context_publication(sys.argv[1]);Path(sys.argv[2]).write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({'check_count':r['check_count'],'failed':r['failed']}));sys.exit(0 if not r['failed'] else 1)
