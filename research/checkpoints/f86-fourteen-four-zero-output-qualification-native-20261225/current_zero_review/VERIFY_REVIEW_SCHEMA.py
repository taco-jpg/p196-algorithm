"""Validate the operative review schema and exact full-type/source bindings as DATA."""
from pathlib import Path
import hashlib,json,sys

def verify(root):
    root=Path(root);report=json.loads((root/'INDEPENDENT_SOURCE_REVIEW.json').read_bytes())
    data=json.loads((root/'INDEPENDENT_DATA_CHECKS.json').read_bytes());types=json.loads((root/'PUBLIC_TYPES.json').read_bytes())
    rows=[]
    def ck(name,value,detail=None):rows.append({'name':name,'passed':bool(value),'details':detail})
    ck('schema',report['schema']==1,1)
    ck('source_only_status',report['status']=='PASS_UNCOMPILED','PASS_UNCOMPILED')
    ck('candidate',report['candidate']['commit']==report['candidate_commit']=='a588857fd8c190dd5f9464e3db756a6b802d714b',report['candidate_commit'])
    ck('single_scope',report['exact_source_scope']=={'new_modules':1,'endpoints':1},report['exact_source_scope'])
    ck('module_endpoint',report['endpoint'].startswith(report['module']+'.') and report['endpoint']==types['endpoint'],report['endpoint'])
    ck('source_pin',report['source']['bytes']==63833 and report['source']['sha256']=='595ce76cd4d098d646451f4d8096a0a442b0f668a2cb38fd4c8a5972d1f76158',report['source'])
    ck('audit_pin',report['audit']['bytes']==8429 and report['audit']['sha256']=='f509cc7e4f193c129d03422fd416ca10a869d24edcea72c97c7c34eb4d42b58a',report['audit'])
    ck('seventeen_fourteen_five',[report[k] for k in ['original_binders','original_premises','conclusion_implications']]==[17,14,5],[17,14,5])
    for field in ['complete_source_type','complete_literal_audit_type','full_type','full_literal_type','public_telescope']:
        ck(field,report[field]==types[field] and isinstance(report[field],str) and report[field].startswith('\n'),hashlib.sha256(report[field].encode()).hexdigest())
    ck('no_new_premises',report['new_public_premises']==0 and report['retained_entire_prior_conclusion'] is True,0)
    ck('current_cone',report['scope']=={'accepted_inputs':54,'pending_inputs':0,'new_modules':1,'endpoints':1,'total_nodes':55,'project_edges':91,'standard_edges':5,'prospective_native_stages':3},report['scope'])
    ck('historical_cone',report['historical_source_scope']=={'accepted_inputs':51,'pending_inputs':3,'topology_unchanged':True,'historical_labels_preserved':True},report['historical_source_scope'])
    ck('independent_records',data['checks']==len(data['records'])==report['static_verification']['check_count']==500 and data['failed']==report['static_verification']['failed']==0 and all(x['passed'] for x in data['records']),500)
    ck('independent_unique_names',len({x['name'] for x in data['records']})==500,500)
    ck('author_records',report['author_reproduction']['check_count']==100 and report['author_reproduction']['complete_report_byte_exact'] is True,100)
    ck('no_native_or_control_admission',report['native_acceptance'] is False and report['control_approval'] is False,False)
    ck('no_proof_or_original_execution',all(report['execution'][k]==0 for k in ['Lean','native','model','controller','project_helper','Python_AST','original_endpoint','provider_acquisition','ref_updates']),report['execution'])
    ck('roles',report['independence']['current_source_author']=='Root' and report['independence']['current_source_reviewer']=='Audit' and report['independence']['current_repair_authorship'] is False,report['independence'])
    ck('actual_failed_aggregate_preserved',report['original_failure']['status']=='failed' and report['original_failure']['four_stage_returns']==[0,0,0,1] and report['original_failure']['recovery_sorryAx_rejected'] is True,report['original_failure']['status'])
    ck('historical_review_miss_preserved',report['historical_authority']['missed_output_collision_explicit'] is True,True)
    ck('bounded_complete_coverage',report['coverage']['current_candidate_paths']==12 and report['coverage']['current_distinct_complete_blob_reads']==11 and report['coverage']['additional_complete_saved_source_authority_bodies']==13 and report['coverage']['fresh_all_historical_body_read_claim'] is False,report['coverage'])
    ck('overall_status',report['overall_problem_status']=='UNDECIDED','UNDECIDED')
    for field in ['mathematical_review','types','exact_closure','api_bindings','inverse_and_actual_diagnostics']:
        pin=report[field];b=(root/pin['file']).read_bytes();ck('bound_'+field,len(b)==pin['bytes'] and hashlib.sha256(b).hexdigest()==pin['sha256'],pin['file'])
    failed=[r for r in rows if not r['passed']]
    return {'schema':1,'status':'PASS_REVIEW_SCHEMA' if not failed else 'FAIL_REVIEW_SCHEMA','checks':len(rows),'failed':len(failed),'records':rows}

if __name__=='__main__':
    result=verify(sys.argv[1]);data=(json.dumps(result,indent=2,ensure_ascii=False)+'\n').encode();Path(sys.argv[2]).write_bytes(data)
    print(json.dumps({'status':result['status'],'checks':result['checks'],'failed':result['failed'],'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest()}))
    if result['failed']:raise SystemExit(1)
