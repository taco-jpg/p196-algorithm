"""Bind the unchanged whole peer and exact private112-byte repair; no proof action."""
from pathlib import Path
import copy,hashlib,importlib.util,json,sys
sys.dont_write_bytecode=True
def verify_source_peers(C,W,exact,need):
    W=Path(W);D=W/'peers/scalar_delta';S=W/'input/source_packet';R=W/'input/selected_repair';F=W/'input/failed_v1'
    plan=json.loads((S/'dependency_plan.json').read_bytes());old=(S/'BThreeSevenSevenNineReturn.lean').read_bytes()
    original=copy.deepcopy(C);original['targets'][0]['source_path']='input/source_packet/BThreeSevenSevenNineReturn.lean';original['targets'][0]['source']=plan['target']['source']
    exact((W/'reference/source_peer.v1.py').read_bytes(),C['source_delta']['original_source_peer'])
    spec=importlib.util.spec_from_file_location('unchanged_3779_v1_source_peer',W/'reference/source_peer.v1.py');module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    original_result=module.verify_source_peers(original,W,exact,need)
    need(original_result==dict(status='EXACT_COMPLETE_SOURCE_PEER_BOUND',passed=901,assessments=20,native_actions=0),'literal original whole peer result differs')
    selected=C['targets'][0];src=(W/selected['source_path']).read_bytes();aud=(W/selected['audit_path']).read_bytes()
    m=json.loads((D/'path_map.json').read_bytes());r=json.loads((D/'review.json').read_bytes());assessments=json.loads((D/'assessments.json').read_bytes())
    need(m['status']==r['status']=='PASS_SOURCE_ONLY_UNCOMPILED' and m['reviewer']==r['reviewer']=='/root/lean_environment' and m['author']==r['author']=='/root','delta independent roles or status differ')
    need(m['passed_checks']==r['passed_checks']==41 and m['failed_checks']==r['failed_checks']==0 and m['unresolved_findings']==0 and r['unresolved_findings']==[],'completed delta findings differ')
    need(len(r['checks'])==41 and all(x['passed'] is True for x in r['checks']),'delta complete check array differs')
    need(m['semantic_assessment_count']==r['semantic_assessment_count']==len(assessments)==8 and r['semantic_assessments']==assessments and all(x['result']=='PASS' for x in assessments),'complete delta assessments differ')
    need({x['relative_path'] for x in m['payloads']}=={'review.py','review.json','assessments.json','review_input.json'},'delta peer inventory differs')
    for row in m['payloads']:exact((D/row['relative_path']).read_bytes(),row)
    for record in (m,r):
        exact(src,record['selected_source']);exact(aud,record['selected_audit'])
        need(record['original_whole_peer']=='f51e13af8d7d3b2fa64c4db97ac01bce3c80965d' and record['repair_record']=='c855e214e40119300d309a0f5dfa7eae560cbebf','original whole peer or author repair binding differs')
        need(record['native_actions']==record['candidate_edits']==record['provider_replays']==0,'delta action boundary differs')
    exact(old,r['old_source']);repair=json.loads((R/'repair.json').read_bytes())
    exact(old,repair['old_source']);exact(src,repair['new_source']);exact(aud,repair['audit'])
    before=b'  change (E+c)/10=f at reverse\n  omega\n'
    after='  change (E+c)/10=f at reverse\n  rcases (show j=0 ∨ j=1 by omega) with rfl | rfl <;>\n    rcases (show f=0 ∨ f=1 by omega) with rfl | rfl <;> omega\n'.encode()
    need(repair['exact_change']['before'].encode()==before and repair['exact_change']['after'].encode()==after,'independent exact112-byte selection differs')
    need(old.count(before)==src.count(after)==1 and old.replace(before,after,1)==src and src.replace(after,before,1)==old and len(src)-len(old)==112,'whole source forward/inverse differs')
    need(aud==(S/'BThreeSevenSevenNineReturn.full2.audit.lean').read_bytes(),'whole original audit differs')
    cut=b'\ndef ThreeSevenSevenNineEarlierAt '
    need(old[old.index(cut):]==src[src.index(cut):],'whole predicate and public proof suffix differs')
    inputs=json.loads((D/'review_input.json').read_bytes())
    need(inputs['old_source'].encode()==old and inputs['selected_source'].encode()==src and inputs['audit'].encode()==aud and inputs['repair']==repair,'complete delta review input differs')
    outcome=json.loads((F/'outcome.json').read_bytes());action=json.loads((F/'strict-build.json').read_bytes());log=(F/'strict-build.log').read_bytes()
    need(outcome==inputs['failed_outcome'] and action==inputs['failed_action'] and log.decode()==inputs['failed_log'],'original measured failure bodies differ')
    need(outcome['status']=='FAILED_PRESERVED' and len(outcome['actions'])==1 and outcome['actions'][0]==action and action['name']=='strict-build' and action['status']=='failed' and action['exit_code']==1,'original actual failure classification differs')
    need(hashlib.sha256(log).hexdigest()==action['log_sha256']=='12c857b5ab7d1b425855af4d454bd3b72c84651326309d79b10938252bb08607','original failed log differs')
    need(outcome['source']['git_blob']==repair['old_source']['git_blob'] and outcome['audit']['git_blob']==repair['audit']['git_blob'],'failure subject differs')
    need(C['source_delta']['original_failure_packet']=='4a8ae80f0265c8246e1124bcae319223c1c7f375' and C['source_delta']['original_control_capsule']=='e02a0cdbac680f52c45cd302d70a6824fc8e2bb1','original failure/control custody differs')
    for name in ('repair_record','delta_peer_map','delta_peer_report','original_source_peer','original_failed_outcome','original_failed_action','original_failed_log'):
        p=C['source_delta'][name];exact((W/p['relative_path']).read_bytes(),p)
    return dict(status='EXACT_COMPLETE_SOURCE_PEER_AND_PRIVATE_DELTA_BOUND',original_passed=901,original_assessments=20,delta_passed=41,delta_assessments=8,native_actions=0)
