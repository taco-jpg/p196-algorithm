"""Retain the completed89/16 whole peer and bind the separate55/7 exact private-rfl delta."""
import copy,json
from original_source_peer import verify_source_peers as original_verify
def normal(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))
def verify_source_peers(C,W,exact,need):
    need(C['source_peer_authors']==['/root/issue_frontier','/root/lean_environment/retained169_scope_check'],'whole/delta reviewer roles differ')
    oldC=copy.deepcopy(C);oldC['source_peer_authors']=['/root/issue_frontier']
    oldsource=W/'input/source_packet/BThirteenZeroTwoExclusion.lean'
    original_plan=json.loads((W/'input/source_packet/dependency_plan.json').read_bytes())
    oldC['targets'][0]['source_path']='input/source_packet/BThirteenZeroTwoExclusion.lean'
    oldC['targets'][0]['source']=original_plan['target']['source']
    original_verify(oldC,W,exact,need)
    binding=json.loads((W/'input/source_delta_binding.json').read_bytes())
    for e in [binding['map']]+binding['files']:exact((W/e['relative_path']).read_bytes(),e)
    m=json.loads((W/binding['map']['relative_path']).read_bytes())
    r=json.loads((W/binding['report']['relative_path']).read_bytes())
    need(m['status']==r['status']=='PASS_NARROW_DELTA_SOURCE_ONLY','completed delta status differs')
    need(m['reviewer']==r['reviewer']=='/root/lean_environment/retained169_scope_check' and m['source_author']==m['repair_author']==r['source_author']==r['repair_author']=='/root','delta independence differs')
    expected=dict(executed_static_checks=55,static_failures=0,substantive_assessments=7,whole_input_bodies=13,whole_input_bytes=1460898,full_theorem_assertions=3,predicate_signatures=0,predicate_bodies=0,axiom_endpoints=3,providers=127,p196_nodes=128)
    need({k:m['counts'][k] for k in expected}==r['summary']==expected,'delta scope accounting differs')
    need(len(r['check_result']['checks'])==55 and all(x['pass'] is True for x in r['check_result']['checks']) and r['check_result']['failures']==[],'delta checks differ')
    need(r['findings']==[] and len(r['assessments'])==7,'delta findings or assessments differ')
    need(m['original_whole_peer']['map_git_blob']=='a6ac6e72fcb6be2f750c97d7fcefc4383254d82c' and m['original_whole_peer']['report_git_blob']=='9c506b2a9bf965c2b82e28ce2edab042bf1d5e40' and m['original_whole_peer']['repeated'] is False,'original mathematical peer not retained')
    for key in ('native_calls','checker_or_kernel_calls','accepted_proof_replays','provider_rebuilds','host_calls','candidate_mutations'):need(r['limits'][key]==0,'delta review performed prohibited action')
    need(r['limits']['whole_mathematical_review_repeated'] is False and r['limits']['claimed_retry_acceptance'] is False,'delta acceptance qualification differs')
    need(len(m['files'])==m['counts']['payloads']==17,'complete delta packet differs')
    for e in m['files']:exact((W/'peers/delta'/e['path']).read_bytes(),e)
    t=C['targets'][0];source=(W/t['source_path']).read_bytes();audit=(W/t['audit_path']).read_bytes();old=oldsource.read_bytes()
    for p in (m['candidate']['source'],r['source']['selected'],t['source']):exact(source,p)
    for p in (m['candidate']['audit'],r['audit'],t['audit']):exact(audit,p)
    exact(old,r['source']['original'])
    before=b'  rw [sourceA,sourceB,A1,B12]\n';after=before+b'  rfl\n'
    need(old.count(before)==1 and source==old.replace(before,after,1) and source.count(after)==1 and source.replace(after,before,1)==old and len(source)==len(old)+6,'exact six-byte private proof inverse differs')
    planbody=(W/'input/repair/selected_plan.json').read_bytes();plan=json.loads(planbody)
    exact(planbody,m['candidate']['dependency_plan']);exact(planbody,r['plans']['selected'])
    for key in ('providers','topological_order','full_graph_order','runtime','runtime_manifest','limits','allowed_axioms','standard_roots'):
        need(plan[key]==original_plan[key],'unchanged provider/runtime/graph field differs '+key)
    need({k:v for k,v in plan['target'].items() if k!='source'}=={k:v for k,v in original_plan['target'].items() if k!='source'},'public target fields changed')
    need(normal(plan['target']['source'])==normal(t['source']),'selected plan source differs')
    repair=json.loads((W/'input/repair/repair.json').read_bytes())
    exact(source,repair['selected_source']);exact(old,repair['original_source']);exact(audit,repair['unchanged_audit']);exact(planbody,repair['selected_plan'])
    for key,path in [('original_failure','outcome.json'),('original_strict_action','strict-build.json'),('original_strict_log','strict-build.log')]:exact((W/'input/original_failure'/path).read_bytes(),repair[key])
    failure=json.loads((W/'input/original_failure/outcome.json').read_bytes());action=json.loads((W/'input/original_failure/strict-build.json').read_bytes())
    need(failure['status']=='FAILED_PRESERVED' and failure['module']==t['module'] and failure['actions']==[action] and action['name']=='strict-build' and action['exit_code']==1 and action['status']=='failed','original failed action qualification differs')
    need(action['log_sha256']==repair['original_strict_log']['sha256'] and len(failure['actions'])==1,'original strict log or gate count differs')

