"""Exact existing whole-source peer binding; no mathematical peer or native rerun."""
from pathlib import Path
import hashlib,json,re
MAP='85bc63d1679daf6dca21c13e1683c0ef2aada89f'
SOURCE='5e5ee114fb98b5bb3199ec2b6718b95f5d4aaeb3'
AUDIT='f02d2dc8c4deb6e7bf22b4966f872fd5ab41ff22'
PLAN='4db571c6e23f5458fce0836e18d005653b41fb87'
REPORT='2aa585c1d09e69fcb7cad03e15ece7991f15252f'
NAMESPACE='Direct196Overflow.BSixTenFiveFourthReturn'
THEOREMS=('refine_six_ten_five_fourth','previous_six_ten_five_fourth','refine_thirteen_zero_eleven_fourth','previous_thirteen_zero_eleven_fourth')
DEFINITIONS=('SixTenFiveFourthAt','ThirteenZeroElevenFourthAt')
def gid(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def verify_source_peers(C,W,exact,need):
    W=Path(W);D=W/'peers/independent'
    def required(ok,message):
        need(bool(ok),message)
        if not ok:raise ValueError(message)
    raw=(D/'path_map.json').read_bytes();required(gid(raw)==MAP,'exact whole peer map changed')
    m=json.loads(raw)
    required(m['status']=='PASS_SOURCE_REVIEW_NATIVE_PENDING' and m['reviewer']=='/root/issue_frontier' and m['candidate_author']=='/root','independent source peer roles/status changed')
    required(m['static_checks']=={'passed':1120,'failed':0} and m['mathematical_api_assessments']==18 and m['findings']==0,'original whole peer result changed')
    required(len(m['files'])==m['payload_count']==8 and len({x['path'] for x in m['files']})==8,'whole peer file inventory changed')
    for f in m['files']:
        required('/' not in f['path'] and '..' not in f['path'],'peer file path escapes owned folder')
        exact((D/f['path']).read_bytes(),f)
    raw=(D/'review.json').read_bytes();required(gid(raw)==REPORT,'whole source report changed');r=json.loads(raw)
    required(r['status']=='PASS_SOURCE_REVIEW_NATIVE_PENDING' and r['reviewer']==m['reviewer'] and r['candidate_author']==m['candidate_author'],'whole report roles/status changed')
    required(r['candidate']==m['candidate'] and r['findings']==[],'whole report candidate or empty findings changed')
    required(r['coverage']==dict(complete_source=True,complete_audit=True,full_theorems=4,predicate_signatures=2,predicate_body_assertions=2,axiom_endpoint_commands=6,whole_parent_inverses=2,accepted_provider_rows=130,pending_parent_rows=2,graph_nodes=133,fresh_supplier_source_reads=3,reused_prior_whole_source_observations=127,executed_static_checks=1120,failed_static_checks=0,mathematical_api_assessments=18),'whole peer coverage changed')
    required(len(r['assessments'])==18 and all(x['status']=='NO_FINDING' for x in r['assessments']),'complete independent assessments changed')
    required(r['independence']['candidate_author_participation'] is False and r['independence']['disclosed_prior_work'],'supplier authorship disclosure missing')
    checks=json.loads((D/'checks.json').read_bytes())
    required(checks['status']=='STATIC_CHECKS_PASS_NATIVE_PENDING' and checks['passed']==1120 and checks['failed']==0 and len(checks['checks'])==1120 and all(x['pass'] is True for x in checks['checks']),'complete original static-check array changed')
    correction=json.loads((D/'reviewer_matcher_correction.json').read_bytes())
    required(correction==r['reviewer_only_correction'] and correction['candidate_changed'] is False and correction['initial_passed']==1119 and correction['initial_failed']==1,'reviewer-only matcher history changed')
    required(all(r['native_boundary'][k]==0 for k in ('candidate_native_actions','accepted_proof_replays','provider_object_bytes_read','provider_restorations','original_transition_queries')) and r['native_boundary']['new_acceptance_claim'] is False,'source peer native boundary changed')
    required(len(C['targets'])==1 and C['targets'][0]['module']=='P196.Direct196Overflow.BSixTenFiveFourthReturn','selected target changed')
    t=C['targets'][0]
    src=(W/t['source_path']).read_bytes();aud=(W/t['audit_path']).read_bytes();plan=(W/'input/source_packet/dependency_plan.json').read_bytes()
    for body,key,pin in ((src,'source',SOURCE),(aud,'audit',AUDIT),(plan,'plan',PLAN)):
        required(gid(body)==pin,'exact reviewed '+key+' changed');exact(body,r['candidate'][key])
    source=src.decode();audit=aud.decode();p=json.loads(plan)
    required(p['status']=='SOURCE_ONLY_WITH_TWO_PENDING_PARENTS' and len(p['accepted_providers'])==130 and len(p['pending_parents'])==2,'frozen source status was rewritten')
    required(tuple(re.findall(r'^theorem (\w+)',source,re.M))==THEOREMS and tuple(re.findall(r'^def (\w+)',source,re.M))==DEFINITIONS,'complete public declaration inventory changed')
    full=json.loads((D/'public_types_and_inverses.json').read_bytes())
    required(tuple(full['public_types'])==THEOREMS and tuple(full['predicate_inverses'])==DEFINITIONS,'whole peer public-type inventory changed')
    for name in THEOREMS:
        e=full['public_types'][name]
        match=re.search(r'^theorem '+name+r'\b([\s\S]*?)\s*:=',source,re.M)
        required(match is not None and match.group(0).rsplit(':=',1)[0].rstrip()==e['source_header'],'whole public theorem type changed '+name)
        required(audit.count(e['full_audit_assertion'])==1,'whole theorem assertion absent '+name)
    parent=(W/'input/source_packet/reference/13011/source.lean').read_text()
    def body(text,name):
        match=re.search(r'^def '+name+r'\b[^\n]*:=\n([\s\S]*?)(?=\n(?:theorem |def |/\*|/--|#print )|\Z)',text,re.M)
        required(match is not None,'complete predicate not found '+name)
        return match.group(1).strip()
    for name in DEFINITIONS:
        e=full['predicate_inverses'][name]
        rhs=body(source,name)
        required(rhs==e['expanded_new_rhs'],'whole selected predicate body changed '+name)
        required(body(parent,e['old_definition'])==e['whole_old_rhs'].strip() and e['whole_old_rhs']==e['reconstructed_old_rhs'] and e['old_selected_body']==e['selected_body'],'whole retained parent predicate inverse changed '+name)
        signature='#check ('+NAMESPACE+'.'+name+' : Nat → Nat → (Nat → Nat) → Prop)'
        required(audit.count(signature)==1,'full predicate signature absent '+name)
        assertion='example (t n : Nat) (d : Nat → Nat) :\n  '+NAMESPACE+'.'+name+' t n d =\n  ('+rhs+') := rfl'
        required(audit.count(assertion)==1,'complete rfl predicate body absent '+name)
    eps=[NAMESPACE+'.'+x for x in THEOREMS+DEFINITIONS]
    required(re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',source,re.M)==eps==re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',audit,re.M),'all six exact axiom endpoints changed')
    required(t['full_theorem_assertions']==4 and t['definition_signatures']==t['definition_body_assertions']==2 and t['endpoints']==eps,'current full4/two-predicate accounting changed')
    return dict(status='EXACT_EXISTING_6105_PEER_BOUND',original_static_checks=1120,original_assessments=18,new_mathematical_peer=False,native_actions=0)
