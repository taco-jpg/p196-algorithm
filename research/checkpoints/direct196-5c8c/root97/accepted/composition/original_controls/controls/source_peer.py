"""Bind Root's completed479/12 independent review; no mathematical review is rerun."""
import json

def normal(p):
    return {k:p[k] for k in ('bytes','sha256','git_blob')}

def verify_source_peers(C,W,exact,need):
    m=json.loads((W/'peers/root/path_map.json').read_bytes())
    r=json.loads((W/'peers/root/review.json').read_bytes())
    packet=json.loads((W/'input/source_packet/packet_map.json').read_bytes())
    need(C['source_author']==m['source_author']==r['source_author']==packet['author']=='/root/lean_environment/retained169_scope_check','literal candidate authorship differs')
    need(C['source_peer_authors']==['/root'] and m['reviewer']==r['reviewer']=='/root','completed independent reviewer differs')
    need(m['status']==r['status']=='SOURCE_API_PASS_NATIVE_PENDING','completed review status differs')
    need((m['passed'],m['failed'],r['passed'],r['failed'])==(479,0,479,0),'completed479/0 review differs')
    need(len(r['checks'])==479 and all(x['passed'] is True for x in r['checks']),'completed review checks differ')
    need(m['mathematical_scope_assessments']==len(r['mathematical_scope_assessments'])==12 and all(isinstance(x,str) and bool(x) for x in r['mathematical_scope_assessments']),'complete12 semantic assessments differ')
    need((r['full_theorem_assertions'],r['definition_signatures'],r['definition_body_assertions'],r['axiom_endpoint_count'])==(2,2,2,4),'reviewed full API accounting differs')
    need((r['provider_count'],r['p196_graph_nodes'])==(129,130),'reviewed minimal graph differs')
    need(m['native_actions']==r['native_actions']==r['accepted_dependency_rebuilds']==r['accepted_dependency_replays']==0,'source review invoked proof work')
    need(r['p196_status']=='UNDECIDED' and isinstance(r['role_disclosure'],str) and bool(r['role_disclosure']),'review qualification differs')
    need(len(m['payloads'])==3,'complete Root peer packet differs')
    for e in m['payloads']:
        exact((W/'peers/root'/e['path']).read_bytes(),e)
    need(packet['status']=='SOURCE_ONLY_UNCOMPILED' and packet['independent_review'] is False and packet['independent_peer']=='PENDING','original author status was rewritten')
    need(len(packet['payloads'])==33 and (packet['full_theorem_assertions'],packet['definition_signatures'],packet['definition_body_equalities'],packet['axiom_endpoints'])==(2,2,2,4),'complete author packet differs')
    for e in packet['payloads']:
        exact((W/'input/source_packet'/e['path']).read_bytes(),e)
    exact((W/'input/source_packet/packet_map.json').read_bytes(),r['packet'])
    exact((W/'input/source_packet/dependency_plan.json').read_bytes(),r['dependency_plan'])
    need(m['plan_git']==r['dependency_plan']['git_blob']=='f9689817077cd4fe8a78a850c9e7f2fac1f8ae42','reviewed author plan differs')
    t=C['targets'][0]
    for k,rel in (('source',t['source_path']),('audit',t['audit_path'])):
        b=(W/rel).read_bytes();exact(b,r[k]);exact(b,packet[k])
        need(normal(t[k])==normal(r[k])==normal(packet[k]) and m[k+'_git']==r[k]['git_blob'],'complete reviewed '+k+' differs')
    ns='Direct196Overflow.BFifteenEightSixteenSixteenReturn.'
    need(t['theorem_endpoints']==[ns+x for x in packet['public_theorems']] and t['definition_endpoints']==[ns+x for x in packet['predicates']],'reviewed theorem/predicate inventory differs')
