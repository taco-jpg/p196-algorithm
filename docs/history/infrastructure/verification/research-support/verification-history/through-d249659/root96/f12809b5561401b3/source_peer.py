"""Bind the completed independent1339/23 peer without re-running mathematical review."""
import json
def normal(p):return {k:p[k] for k in ('bytes','sha256','git_blob')}
def verify_source_peers(C,W,exact,need):
    mp=W/'peers/44/path_map.json';rp=W/'peers/44/review.json'
    need(C['source_author']=='/root' and C['source_peer_authors']==['/root/lean_environment'],'candidate/reviewer identities differ')
    m=json.loads(mp.read_bytes());r=json.loads(rp.read_bytes())
    need(m['status']==r['status']=='SOURCE_API_REVIEW_PASS_NATIVE_PENDING','completed peer status differs')
    need(m['reviewer']==r['reviewer']=='/root/lean_environment' and m['source_author']==r['candidate_author']=='/root','independent roles differ')
    need(m['candidate_authorship'] is False and m['candidate_repair_authorship'] is False and r['reviewer_candidate_authorship'] is False and r['reviewer_candidate_repair_authorship'] is False,'reviewer authored candidate')
    need(m['checks']==dict(passed=1339,failed=0) and (r['checks_passed'],r['checks_failed'])==(1339,0) and len(r['checks'])==1339 and all(x['passed'] is True for x in r['checks']),'completed source checks differ')
    need(m['unresolved_findings']==r['unresolved_findings']==[] and m['mathematical_assessments']==len(r['mathematical_assessments'])==23 and all(x['status']=='PASS' for x in r['mathematical_assessments']),'completed mathematics or empty findings differ')
    need((m['full_theorem_assertions'],m['definition_signatures'],m['definition_body_assertions'])==(2,1,1),'complete API accounting differs')
    need((m['providers'],m['nodes'],m['standard_roots'])==(127,128,['Lean','Std']) and (r['provider_count'],r['graph_node_count'])==(127,128),'reviewed graph differs')
    for k in ('native_actions','candidate_edits','accepted_provider_rebuilds','accepted_provider_replays','original_transition_queries','finite_orbit_enumeration'):
        need(m[k]==r[k]==0,'review invoked proof work')
    need(len(m['payloads'])==m['total_payloads']==17 and m['unique_payloads']==16,'complete peer packet differs')
    for e in m['payloads']:exact((W/'peers/44'/e['path']).read_bytes(),e)
    packet=json.loads((W/'input/source_packet/packet_map.json').read_bytes())
    need(packet['status']=='SOURCE_ONLY_NATIVE_UNCALLED' and packet['source_author']=='/root' and len(packet['payloads'])==6,'original author packet changed')
    for e in packet['payloads']:exact((W/'input/source_packet'/e['path'].rsplit('/',1)[1]).read_bytes(),e)
    exact((W/'input/source_packet/packet_map.json').read_bytes(),m['author_packet_map'])
    exact((W/'input/source_packet/dependency_plan.json').read_bytes(),m['dependency_plan'])
    t=C['targets'][0]
    for k,rel,bodykey in (('source',t['source_path'],'source_complete'),('audit',t['audit_path'],'audit_complete')):
        b=(W/rel).read_bytes();exact(b,m[k]);exact(b,r[k])
        need(normal(t[k])==normal(m[k])==normal(r[k]) and b.decode()==r[bodykey],'complete reviewed source/audit differs')
    need(t['endpoints']==m['axiom_endpoints']==r['axiom_endpoints'],'three exact endpoints differ')
