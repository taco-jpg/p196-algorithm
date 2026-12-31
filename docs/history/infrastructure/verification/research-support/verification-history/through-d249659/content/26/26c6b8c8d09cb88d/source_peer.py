"""Bind the completed independent89/16 source peer; no mathematical review rerun."""
import json
def normal(p):return {k:p[k] for k in ('bytes','sha256','git_blob')}
def verify_source_peers(C,W,exact,need):
    root=W/'peers/frontier'
    m=json.loads((root/'path_map.json').read_bytes())
    r=json.loads((root/'review.json').read_bytes())
    checks=json.loads((root/'checks.json').read_bytes())
    inp=json.loads((root/'checks.input.json').read_bytes())
    need(C['source_author']=='/root' and C['source_peer_authors']==['/root/issue_frontier'],'candidate/reviewer identities differ')
    need(m['schema']=='p196.thirteen-zero-two.peer-map.v1' and m['status']==r['status']=='PASS_SOURCE_REVIEW_PENDING_ROOT_NATIVE','completed peer status differs')
    need(r['reviewer']=='/root/issue_frontier' and r['source_author']=='/root','independent roles differ')
    need(r['independence']['candidate_authorship'] is False and r['independence']['candidate_edit'] is False,'reviewer authored or edited candidate')
    need(m['counts']==dict(executed_static_checks=89,static_failures=0,substantive_assessments=16,unresolved_findings=0,full_theorem_assertions=3,axiom_endpoints=3,provider_count=127,p196_node_count=128),'completed peer accounting differs')
    need(r['summary']==dict(executed_static_checks=89,static_failures=0,substantive_assessments=16,remaining_findings=[],public_theorems=3,public_definitions=0,full_type_assertions=3,axiom_endpoints=3,provider_count=127,p196_nodes=128),'complete report accounting or empty findings differ')
    need((checks['passed'],checks['failed'],len(checks['checks']))==(89,0,89) and all(x['passed'] is True for x in checks['checks']),'completed static checks differ')
    need(len(r['assessments'])==16 and all(x['result']=='PASS_SOURCE_REVIEW' for x in r['assessments']),'completed semantic assessments differ')
    need(all(v==0 for v in m['actions'].values()) and all(v==0 for v in r['actions'].values()),'source review invoked candidate/provider action')
    for k in ('native_actions','transition_queries','provider_rebuilds','provider_replays','candidate_edits'):
        need(checks[k]==0,'static checker action count differs')
    need(m['payload_count']==len(m['files'])==4 and sum(e['bytes'] for e in m['files'])==m['payload_bytes'],'complete peer packet differs')
    need({e['path'] for e in m['files']}=={'review.json','checks.js','checks.input.json','checks.json'},'peer payload set differs')
    for e in m['files']:exact((root/e['path']).read_bytes(),e)
    packet=json.loads((W/'input/source_packet/packet_map.json').read_bytes())
    need(packet['status']=='SOURCE_ONLY_NATIVE_UNCALLED' and packet['source_author']=='/root' and len(packet['payloads'])==5,'candidate intake differs')
    for e in packet['payloads']:exact((W/'input/source_packet'/e['path'].rsplit('/',1)[-1]).read_bytes(),e)
    t=C['targets'][0]
    need(t['module']==r['candidate_module']=='P196.Direct196Overflow.BThirteenZeroTwoExclusion','reviewed module differs')
    for k,rel in (('source',t['source_path']),('audit',t['audit_path'])):
        b=(W/rel).read_bytes()
        exact(b,m['candidate'][k]);exact(b,r['candidate_pins'][k]);exact(b,inp['candidate_pins'][k])
        need(normal(t[k])==normal(m['candidate'][k])==normal(r['candidate_pins'][k]),'reviewed target pin differs')
        need(b.decode()==inp['candidate'][k],'whole reviewed target body differs')
    plan=(W/'input/source_packet/dependency_plan.json').read_bytes()
    exact(plan,m['candidate']['dependency_plan']);exact(plan,r['candidate_pins']['plan']);exact(plan,inp['candidate_pins']['plan'])
    need(plan.decode()==inp['candidate']['plan'],'whole reviewed plan differs')
    old=(W/'input/retained127_root44_plan.json').read_bytes()
    exact(old,inp['old_plan_pin']);need(old.decode()==inp['old_plan'],'whole retained provider plan differs')
    providers=json.loads(plan)['providers']
    need(len(inp['references'])==7,'complete defining-source set differs')
    for name,e in inp['references'].items():
        b=e['source'].encode()
        exact(b,e['pin']);exact(b,providers[name]['source'])
        need(b==(W/'stage/sources'/('/'.join(name.split('.'))+'.lean')).read_bytes(),'reviewed API defining source differs')
    need(t['endpoints']==json.loads(plan)['target']['theorem_endpoints'] and t['definition_endpoints']==[],'full3/no-predicate API differs')

