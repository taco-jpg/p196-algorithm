"""Bind the original473/0+22 independent352 review without re-execution."""
import json
def normal(p):return {k:p.get(k,p.get('blob')) for k in ('bytes','sha256','git_blob')}
def verify_source_peers(C,W,exact,need):
    D=W/'peers/independent';m=json.loads((D/'path_map.json').read_bytes());r=json.loads((D/'review.json').read_bytes());raw=json.loads((D/'static_checks.json').read_bytes())
    need(m['schema']=='p196.352bound.independent-peer.map.v1' and r['schema']=='p196.352bound.independent-source-peer.v1','peer schemas differ')
    need(m['status']==r['status']=='PASS_SOURCE_API_SCOPE_NATIVE_PENDING','peer status differs')
    need(m['source_author']==r['source_author']=='/root' and m['reviewer']==r['reviewer']=='/root/lean_environment/retained169_scope_check' and r['reviewer_authored_candidate'] is False,'peer authorship differs')
    need(m['passed']==r['passed']==raw['passed']==473 and m['failed']==r['failed']==raw['failed']==0,'actual original peer result differs')
    need(r['checks']==raw['checks'] and len(r['checks'])==473 and all(c['passed'] is True for c in r['checks']),'complete original checks differ')
    need(r['findings']==[] and m['assessment_count']==r['assessment_count']==len(r['assessments'])==22 and all(a['result']=='PASS' for a in r['assessments']),'whole source/API assessment differs')
    need(len(m['payloads'])==len({x['name'] for x in m['payloads']})==154 and m['whole_readback_each_payload'] is True,'peer inventory differs')
    for f in m['payloads']:exact((D/f['name']).read_bytes(),f)
    t=C['targets'][0];need(m['module']==r['module']==t['module'],'peer selected module differs')
    for k in ['source','audit']:need(normal(m[k])==normal(r[k])==normal(t[k]),'peer exact '+k+' differs')
    exact((W/'input/source_packet/dependency_plan.json').read_bytes(),m['dependency_plan'])
    exact((W/'input/source_packet/path_map.json').read_bytes(),m['author_map'])
    need(r['graph']==raw['graph']==dict(providers=124,nodes=125,provider_edges=195,provider_p196_edges=192,total_edges=199,total_p196_edges=195),'graph counts differ')
    need(all(r['execution'][k]==0 for k in ['lean_invocations','checker_native_invocations','provider_rebuilds','provider_replays','provider_object_reads','local_source_or_context_mutations']),'peer executed proof or modified source')
