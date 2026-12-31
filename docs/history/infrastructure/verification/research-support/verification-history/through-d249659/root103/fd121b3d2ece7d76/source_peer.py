"""Bind the completed Root61415 source/API peer without re-executing it."""
import json

def normal(p):
    return {k:p.get(k,p.get('blob')) for k in ('bytes','sha256','git_blob')}

def verify_source_peers(C,W,exact,need):
    D=W/'peers/independent'
    m=json.loads((D/'path_map.json').read_bytes())
    r=json.loads((D/'report.json').read_bytes())
    need(m['schema']=='p196.root100.61415.independent-peer-map.v1' and r['schema']=='p196.root100.61415.independent-source-peer.v1','original peer schemas differ')
    need(m['status']==r['status']=='SOURCE_PEER_COMPLETE_NATIVE_PENDING','original source-only peer status changed')
    need(m['author']==r['author']=='issue_frontier' and m['reviewer']==r['reviewer']=='root','independent formal source roles differ')
    need(m['prior_mathematical_discussion_disclosed'] is True and r['independence_qualification']=='Root suggested377/7147 reuse and corrected the raw growing-family interpretation before Frontier authored this source. Root did not author its formal proof. This independent source/type/API review does not claim independence from the earlier mathematical discussion.','original independence qualification changed')
    need(m['static_checks']=={'passed':412,'failed':0} and r['passed']==412 and r['failed']==0,'original executed peer count differs')
    need(len(r['checks'])==412 and all(x['passed'] is True for x in r['checks']),'original source/API checks did not all pass')
    need(len(m['files'])==5 and {x['path'] for x in m['files']}=={'check_peer.py','assessments.json','report.json','public_types.json','expanded_predicates.json'},'complete peer payload set differs')
    for x in m['files']:
        exact((D/x['path']).read_bytes(),x)
        need(x['whole_readback_exact'] is True,'original peer payload custody incomplete')
    assessments=json.loads((D/'assessments.json').read_bytes())
    need(assessments==r['assessments'] and len(assessments)==m['substantive_assessments']==16 and all(set(x)=={'claim','assessment'} and x['claim'] and x['assessment'] for x in assessments),'complete substantive assessments differ')
    need(m['provider_count']==99 and m['node_count']==100 and m['actual_provider_import_edges']==r['provider_import_edges']==164,'original source graph accounting differs')
    need(m['source_packet']=='67551ff2d8d3aeec9216c3822d4f5c1e40e62de4' and m['source']=='87adec89381bc13888e81407c2734066297689f1' and m['audit']=='75b17518ade17e4ce22b83523ed89c5f1a67a32d' and m['plan']=='7168119bd24750d65a999ae7d2645c42a92b33ad','original selected packet identity differs')
    t=C['targets'][0]
    need(t['module']=='P196.Direct196Overflow.BSixFourteenFifteenReturn','reviewed target differs')
    for key in ('source','audit'):
        need(normal(r[key])==normal(t[key]) and r[key]['git_blob']==m[key],'reviewed complete '+key+' differs')
    exact((W/'input/source_packet/dependency_plan.json').read_bytes(),r['plan'])
    need(r['plan']['git_blob']==m['plan'],'reviewed whole plan differs')
    plan=json.loads((W/'input/source_packet/dependency_plan.json').read_bytes())
    need((plan['target']['full_theorem_assertions'],plan['target']['definition_signatures'],plan['target']['definition_body_assertions'],plan['target']['axiom_endpoint_count'])==(2,2,2,4),'reviewed full theorem/predicate accounting differs')
    types=json.loads((D/'public_types.json').read_bytes())
    bodies=json.loads((D/'expanded_predicates.json').read_bytes())
    need(set(types)=={'previous_fifteen_eight_seven_family','previous_six_fourteen_fifteen'} and set(bodies)=={'FifteenEightSevenFamilyEarlierAt','SixFourteenFifteenEarlierAt'},'complete reviewed declarations differ')
    need(all(m[k]==0 for k in ('native_actions','provider_replays','provider_object_reads')) and all(r[k]==0 for k in ('native_actions','provider_object_reads','provider_rebuilds','provider_replays','transition_queries')),'original source-peer action boundary changed')
    need(r['qualification']=='Source/API review only. Exact Lean elaboration and kernel acceptance remain pending. No source repair or stronger width8 claim is made.','source-only peer qualification changed')
