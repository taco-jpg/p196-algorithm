"""Bind the completed independent13911 source peer; do not re-execute it."""
import json
def normal(p):return {k:p.get(k,p.get('blob')) for k in ('bytes','sha256','git_blob')}
def verify_source_peers(C,W,exact,need):
    D=W/'peers/independent'
    m=json.loads((D/'path_map.json').read_bytes())
    r=json.loads((D/'review.json').read_bytes())
    need(m['schema']=='p196.thirteen-nine-eleven.independent-peer-map.v1' and r['schema']=='p196.thirteen-nine-eleven.independent-source-api-peer.v1','original peer schemas differ')
    need(m['status']==r['status']==r['check_result']['status']=='PASS_SOURCE_API_SCOPE','original peer status differs')
    need(m['source_author']==r['source_author']=='/root/issue_frontier' and m['mathematical_contributor']==r['mathematical_contributor']=='/root' and m['reviewer']==r['reviewer']=='/root/lean_environment/retained169_scope_check','independent roles differ')
    need(m['source_findings']==0 and r['source_findings']==[] and m['nonblocking_metadata_notes']==0 and r['metadata_notes']==[],'original peer has unresolved finding')
    need(len(m['files'])==165 and len({x['relative_path'] for x in m['files']})==165,'complete peer payload map differs')
    for x in m['files']:exact((D/x['relative_path']).read_bytes(),x)
    s=r['summary']
    need((s['executed_static_checks'],s['static_failures'],s['whole_input_bodies'],s['provider_source_bodies'],s['actual_p196_import_edges'],s['substantive_assessments'])==(380,0,160,124,194,24),'whole original peer counts differ')
    need((s['full_theorem_assertions'],s['predicate_signatures'],s['predicate_bodies'],s['axiom_endpoints'],s['providers'],s['p196_nodes'])==(1,1,1,2,124,125),'complete reviewed API or graph count differs')
    need(len(r['check_result']['checks'])==380 and all(x['passed'] is True for x in r['check_result']['checks']) and r['check_result']['failures']==[],'original executed checks do not all pass')
    assessments=json.loads((D/'assessments.json').read_bytes())
    need(r['assessments']==assessments and len(assessments)==24 and all(x['result'].startswith('PASS') for x in assessments),'complete substantive assessments differ')
    need(m['candidate']==r['candidate'],'original peer candidate pins differ')
    t=C['targets'][0]
    need(m['candidate']['module']==t['module'],'reviewed target differs')
    for k in ('source','audit'):need(normal(m['candidate'][k])==normal(t[k]),'reviewed complete '+k+' differs')
    exact((W/'input/source_packet/dependency_plan.json').read_bytes(),m['candidate']['plan'])
    exact((W/'input/source_packet/path_map.json').read_bytes(),m['candidate']['original_author_map'])
    need(r['provenance']['original_author_status_retained'] and r['provenance']['original_author_checks_not_claimed_as_independent'] and r['provenance']['accepted_helpers_assigned_zero_new_mathematical_credit'] and r['provenance']['original_historical_three_gate_fields_unchanged'],'peer qualification changed')
    a=r['check_result']['actions']
    need(all(a[k]==0 for k in ('native_calls','accepted_proof_replays','provider_rebuilds','provider_object_reads','transition_searches','host_calls','candidate_mutations')),'source peer action boundary changed')
    need(m['publication']['complete_payload_readbacks'] is True,'source peer whole-body custody is incomplete')
