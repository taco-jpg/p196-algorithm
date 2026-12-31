"""Bind completed397-check independent source peer and the later2262 evidence join."""
import json
def normal(p):return {k:p.get(k,p.get('blob')) for k in ('bytes','sha256','git_blob')}
def verify_source_peers(C,W,exact,need):
    D=W/'peers/independent';m=json.loads((D/'path_map.json').read_bytes());r=json.loads((D/'review.json').read_bytes())
    need(m['schema']=='p196.eight-nine-four-nine.independent-peer-map.v1' and r['schema']=='p196.eight-nine-four-nine.independent-source-api-peer.v1','original peer schemas differ')
    need(m['status']==r['status']==r['check_result']['status']=='PASS_SOURCE_API_SCOPE','original peer status differs')
    need(m['source_author']==r['source_author']=='/root' and m['reviewer']==r['reviewer']=='/root/lean_environment/retained169_scope_check','independent roles differ')
    need(m['source_findings']==0 and r['source_findings']==[],'original peer has a source finding')
    need(m['nonblocking_scope_observations']==r['nonblocking_scope_observations'] and len(r['nonblocking_scope_observations'])==1 and r['nonblocking_scope_observations'][0]['id']=='N1','original nongrowing width observation changed')
    need(len(m['files'])==len({x['relative_path'] for x in m['files']})==165,'complete peer payload map differs')
    for x in m['files']:exact((D/x['relative_path']).read_bytes(),x)
    s=r['summary']
    need((s['executed_static_checks'],s['static_failures'],s['whole_input_paths'],s['provider_source_bodies'],s['provider_import_edges'],s['substantive_assessments'])==(397,0,160,131,205,28),'whole original peer counts differ')
    need((s['full_theorem_assertions'],s['predicate_signatures'],s['predicate_bodies'],s['axiom_endpoints'],s['providers'],s['p196_nodes'])==(1,1,1,2,131,132),'complete reviewed API or graph count differs')
    need(s['existing_accepted_provider_records']==130 and s['native_pending_provider_records']==1,'original provider qualification count changed')
    need(len(r['check_result']['checks'])==397 and all(x['passed'] is True for x in r['check_result']['checks']) and r['check_result']['failures']==[],'original executed checks do not all pass')
    assessments=json.loads((D/'assessments.json').read_bytes())
    need(r['assessments']==assessments and len(assessments)==28 and all(x['result'].startswith('PASS') for x in assessments),'complete substantive assessments differ')
    need(m['candidate']==r['candidate'],'original peer candidate pins differ')
    t=C['targets'][0];need(m['candidate']['module']==t['module'],'reviewed target differs')
    for k in ('source','audit'):need(normal(m['candidate'][k])==normal(t[k]),'complete reviewed '+k+' differs')
    exact((W/'input/source_packet/dependency_plan.json').read_bytes(),m['candidate']['plan']);exact((W/'input/source_packet/path_map.json').read_bytes(),m['candidate']['original_author_map'])
    need(all(r['provenance'][k] is True for k in ('author_checks_not_counted_as_independent','original_preparation_failures_retained','original_pending_2262_fields_retained','source_and_audit_unchanged')),'peer provenance changed')
    a=r['check_result']['actions']
    need(all(a[k]==0 for k in ('native_calls','accepted_proof_replays','provider_rebuilds','provider_object_reads','transition_searches','host_calls','candidate_mutations')) and a['closed_local_cells_checked']==5,'source peer action boundary changed')
    need(m['pending_native_obligations']==r['pending_native_obligations'] and len(r['pending_native_obligations'])==1,'original pending supplier obligation changed')
    obligation=r['pending_native_obligations'][0];add=json.loads((W/'input/accepted2262_addendum.json').read_bytes())
    need(obligation['module']==add['module']=='P196.Direct196Overflow.BTwoTwoSixTwoObstruction' and obligation['original_frozen_object'] is None and obligation['original_frozen_status']==add['original_frozen_record']['verification_status']=='SOURCE_PEER_COMPLETE_NATIVE_PENDING','frozen pending label was upgraded in place')
    for k in ('source','audit'):need(normal(obligation[k])==normal(add['selected_active_record'][k]),'later acceptance uses a different supplier '+k)
    need(m['publication']['complete_payload_readbacks'] is True,'complete source peer custody missing')
