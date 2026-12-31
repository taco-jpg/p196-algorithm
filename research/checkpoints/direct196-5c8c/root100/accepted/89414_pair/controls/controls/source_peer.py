"""Bind the completed independent343/30 whole source/API peer; no source review is rerun."""
import json
def normal(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))
def verify_source_peers(C,W,exact,need):
    root=W/'peers/independent'
    m=json.loads((root/'path_map.json').read_bytes());r=json.loads((root/'review.json').read_bytes())
    need(m['status']=='PASS_SOURCE_API_REVIEW_ONLY' and r['status']=='PASS_SOURCE_ONLY','completed source-peer status differs')
    need(m['reviewer']==r['reviewer']=='/root/lean_environment/retained169_scope_check' and m['source_author']==r['source_author']=='/root/issue_frontier','independent peer roles differ')
    need(C['source_author']=='/root/issue_frontier' and C['source_peer_authors']==['/root/lean_environment/retained169_scope_check'] and m['authorship_independent'] is True,'candidate/reviewer identities differ')
    need(r['summary']==dict(passed=343,failed=0,original_payloads=27,original_payload_bytes=1283487,supplemental_original_authority_bodies=3),'completed peer summary differs')
    need(m['review']['checks_passed']==343 and m['review']['checks_failed']==0 and len(r['checks'])==343 and all(x['pass'] is True for x in r['checks']) and r['failures']==[],'completed source checks differ')
    need(m['review']['mathematical_assessments']==r['mathematical_assessment_count']==len(r['mathematical_assessments'])==30 and all(x['status']=='PASS_SOURCE_SCOPE' for x in r['mathematical_assessments']),'completed mathematical assessments differ')
    for k in ('native_actions','proof_replays','provider_rebuilds','provider_object_reads','transition_queries','source_edits'):need(r['limitations'][k]==0,'source peer performed a prohibited action')
    need(len(m['files'])==m['payload_count']==36 and sum(e['bytes'] for e in m['files'])==m['payload_bytes'],'complete peer packet differs')
    for e in m['files']:exact((root/e['path']).read_bytes(),e)
    exact((root/'review.json').read_bytes(),m['review']['report'])
    exact((root/'review.js').read_bytes(),m['review']['checker'])
    exact((W/'input/source_packet/path_map.json').read_bytes(),m['source_author_map'])
    exact((W/'input/source_packet/path_map.json').read_bytes(),r['author_packet'])
    exact((W/'input/source_packet/dependency_plan.json').read_bytes(),r['dependency_plan'])
    need(m['source_selection']==r['selected'],'peer selected source rows differ')
    selected={e['path']:e for e in m['source_selection']}
    for i,t in enumerate(C['targets']):
        short=t['module'].rsplit('.',1)[1];count=(1,2)[i]
        for key,rel in [('source','source/'+short+'.lean'),('audit','audit/'+short+'.full'+str(count)+'.audit.lean')]:
            body=(W/t[key+'_path']).read_bytes()
            exact(body,t[key]);exact(body,selected[rel])
            need(body==(W/'input/source_packet'/rel).read_bytes(),'whole peer-selected candidate differs')
    need(m['scope']['modules']==r['scope']['modules']==[t['module'] for t in C['targets']],'two selected modules differ')
    need((m['scope']['full_theorem_assertions'],m['scope']['predicate_signatures'],m['scope']['predicate_body_audits'],m['scope']['axiom_endpoints'])==(3,4,4,7),'complete peer API accounting differs')
    need((m['scope']['standalone_providers'],m['scope']['standalone_nodes'],m['scope']['combined_providers'],m['scope']['combined_nodes'])==(108,109,135,137),'reviewed graph scope differs')
    need(r['scope']['graphs'][C['targets'][0]['module']]==dict(nodes=109,providers=108,roots=['Std']) and r['scope']['graphs'][C['targets'][1]['module']]==dict(nodes=137,providers=135,roots=['Lean','Std']),'per-target reviewed closures differ')
    need(r['review_metadata']['qualification']['cp162_original_three_gate_status_preserved'] is True and r['review_metadata']['qualification']['cp162_later_duplicate_disclosure_preserved'] is True,'historical qualification differs')

