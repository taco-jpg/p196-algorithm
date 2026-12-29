"""Bind the existing complete original review and exact selected readiness repair."""
import json
def verify_source_peers(C,W,exact,need):
    root=W/'peers/frontier'
    m=json.loads((root/'path_map.json').read_bytes())
    r=json.loads((root/'selected_review.json').read_bytes())
    old=json.loads((root/'original_review.json').read_bytes())
    checks=json.loads((root/'checks.json').read_bytes())
    inp=json.loads((root/'checks.input.json').read_bytes())
    need(m['status']==r['status']=='PASS_SELECTED_SOURCE_REVIEW_PENDING_ROOT_NATIVE','selected peer status differs')
    need(C['source_author']==r['source_author']==old['source_author']=='/root' and C['source_peer_authors']==['/root/issue_frontier'] and r['reviewer']==old['reviewer']=='/root/issue_frontier','independent author/reviewer roles differ')
    need(m['payload_count']==len(m['files'])==5 and sum(e['bytes'] for e in m['files'])==m['payload_bytes'],'whole peer payload set differs')
    for e in m['files']:exact((root/e['path']).read_bytes(),e)
    need(r['summary']==dict(original_static_passes=51,original_readiness_findings=1,selected_delta_passes=21,selected_delta_failures=0,resolved_findings=['TACTIC-1'],unresolved_findings=[],substantive_assessments=14,full_theorem_assertions=2,predicate_signatures=1,predicate_body_audits=1,axiom_endpoints=3),'selected peer scope or finding qualification differs')
    need(old['status']=='COMPLETE_MATHEMATICAL_API_REVIEW_WITH_ONE_SOURCE_READINESS_FINDING' and old['counts']['executed_static_passes']==51 and old['counts']['executed_static_failures']==1 and len(old['assessments'])==13,'original finding history differs')
    need(len(old['findings'])==1 and old['findings'][0]['id']=='TACTIC-1' and old['findings'][0]['native_failure_claimed'] is False and old['findings'][0]['mathematical_objection'] is False,'original readiness finding was altered')
    need(checks['original']['passed']==51 and checks['original']['failed']==1 and len(checks['original']['checks'])==52 and sum(e['passed'] for e in checks['original']['checks'])==51,'original static evidence differs')
    need(checks['selected_delta']['passed']==21 and checks['selected_delta']['failed']==0 and len(checks['selected_delta']['checks'])==21 and all(e['passed'] is True for e in checks['selected_delta']['checks']) and checks['resolved_findings']==['TACTIC-1'],'selected readiness delta evidence differs')
    need(all(v==0 for v in r['actions'].values()) and all(v==0 for v in old['actions'].values()) and all(v==0 for v in m['actions'].values()),'review action boundary differs')
    t=C['targets'][0];source=(W/t['source_path']).read_bytes();audit=(W/t['audit_path']).read_bytes()
    exact(source,m['selected_source']);exact(source,r['selected_source']);exact(source,t['source'])
    exact(audit,m['unchanged_audit']);exact(audit,r['unchanged_full2_predicate_audit']);exact(audit,t['audit'])
    need(source==inp['selected']['source'].encode() and audit==inp['candidate']['audit'].encode(),'complete reviewed source/audit bodies differ')
    for key,p in inp['candidate_pins'].items():exact(inp['candidate'][key].encode(),p)
    for key in ('source','inverse','builder','repair','patch'):
        pkey={'source':'selected_source','inverse':'selected_inverse','builder':'selected_builder'}.get(key,key)
        exact(inp['selected'][key].encode(),inp['selected']['pins'][pkey])
    original=inp['candidate']['source'].encode()
    before=b'        by_contra different\n'
    after=b'        by_cases different : b=1\n        \xc2\xb7 exact different\n        apply False.elim\n'
    need(original.count(before)==1 and source==original.replace(before,after,1) and source.replace(after,before,1)==original and len(source)==len(original)+57,'exact selected proof-only readiness inverse differs')
    need((W/'input/source_packet/BFourFourSelectedReturn.lean').read_bytes()==source and (W/'input/source_packet/BFourFourSelectedReturn.full2.audit.lean').read_bytes()==audit,'selected original author files differ')
    exact((W/'input/accepted44/source.lean').read_bytes(),m['accepted_parent_source'])
    exact((W/'input/accepted1302/source_original.lean').read_bytes(),m['exclusion_source'])
    need((W/'input/accepted44/source.lean').read_bytes()==inp['parent']['source'].encode() and (W/'input/accepted1302/source_original.lean').read_bytes()==inp['exclusion']['source'].encode(),'whole peer donor sources differ')
    need(r['delta_assessment']['result']=='PASS_EXACT_PROOF_DELTA','mechanical repair assessment differs')
