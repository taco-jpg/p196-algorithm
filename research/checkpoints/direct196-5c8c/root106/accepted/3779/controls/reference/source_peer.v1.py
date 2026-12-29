"""Bind the completed independent3779 full2/one-predicate peer; no proof actions."""
from pathlib import Path
import json
def verify_source_peers(C,W,exact,need):
    W=Path(W);Q=W/'peers/independent';S=W/'input/source_packet'
    m=json.loads((Q/'path_map.json').read_bytes())
    need(m['status']=='PASS_SOURCE_ONLY_NO_NATIVE' and m['reviewer']=='/root/lean_environment' and m['author']=='/root','independent peer roles/status differ')
    need(m['passed_checks']==901 and m['failed_checks']==0 and m['unresolved_findings']==[] and m['semantic_assessment_count']==20,'peer completion differs')
    need(m['native_actions']==m['provider_replays']==m['candidate_edits']==0,'peer action boundary differs')
    need(set(m['payloads'])=={'review.py','review.json','assessments.json','used_api_contracts.json','review_input.json'},'whole peer packet inventory differs')
    for name,p in m['payloads'].items():
        need(p['path']==name,'peer payload locator differs');exact((Q/name).read_bytes(),p)
    r=json.loads((Q/'review.json').read_bytes());a=json.loads((Q/'assessments.json').read_bytes())
    need(r['status']=='PASS_SOURCE_ONLY_NO_NATIVE' and r['passed_checks']==901 and r['failed_checks']==0 and r['unresolved_findings']==[],'complete peer report differs')
    need(len(r['checks'])==901 and all(x['passed'] is True for x in r['checks']),'complete peer check array differs')
    need(r['semantic_assessment_count']==len(a)==20 and r['semantic_assessments']==a and all(x['result']=='PASS' for x in a),'whole mathematical assessments differ')
    need((r['public_theorem_assertions'],r['predicate_signatures'],r['predicate_body_assertions'],r['axiom_endpoint_count'])==(2,1,1,3),'peer full API scope differs')
    need((r['graph']['provider_count'],r['graph']['graph_count'],r['graph']['p196_edges'])==(98,99,163),'peer actual source graph differs')
    need(all(r[x]==0 for x in ['native_actions','provider_replays','provider_rebuilds','object_bytes_read','scalar_queries','candidate_edits']),'peer evidence boundary differs')
    plan_b=(S/'dependency_plan.json').read_bytes();plan=json.loads(plan_b)
    need(plan['status']=='SOURCE_ONLY_UNCOMPILED' and (plan['provider_count'],plan['graph_count'])==(98,99),'frozen author status or graph differs')
    exact(plan_b,m['subject']['plan']);exact(plan_b,r['subject']['plan'])
    t=C['targets'][0];src=(W/t['source_path']).read_bytes();aud=(W/t['audit_path']).read_bytes()
    for kind,b in [('source',src),('audit',aud)]:
        exact(b,m['subject'][kind]);exact(b,r['subject'][kind]);exact(b,plan['target'][kind])
    need(r['complete_candidate_source']==src.decode() and r['complete_candidate_audit']==aud.decode(),'whole reviewed source/audit differs')
    need(r['graph']['imports']==plan['graph'] and r['graph']['topological_order']==plan['topological_order'],'reviewed graph/order differs')
    inputs=json.loads((Q/'review_input.json').read_bytes())
    need(inputs['source']==src.decode() and inputs['audit']==aud.decode() and inputs['dependency_plan']==plan_b.decode(),'complete original peer input differs')
    for name,key in [('public_types_and_inverse.json','public_types_and_inverse'),('build_source.py','build_source'),('reference_parent.lean','reference_parent')]:
        need((S/name).read_text()==inputs[key],'retained exact peer input differs '+name)
    text=src.decode();audit=aud.decode()
    for name,header in r['complete_public_headers'].items():
        actual=('theorem '+name+text.split('theorem '+name,1)[1]).split(' := by',1)[0]
        need(actual==header and header.replace('theorem '+name,'example',1)+' :=' in audit,'complete theorem source/audit type differs')
    rhs=text.split('def ThreeSevenSevenNineEarlierAt',1)[1].split('\ntheorem refine_three_seven_seven_nine',1)[0].split(':=',1)[1].strip()
    audited=audit.split('ThreeSevenSevenNineEarlierAt t n d = (\n',1)[1].split(') := rfl',1)[0].strip()
    need(rhs==audited==r['complete_predicate_rhs'],'whole predicate body differs')
    need(C['source_author']=='/root' and C['source_peer_authors']==['/root/lean_environment'],'selected independent roles differ')
    return dict(status='EXACT_COMPLETE_SOURCE_PEER_BOUND',passed=901,assessments=20,native_actions=0)
