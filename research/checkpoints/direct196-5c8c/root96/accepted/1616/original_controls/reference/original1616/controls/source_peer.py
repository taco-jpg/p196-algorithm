"""Bind the completed945/28 independent review; no repeated mathematical review."""
import json,re
def normal(p):return {k:p[k] for k in ('bytes','sha256','git_blob')}
def verify_source_peers(C,W,exact,need):
    sel=json.loads((W/'input/peer_selection.json').read_bytes())
    need(sel['schema']=='p196.1616.existing-peer-binding.v1' and sel['status']=='BINDING_COMPLETED_EXISTING_INDEPENDENT_PEER','peer selection differs')
    for k in ('map','report','checker','author_map'):exact((W/sel[k]['relative_path']).read_bytes(),sel[k])
    need(sel['map']['git_blob']=='ae7500d6982bfabf0fec56765a2f9f15510f1c38' and sel['report']['git_blob']=='1c7ba86d7898db40d83f70ac66e6209e39d69529' and sel['author_map']['git_blob']=='9fb753a172da4f4ebe9bee2bcc4f586081a9cbb4','exact completed peer identities differ')
    m=json.loads((W/sel['map']['relative_path']).read_bytes());r=json.loads((W/sel['report']['relative_path']).read_bytes());packet=json.loads((W/sel['author_map']['relative_path']).read_bytes())
    need(m['status']==r['status']=='PASS_SOURCE_ONLY_NATIVE_PENDING','source peer status differs')
    need(m['reviewer']==r['reviewer']=='/root/lean_environment' and m['source_author']==r['source_author']=='/root/issue_frontier' and r['independence']['candidate_authorship'] is False,'independent reviewer roles differ')
    need(m['checks']==r['checks']==dict(passed=945,failed=0) and len(r['check_records'])==945 and all(x['passed'] is True for x in r['check_records']),'completed945 source checks differ')
    need(m['mathematical_assessments']==len(r['mathematical_assessments'])==28 and m['unresolved_findings']==r['unresolved_findings']==[],'complete28 assessments or empty finding list differs')
    need((m['full_theorems'],m['definition_signatures'],m['definition_body_equalities'],m['axiom_endpoints'])==(3,2,2,5),'source peer complete API counts differ')
    need(all(m[k]==r[k]==0 for k in ('native_actions','checker_actions','transition_queries','numeric_enumerations','accepted_provider_replays','accepted_provider_rebuilds','object_restorations')),'source-only review boundary differs')
    need(packet['module']==m['module']==r['module']==C['targets'][0]['module'] and packet['author']=='issue_frontier','author or target differs')
    need(packet['independent_peer']=='PENDING' and packet['status']=='SOURCE_ONLY_UNCOMPILED_PENDING_INDEPENDENT_REVIEW','original author status rewritten')
    need(packet['counts']['payload_bodies']==len(packet['payloads'])==r['whole_packet_bodies']==37 and m['total_payloads']==len(m['payloads'])==7,'whole source/peer packet counts differ')
    for e in packet['payloads']:exact((W/'input/source_packet'/e['path']).read_bytes(),e)
    for e in m['payloads']:exact((W/'peers/1616'/e['path']).read_bytes(),e)
    t=C['targets'][0];s=(W/t['source_path']).read_bytes();a=(W/t['audit_path']).read_bytes()
    for k,b in (('source',s),('audit',a)):
        exact(b,m[k]);exact(b,r[k]);need(normal(t[k])==normal(sel[k])==normal(m[k]),'exact reviewed target body differs')
    need(s.decode()==r['complete_reviewed_source'] and a.decode()==r['complete_reviewed_audit'],'whole review-embedded source/audit differs')
    need(t['theorem_endpoints']==m['public_endpoints']==r['public_endpoints'] and t['definition_endpoints']==m['predicates']==r['predicates'],'complete endpoint identities differ')
    need((m['providers'],m['p196_nodes'],m['standard_roots'])==(126,127,['Lean','Std']) and r['source_graph']['providers']==126 and r['source_graph']['nodes']==127,'reviewed graph differs')
    types=json.loads((W/'input/source_packet/public_types.json').read_bytes());defs=json.loads((W/'input/source_packet/predicate_bodies.json').read_bytes())
    need(len(types)==3 and len(defs)==2,'complete public declaration inventory differs')
    ss=s.decode();aa=a.decode();norm=lambda x:re.sub(r'\s+','',x)
    for e in types:
        need(e['declaration'] in ss and norm(e['audit_type']) in norm(aa),'whole source/audit theorem type differs')
    for e in defs:
        need(e['declaration'] in ss and norm('('+e['audit_body']+') := rfl') in norm(aa),'whole source/audit predicate body differs')
        need(norm('#check (_root_.Direct196Overflow.BSixteenSixteenReturn.'+e['name']+' : '+e['signature']+')') in norm(aa),'whole predicate signature differs')
    need(sel['mathematical_review_rerun'] is False and sel['native_actions']==0,'review repeated or native inferred')
