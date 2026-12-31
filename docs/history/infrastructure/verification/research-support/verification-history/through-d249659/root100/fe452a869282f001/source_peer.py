"""Bind the completed independent205/0 +15 review without executing it again."""
import json
from pathlib import Path

def verify_source_peers(C,W,exact,need):
    W=Path(W);D=W/'peers/independent'
    mp=D/'path_map.json';m=json.loads(mp.read_bytes())
    exact(mp.read_bytes(),dict(bytes=64009,sha256='6bf2f53d6f29972cc2a730289eb39500f929bacf26fdadf10339b5c130bd8ab7',git_blob='ad6cea6176e3c86683766cb3b329bab645b5d890'))
    need(m['schema']=='p196.two-two-six-two.independent-peer-map.v1' and m['status']=='PASS_SOURCE_API_SCOPE','whole independent peer selection changed')
    need(m['source_author']=='/root' and m['reviewer']=='/root/lean_environment/retained169_scope_check','independent source/peer roles changed')
    need(len(m['files'])==123 and len({x['relative_path'] for x in m['files']})==123,'whole123 peer payload inventory changed')
    for row in m['files']:
        rel=Path(row['relative_path']);need(not rel.is_absolute() and '..' not in rel.parts,'peer path escaped root')
        p=D/rel;need(p.is_file() and not p.is_symlink(),'peer input absent or symbolic');exact(p.read_bytes(),row)
    r=json.loads((D/'review.json').read_bytes())
    exact((D/'review.json').read_bytes(),dict(bytes=105265,sha256='8f7a71430ceb299bc372ad50a56094752c6c9d3f9826290979272a5c56bbf4cc',git_blob='2b3d8e23694babeadcd1381aab341d11782159f5'))
    need(r['schema']=='p196.two-two-six-two.independent-source-api-peer.v1' and r['status']==m['status'],'actual completed review status changed')
    need(r['reviewer']==m['reviewer'] and r['source_author']==m['source_author'],'review role mismatch')
    expected=dict(executed_static_checks=205,static_failures=0,whole_input_bodies=118,actual_provider_source_bodies=108,actual_import_edges=173,metadata_notes=1,substantive_assessments=15,whole_input_bytes=1691903,full_theorem_assertions=2,predicate_signatures=0,predicate_bodies=0,axiom_endpoints=2,providers=108,p196_nodes=109)
    need(r['summary']==expected and all(m['counts'][k]==v for k,v in expected.items()),'complete205/15 exact108/109 scope changed')
    check=r['check_result'];need(check['status']=='PASS_SOURCE_API_SCOPE' and len(check['checks'])==205 and check['failures']==[] and all(x['passed'] is True for x in check['checks']),'actual independent static results changed')
    need(r['source_findings']==[] and m['source_findings']==0,'source findings no longer empty')
    assessments=json.loads((D/'assessments.json').read_bytes());need(len(assessments)==15 and r['assessments']==assessments,'whole substantive assessments changed')
    need(r['metadata_notes']==m['nonblocking_metadata_notes'] and len(r['metadata_notes'])==1 and r['metadata_notes'][0]['id']=='M1','original nonblocking one-module/two-endpoint wording note changed')
    plan=json.loads((W/'input/source_packet/dependency_plan.json').read_bytes());t=C['targets'][0]
    need(len(C['targets'])==1 and t['module']==m['candidate']['module']==plan['target']['module'],'singleton module mismatch')
    for key,filename in [('source','BTwoTwoSixTwoObstruction.lean'),('audit','BTwoTwoSixTwoObstruction.full2.audit.lean'),('plan','dependency_plan.json')]:
        b=(W/'input/source_packet'/filename).read_bytes();exact(b,r['candidate'][key]);exact(b,m['candidate']['dependency_plan' if key=='plan' else key])
        if key!='plan':exact(b,t[key])
    need(t['full_theorem_assertions']==2 and t['definition_signatures']==t['definition_body_assertions']==0 and t['definition_endpoints']==[],'full2/no-predicate accounting changed')
    need(t['theorem_endpoints']==plan['target']['theorem_endpoints'] and t['endpoints']==t['theorem_endpoints'],'complete theorem endpoint identity changed')
    for key in ['native_calls','accepted_proof_replays','provider_rebuilds','provider_object_reads','transition_searches','host_calls','candidate_mutations']:
        need(r['limits'][key]==0,'source-peer boundary changed: '+key)
    need(r['limits']['accepted_provider_body_proofs_rechecked'] is False and r['limits']['native_acceptance_claimed'] is False,'review was enlarged into proof acceptance')
    return dict(status='EXACT_COMPLETED_PEER_BOUND',passed=205,failed=0,assessments=15,metadata_notes=1,peer_reexecutions=0,native_calls=0)
