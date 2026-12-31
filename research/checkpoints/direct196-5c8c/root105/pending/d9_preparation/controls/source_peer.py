"""Bind the completed independent 651/0 +20 D9 review without redoing it."""
import json
from pathlib import Path

MAP = {'bytes': 2503, 'sha256': 'f1429c0899c762a7f27edf10c0d3052c1356f88f26ee13a3ed7b948d912a00b0', 'git_blob': 'bca3ec79b11eaebdf278d8361b5955920744248f'}
REPORT = {'bytes': 181165, 'sha256': 'ab9a39ae619d1eadfdf1d775b2711ae80ebf9fce4bb7b7654489be42b197b5ff', 'git_blob': '4c906fdc27b7d8a92d10ecb8e16917bf0e79161a'}

def normal(p):
    return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))

def verify_source_peers(C,W,exact,need):
    W=Path(W)
    mapping=W/'peers/independent/path_map.json'
    data=mapping.read_bytes()
    selected=C['source_peers']
    need(len(selected)==1 and selected[0]['relative_path']=='peers/independent/path_map.json',
         'exact completed D9 peer selection')
    exact(data,selected[0])
    need(normal(selected[0])==MAP,'independent D9 map pin differs')
    m=json.loads(data)
    need((m['passed'],m['failed'],m['assessments'])==(651,0,20),'completed D9 peer counts differ')
    need(len(m['files'])==8,'complete independent D9 peer payload count')
    expected=[]
    for f in m['files']:
        rel='peers/independent/'+f['path']
        p=W/rel
        need(p.is_file() and not p.is_symlink(),'independent peer payload absent or symbolic')
        exact(p.read_bytes(),f)
        expected.append(dict(relative_path=rel,**normal(f)))
    need(C['source_peer_payloads']==expected,'complete independent D9 payload selection differs')
    report=W/'peers/independent/report.json'
    exact(report.read_bytes(),REPORT)
    r=json.loads(report.read_bytes())
    need(r['schema']=='p196.root103.fourth-selected.independent-peer.v1'
         and r['status']=='SOURCE_API_PEER_PASS_NATIVE_PENDING','original source-only peer status changed')
    need(r['reviewer']=='/root' and r['source_author']=='/root/issue_frontier'
         and bool(r['independence_qualification']),'independent author/reviewer disclosure lost')
    need(r['passed']==651 and r['failed']==0 and len(r['checks'])==651
         and all(c['passed'] is True for c in r['checks']), 'independent executed checks differ')
    need(len(r['assessments'])==20 and all(a['status']=='NO_FINDING' for a in r['assessments'])
         and r['source_findings']==[], 'independent mathematical/API assessment status differs')
    need((r['accepted_provider_count'],r['pending_parent_count'],r['new_target_count'],r['graph_count'],
          r['full_theorems'],r['predicate_signatures'],r['predicate_bodies'])==(135,3,2,140,4,2,2),
         'original reviewed source graph/public scope differs')
    need(all(r[k]==0 for k in ('native_actions','provider_object_reads','provider_replays','provider_restorations')),
         'source peer cannot imply native/provider actions')
    exact((W/'input/source_packet/path_map.json').read_bytes(),r['source_packet'])
    exact((W/'input/source_packet/dependency_plan.json').read_bytes(),r['plan'])
    plan=json.loads((W/'input/source_packet/dependency_plan.json').read_bytes())
    need(r['targets']==plan['targets'],'complete original reviewed targets differ')
    for t in C['targets']:
        original=r['targets'][t['module']]
        for kind in ('source','audit'):
            need(normal(t[kind])==normal(original[kind]),'new D9 target source/audit changed after peer')
        need(t['imports']==original['imports'] and t['theorem_endpoints']==original['theorem_endpoints']
             and t['definition_endpoints']==original['definition_endpoints'],'complete D9 target public selection differs')
    need(C['interface_qualification']==r['interface_notes'],
         'same outer witness versus nested existential interface qualification lost')
    return dict(status='COMPLETED_651_CHECKS_20_ASSESSMENTS_BOUND_LITERAL',native_actions=0)
