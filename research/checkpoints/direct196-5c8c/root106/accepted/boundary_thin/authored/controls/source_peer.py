"""Bind the original complete boundary peer and both precise repair deltas; no proof execution."""
import copy,importlib.util,json,re
from pathlib import Path
PINS=json.loads(r'''{
  "old_config": {
    "bytes": 361738,
    "sha256": "8bc60d8a639aa29219b487efbf3856ee4fb6529d7af34fd4e551ecf3362f65d5",
    "blob": "0624e6949bc75dffdf46acd0fe445aed1e9d6ff2"
  },
  "old_peer": {
    "bytes": 6605,
    "sha256": "54817d73ceada1c5f0765e63e9fc9ea5921182f7c0b373d5e3347d5a498ee2db",
    "blob": "1dd78cd85adb6eb8a722249f42042bad1d174a80"
  },
  "repair": {
    "bytes": 2796,
    "sha256": "0e9b6f0935f67bb1d43067967e1c2bfbfae41ca8df17fcf70ba136dd4cdb0ab5",
    "blob": "bc2f9c6afea336f868b72d9dadb2991d30076e83"
  },
  "peer": {
    "bytes": 1658,
    "sha256": "ecc444859d68c2234d3bc682fedcf7b7887ddd19d12b6b58af1891cafd6d7f7e",
    "blob": "a5f342944c615f62506670f5511dc5707b74b21a"
  },
  "source": {
    "bytes": 3970,
    "sha256": "4b682d70ee5eb3e391efb11b94bec66f8befe3b66befa1d76d8b0efb25eeb553",
    "blob": "642bfc9895cd736d31fb7d53a1bbbba831285397"
  },
  "audit": {
    "bytes": 2796,
    "sha256": "1bbc5f3807ef27d49a1df0bc2c227ce19143bdda18e36415ee700adb134cd234",
    "blob": "470a6c7416af4210d4e3a2086206666fc06775f8"
  }
}''')
MODULE='P196.Direct196Overflow.BThirteenNineElevenBoundary'
def normal(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))
def verify_source_peers(C,W,exact,need):
    W=Path(W);D=W/'input/inherited_boundary';Q=W/'input/clock_repair'
    def check(v,m):need(bool(v),'thin clock source peer: '+m)
    def read(p,wanted):
        b=p.read_bytes();exact(b,wanted);return b
    oldC=json.loads(read(D/'controls/config.json',PINS['old_config']))
    h=D/'controls/source_peer.py';read(h,PINS['old_peer'])
    spec=importlib.util.spec_from_file_location('boundary_v2_source_peer_only',h)
    old=importlib.util.module_from_spec(spec);spec.loader.exec_module(old)
    result=old.verify_source_peers(oldC,D,exact,need)
    check(result['status']=='BOUND_ORIGINAL640_18_AND_ROOT_FOUR_SCOPE_NAME_DELTA','entire original640/18 and name delta binding')
    repair=json.loads(read(Q/'repair.json',PINS['repair']))
    peer=json.loads(read(W/'peers/clock_delta/report.json',PINS['peer']))
    check(peer['schema']=='p196.root104.boundary-thin-clock.independent-delta.v1'
        and peer['status']=='PASS_SOURCE_DELTA_NATIVE_PENDING' and peer['reviewer']=='/root'
        and peer['repair_record']==normal(PINS['repair'])['git_blob'],'actual Root narrow clock peer')
    check(peer['exact_changes']==repair['changes'] and len(peer['exact_changes'])==2 and peer['bytes_added']==106,'two exact private clock edits')
    check(peer['public_headers_literal'] is True and peer['full_predicate_literal'] is True and peer['audit_literal'] is True,'complete reviewed public contract retained')
    check(peer['core_provider_recompilation']==peer['core_provider_replay']==peer['native_actions']==0
        and peer['whole_context_completion_imputed'] is False,'source-only delta and partial acceptance qualification')
    check(C['source_author']=='/root/issue_frontier' and C['repair_author']=='/root/lean_environment/retained169_scope_check'
        and C['source_peer_authors']==['/root'] and C['repair_design_contributor']=='/root','authorship and supplied repair approach disclosure')
    check(len(C['targets'])==1 and C['targets'][0]['module']==MODULE,'thin-only reviewed target')
    t=C['targets'][0];frozen=oldC['targets'][1]
    before=read(D/frozen['source_path'],peer['old_source']).decode()
    after=read(W/t['source_path'],PINS['source']).decode()
    audit=read(W/t['audit_path'],PINS['audit'])
    check(normal(t['source'])==normal(peer['new_source'])==normal(PINS['source'])
        and normal(t['audit'])==normal(PINS['audit'])==normal(frozen['audit']),'selected complete source/audit pins')
    check(audit==read(D/frozen['audit_path'],frozen['audit']),'entire selected audit literal')
    forward=before
    for e in peer['exact_changes']:
        check(forward.count(e['old'])==1,'unique forward clock edit')
        forward=forward.replace(e['old'],e['new'],1)
    check(forward==after,'complete forward source equality')
    inverse=after
    for e in reversed(peer['exact_changes']):
        check(inverse.count(e['new'])==1,'unique inverse clock edit')
        inverse=inverse.replace(e['new'],e['old'],1)
    check(inverse==before,'complete inverse source equality')
    def public_headers(s):
        return [(m.group(1),s[m.end():].split(' := by',1)[0].strip()) for m in re.finditer(r'^theorem (\w+)',s,re.M)]
    check(public_headers(before)==public_headers(after) and len(public_headers(after))==2,'both whole public theorem headers literal')
    marker='def ThirteenNineElevenBoundaryAt'
    check(before[before.index(marker):].split('\n\n',1)[0]==after[after.index(marker):].split('\n\n',1)[0],'entire predicate declaration and body literal')
    for k in ('imports','endpoints','source_endpoints','theorem_endpoints','definition_endpoints'):
        check(t[k]==frozen[k],'unchanged '+k)
    check((t['full_theorem_assertions'],t['definition_signatures'],t['definition_body_assertions'],len(t['endpoints']))==(2,1,1,3),'full2/one predicate/three endpoints')
    check(after.count('private theorem lift_ten_pred_clock')==1
        and 'private theorem lift_ten_pred_clock (t : Nat) (h : 10≤t-1) : 11≤t := by\n  omega\n' in after,'closed arithmetic lemma has only scalar hypotheses')
    for key,wanted in [('record',PINS['repair']),('delta_peer',PINS['peer'])]:
        check(normal(C['clock_repair'][key])==normal(wanted),'config clock repair '+key)
    return dict(status='BOUND_ORIGINAL_BOUNDARY_PEER_NAME_DELTA_AND_CLOSED_CLOCK_DELTA',
        mathematical_peer_reexecuted=False,native_actions=0,core_provider_replay=0,
        complete_public_contract_literal=True,whole_context_completion_imputed=False)
