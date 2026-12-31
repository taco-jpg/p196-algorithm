"""Reuse literal98 authority, then bind the reviewed private target repair; no proof action."""
from pathlib import Path
import copy,json
ORIGINAL_HELPER=dict(bytes=7493,sha256='730b57aa8430385063be464b3ad66b58e69bb88ab4ce5fd669da8b43b53ac47c',git_blob='df14222e0682648e367b0e5b80f9cf4c286480e8')
REPAIR=dict(bytes=2165,sha256='9a378bf2f7e4da7d93d42409bbe939ac794df83659e57db14b444fa9c2c1b431',git_blob='c855e214e40119300d309a0f5dfa7eae560cbebf')
SELECTED=dict(bytes=5992,sha256='4ec1f92bbaec3fc6712b99675c01996dfe73ebfad48bcb22534c7a9f52496fb5',git_blob='fa4cf2ee64406503848e09afb39f0c24451bdec8')
def normal(p):return {k:p[k] for k in ('bytes','sha256','git_blob')}
def verify_provider_authority(C,P,W,R,L,K,exact,need,sha,pin):
    W=Path(W);path=W/'reference/subset_helper/subset98_authority.py';raw=path.read_bytes();exact(raw,ORIGINAL_HELPER)
    plan_path=W/C['provider_authority']['selected_plan']['relative_path'];plan_raw=plan_path.read_bytes();exact(plan_raw,C['provider_authority']['selected_plan']);plan=json.loads(plan_raw)
    need(len(C['targets'])==1 and C['targets'][0]['module']==plan['target']['module'],'single target differs')
    inherited=copy.deepcopy(C);inherited['targets'][0]['source']=plan['target']['source'];inherited['targets'][0]['source_path']='input/source_packet/BThreeSevenSevenNineReturn.lean'
    namespace={'__name__':'literal_3779_v1_subset_authority','__file__':str(path)}
    exec(compile(raw,str(path),'exec'),namespace)
    result=namespace['verify_provider_authority'](inherited,P,W,R,L,K,exact,need,sha,pin)
    need(result['status']=='EXACT_LITERAL98_SUBSET_OF_ORIGINAL99_VERIFIED_READ_ONLY' and result['providers']==98 and result['graph_count']==99,'unchanged literal98 authority did not finish')
    need(result['native_actions']==result['provider_object_reads']==result['accepted_rebuilds']==result['accepted_replays']==0,'inherited proof boundary differs')
    repair_raw=(W/'input/selected_repair/repair.json').read_bytes();exact(repair_raw,REPAIR);repair=json.loads(repair_raw)
    target=C['targets'][0];need(normal(target['source'])==normal(repair['new_source'])==SELECTED,'selected repaired source identity differs')
    need(normal(target['audit'])==normal(repair['audit'])==normal(plan['target']['audit']),'literal audit identity differs')
    need(normal(repair['old_source'])==normal(plan['target']['source']),'frozen source-plan identity differs')
    old=(W/'input/source_packet/BThreeSevenSevenNineReturn.lean').read_bytes();selected=(W/target['source_path']).read_bytes()
    exact(old,repair['old_source']);exact(selected,SELECTED)
    before=repair['exact_change']['before'].encode();after=repair['exact_change']['after'].encode()
    need(old.count(before)==selected.count(after)==1 and old.replace(before,after,1)==selected and selected.replace(after,before,1)==old and len(selected)-len(old)==112,'whole private repair inverse differs')
    boundary=b'\ndef ThreeSevenSevenNineEarlierAt '
    need(old[old.index(boundary):]==selected[selected.index(boundary):],'complete public source suffix differs')
    need(target['imports']==plan['target']['imports'] and C['source_delta']['exact_source_delta_bytes']==112 and C['source_delta']['provider_record_changes']==0,'repair source graph or qualification differs')
    return dict(status='EXACT_LITERAL98_AUTHORITY_WITH_REVIEWED_PRIVATE_TARGET_DELTA',providers=98,graph_count=99,inherited_original_authority=result,selected_target_source=SELECTED,native_actions=0,provider_object_reads=0,accepted_rebuilds=0,accepted_replays=0)
