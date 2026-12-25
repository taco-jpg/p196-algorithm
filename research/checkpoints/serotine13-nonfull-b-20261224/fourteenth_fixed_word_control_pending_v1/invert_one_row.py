"""One authorized fixed width33 nongrowth inverse; no product or orbit rerun."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,importlib.util,json,time

ROOT=Path(__file__).resolve().parent
CONTROL=ROOT.parent/'p196_thirteenth_center_continuation2/result/witness.json'
HELPER=ROOT.parent/'p196_twelfth_recovery/original_5000/explore_twelfth_odd_center.py'
EXPECTED_CONTROL='51580bfe47d2d505e0548c712d2926ac7f2ed808e7a075e8d9524f7dc2c0292e'
EXPECTED_HELPER='f2c714cb32c42457e7db73a6dc2bc60bd87a9a017c7223a459e0d90e808c2053'
HALF=[5,14,3,13,7,11,7,9,10,1,0,2,1,9,4,18]
CENTER=14
MAX_STATES=500
MAX_SECONDS=30

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save(name,x):(ROOT/(name+'.json')).write_text(json.dumps(x,indent=2)+'\n')
def forbidden(*args,**kwargs):raise RuntimeError('No product/graph expansion is authorized')

def main():
    assert not (ROOT/'started.json').exists(),'No automatic duplicate fixed-word query'
    assert sha(CONTROL)==EXPECTED_CONTROL and sha(HELPER)==EXPECTED_HELPER
    original=json.loads(CONTROL.read_text())
    assert original['source_half']==HALF and original['source_center']==CENTER
    assert original['coefficient_rows'][0]==HALF+[CENTER]+list(reversed(HALF))
    (ROOT/'original_control_witness.json').write_bytes(CONTROL.read_bytes())
    spec=importlib.util.spec_from_file_location('new_fixed_single_port',HELPER)
    mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
    mod.physical.next12=forbidden;mod.physical.feed=forbidden
    start=time.monotonic();deadline=start+MAX_SECONDS;stamp=datetime.now(timezone.utc).isoformat()
    save('started',{'started_at_utc':stamp,'script_sha256':sha(Path(__file__)),
        'input_control_sha256':EXPECTED_CONTROL,'physical_helper_sha256':EXPECTED_HELPER,
        'states_cap':MAX_STATES,'algorithm_seconds_cap':MAX_SECONDS})
    nodes=[{'depth':0,'state':(0,0,0,-1,True),'residue':0}]
    parents=[None];edges=[];layers=[[0]];interrupted=None
    for depth,wanted in enumerate(HALF):
        following=[];index={}
        for source_id in layers[-1]:
            item=nodes[source_id];s=tuple(item['state'])
            for a in range(19):
                if time.monotonic()>=deadline:
                    interrupted={'reason':'WALL_BOUND','depth':depth,'source_node':source_id,'input':a};break
                outputs=list(mod.physical.nexts(s,a))
                for child_index,(y,target) in enumerate(outputs):
                    if y!=wanted:continue
                    residue=(-item['residue']-a)%11;key=(target,residue)
                    if key not in index:
                        if len(nodes)>=MAX_STATES:
                            interrupted={'reason':'STATE_BOUND','depth':depth,'source_node':source_id,
                                'input':a,'child_index':child_index,'pending_outputs':outputs};break
                        target_id=len(nodes);index[key]=target_id;following.append(target_id)
                        nodes.append({'depth':depth+1,'state':target,'residue':residue})
                        parents.append({'from':source_id,'to':target_id,'input':a,'output':y})
                    edges.append({'from':source_id,'to':index[key],'input':a,'output':y})
                if interrupted:break
            if interrupted:break
        layers.append(following)
        if interrupted:break
    centre_records=[];candidates=[]
    if not interrupted:
        for sid in layers[-1]:
            s=tuple(nodes[sid]['state'])
            for d in range(10):
                term=mod.terminal(s,2*d);extra=mod.terminal_extra(s,2*d);center=mod.terminal_center(s,2*d)
                ok=term and extra==() and center==CENTER
                row={'node':sid,'source_center':2*d,'source_center_digit':d,'terminal':term,
                    'extra':extra,'output_center':center,'matches':ok,
                    'normalized_source_residue':(nodes[sid]['residue']+d)%11}
                centre_records.append(row)
                if ok:candidates.append(row)
    status='INCOMPLETE_AT_CAP' if interrupted else ('FULL_FIXED_WORD_PREDECESSOR_EXISTS' if candidates else 'COMPLETE_FIXED_WORD_NO_CANONICAL_NONGROWTH_PREDECESSOR')
    report={'status':status,'verification':'NUMERICAL_ONLY_PENDING_LEAN','started_at_utc':stamp,
        'finished_at_utc':datetime.now(timezone.utc).isoformat(),'algorithm_seconds':time.monotonic()-start,
        'states':len(nodes),'edges':len(edges),'layer_sizes':[len(x) for x in layers],
        'terminal_states':[nodes[i] for i in layers[-1]],'source_clock':0,
        'target_half':HALF,'target_center':CENTER,'centre_checks':len(centre_records),
        'centre_candidates':candidates,'interrupted':interrupted,'limits':{'states':MAX_STATES,'seconds':MAX_SECONDS},
        'input_control_sha256':EXPECTED_CONTROL,'physical_helper_sha256':EXPECTED_HELPER,
        'script_sha256':sha(Path(__file__)),'new_product_expansions':0,'old_inverse_or_W3_rebuilds':0,
        'downstream_trajectory_recomputations':0,'native_processes':0,'actual196_membership_claimed':False}
    for name,x in [('nodes',nodes),('edges',edges),('parents',parents),('layers',layers),
                   ('centre_checks',centre_records),('report',report)]:save(name,x)
    print(json.dumps(report,indent=2))

if __name__=='__main__':main()
