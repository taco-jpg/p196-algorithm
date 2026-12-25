"""Replay saved finite answers and DAGs; never import a physical generator."""
from pathlib import Path
from collections import defaultdict
from datetime import datetime, timezone
import hashlib, json, resource, time

ROOT=Path(__file__).resolve().parent
OUT=ROOT/'result'
TYPES=[(0,0,1),(1,0,1),(0,1,0),(0,1,0),(1,1,0),(0,1,1),(0,1,1),
       (0,1,1),(1,1,1),(1,2,0),(0,2,1),(0,2,1),(0,2,1)]
UNIQUE=list(dict.fromkeys(TYPES))
PINNED={
 'enumerate_boundary.py':'fe517909991feb987e250b6a14b01ae8cfbbe6550bc1f16ffeafa47d4aea195f',
 'BThirteenthBackwardBoundarySpec.lean.txt':'2e895ecd1e919ad23a1ff4fd2d63ef0844663d080a72d34eb496b2357525ad6d',
 'BThirteenthBackwardBoundarySpec.ImportedAudit.lean.txt':'500b8ba2f2515537233438184736e891ec40180bb5f4d5cb7fa5e3baf51c6f8d',
 'result/original_answers.jsonl':'df189de383618365279128ee1a4e6f486ad3b30e8bce346caece7cd1fa028fab',
 'result/generic_bounded_terminal.json':'0e3b18a7d8525be40f5258564d405f26fcb26762d00982588fde6e8b32852b28',
 'result/full_word_last_tail.json':'ec2586b0d9e12d5ce008ab4ec5c24361619fa87e7aed4c3933996ece96801e95',
 'result/report.json':'7edf8e44678bae6ecc888d121f934c25ca786d19bf61cd65d956f1810aa8c4bd',
}
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def tail(raw):
    assert isinstance(raw,list) and len(raw)==2 and isinstance(raw[0],list)
    assert all(type(a) is int and 0<=a<=18 for a in raw[0])
    assert raw[1] is None or type(raw[1]) is int and 0<=raw[1]<=18
    return tuple(raw[0]),raw[1]
def table(raw):
    result={}
    for xs,c,n in raw:
        key=tail([xs,c]);assert key not in result and type(n) is int and n>0
        result[key]=n
    return result

def main():
    resource.setrlimit(resource.RLIMIT_AS,(512*1024*1024,512*1024*1024))
    resource.setrlimit(resource.RLIMIT_CPU,(30,30))
    started=datetime.now(timezone.utc).isoformat();start=time.monotonic()
    for name,digest in PINNED.items():assert sha(ROOT/name)==digest,name
    report=json.loads((OUT/'report.json').read_text())
    execution=json.loads((ROOT/'attempt2_execution.json').read_text())
    assert execution['exit_code']==0 and execution['script_sha256']==PINNED['enumerate_boundary.py']
    assert execution['stdout_sha256']==sha(ROOT/'attempt2.stdout')==PINNED['result/report.json']
    assert execution['stderr_sha256']==sha(ROOT/'attempt2.stderr') and (ROOT/'attempt2.stderr').read_bytes()==b''
    assert report['verification']=='NUMERICAL_ONLY_PENDING_LEAN'
    assert report['original_answers_sha256']==PINNED['result/original_answers.jsonl']
    assert report['script_sha256']==PINNED['enumerate_boundary.py']
    seen={ty:set() for ty in UNIQUE}; inverse={ty:defaultdict(list) for ty in UNIQUE}
    entries=[];observed_type_order=[]
    with (OUT/'original_answers.jsonl').open() as stream:
        for line in stream:
            row=json.loads(line);idx=len(entries)
            assert row['id']==idx and set(row)=={'id','type','state','input','outputs'}
            ty=tuple(row['type']);assert ty in seen
            if not observed_type_order or ty!=observed_type_order[-1]:observed_type_order.append(ty)
            h,k,odd=ty;state=row['state'];assert len(state)==5
            sh,lo,hi,delay,started_flag=state
            assert all(type(x) is int for x in state[:4]) and sh==h and lo in (0,1) and hi in (0,1)
            assert started_flag is True and (delay==-1 if h==0 else 0<=delay<10)
            source=tail(row['input']);assert len(source[0])==k
            assert (source[1] is not None and source[1]%2==0) if odd else source[1] is None
            key=(lo,hi,delay,source);assert key not in seen[ty];seen[ty].add(key)
            outputs=[tail(x) for x in row['outputs']]
            entries.append((ty,tuple(state),source,outputs))
            for position,target in enumerate(outputs):inverse[ty][target].append((idx,position))
    assert observed_type_order==UNIQUE
    coverage=[]
    for ty in UNIQUE:
        h,k,odd=ty;domain_size=4*(1 if h==0 else 10)*19**k*(10 if odd else 1)
        assert len(seen[ty])==domain_size
        coverage.append({'type':list(ty),'inputs':domain_size,'output_keys':len(inverse[ty]),
                         'output_entries':sum(map(len,inverse[ty].values()))})
    assert len(entries)==38516==report['exact_top_level_finish_layer_queries']
    assert coverage==report['complete_types']
    dag_checks=[]
    for restrict,label,total in [(False,'generic_bounded_terminal',393580),(True,'full_word_last_tail',125268)]:
        dag=json.loads((OUT/(label+'.json')).read_text())
        assert dag['mode']==label and tail(dag['terminal'])==((11,11),0)
        assert [tuple(x) for x in dag['chronological_row_types']]==TYPES
        assert dag['native_verified'] is False and dag['original_component_queries_repeated']==0
        assert len(dag['layers_reverse_order'])==13
        frontier={((11,11),0):1};layer_counts=[];references_checked=0
        for i,layer in enumerate(dag['layers_reverse_order']):
            chronological=12-i;ty=TYPES[chronological]
            assert layer['row']==chronological and tuple(layer['type'])==ty
            assert list(table(layer['target_tail_counts']).items())==list(frontier.items())
            expected_refs=[];next_counts=defaultdict(int)
            for target,count in sorted(frontier.items(),key=lambda pair:repr(pair[0])):
                for idx,position in inverse[ty].get(target,[]):
                    ety,state,source,outputs=entries[idx]
                    assert ety==ty and outputs[position]==target
                    if restrict and chronological==12 and source!=((15,5),0):continue
                    expected_refs.append([idx,position]);next_counts[source]+=count
            assert layer['original_edge_refs']==expected_refs
            assert list(table(layer['input_tail_counts']).items())==list(next_counts.items())
            references_checked+=len(expected_refs);frontier=dict(next_counts)
            layer_counts.append({key:len(layer[key]) for key in ['target_tail_counts','input_tail_counts','original_edge_refs']})
        assert sum(frontier.values())==total
        assert {c for xs,c in frontier}==set(range(0,19,2)) and all(xs==() for xs,c in frontier)
        saved=next(x for x in report['dag_modes'] if x['mode']==label)
        assert saved['total_list_paths']==total and saved['layer_counts']==layer_counts
        assert saved['source_center_path_counts']==[[c,n] for (xs,c),n in frontier.items()]
        assert saved['dag_sha256']==sha(OUT/(label+'.json'))
        dag_checks.append({'mode':label,'total_original_list_paths':total,
            'source_center_path_counts':saved['source_center_path_counts'],
            'original_references_checked':references_checked,'layers_checked':13,
            'all_ordered_references_and_multiplicities_match':True})
    result={'schema':'p196-r13-backward-boundary-independent-data-review-v1',
        'status':'PASS_SAVED_ANSWER_DOMAIN_AND_BOTH_CORRELATED_DAG_REPLAYS',
        'started_at_utc':started,'finished_at_utc':datetime.now(timezone.utc).isoformat(),
        'seconds':time.monotonic()-start,'peak_rss_kib':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        'input_sha256':PINNED,'review_script_sha256':sha(Path(__file__)),
        'actual_success_execution_sha256':sha(ROOT/'attempt2_execution.json'),
        'preserved_failed_disk_guard_execution_sha256':sha(ROOT/'execution.json'),
        'coverage_method':'Every recorded input is in its finite domain, is distinct within that domain, and the number equals the exact domain cardinality.',
        'complete_types':coverage,'dag_checks':dag_checks,
        'physical_generator_imports':0,'physical_component_evaluations':0,
        'new_orbit_evaluations':0,'native_processes':0,
        'qualification':'Data replay only. Original answer truth and all Lean sources remain pending native verification; no forward closure, actual196 membership, or conjecture resolution is asserted.'}
    target=ROOT/'independent_data_review.json'
    target.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    print(json.dumps({'status':result['status'],'receipt':str(target),'sha256':sha(target),
                     'seconds':result['seconds'],'peak_rss_kib':result['peak_rss_kib']}))

if __name__=='__main__':main()
