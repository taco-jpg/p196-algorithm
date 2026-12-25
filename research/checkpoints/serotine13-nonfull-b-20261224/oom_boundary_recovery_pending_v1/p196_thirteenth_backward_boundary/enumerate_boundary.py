"""One bounded complete eight-domain centre census; retain every original answer.

The original finite-tail primitive is used unchanged. The backward product is
stored as a layered DAG with original table-entry references, never independent
coordinate projections. Numeric evidence remains pending Lean verification.
"""
from pathlib import Path
from datetime import datetime, timezone
from collections import defaultdict
from functools import lru_cache
import hashlib, importlib.util, itertools, json, os, resource, signal, time

ROOT = Path(__file__).resolve().parent
BASE = ROOT.parent / 'p196_thirteenth_compact_continuation_v1/primitives'
OUT = ROOT / 'result'
PINS = {
    'explore_twelfth_odd_center.py': 'f2c714cb32c42457e7db73a6dc2bc60bd87a9a017c7223a459e0d90e808c2053',
    'explore_twelfth_prefix_four.py': 'c9050442009f8a1512d393f3615263957d4c5a7b659a27de824e51d9e7dfea1a',
    'explore_thirteenth_prefix_four.py': '8ddff23a4a8a54e3a5266c49d8f5311879e295868ee090be62bab43d3ffe32bb',
}
TYPES = [(0,0,1),(1,0,1),(0,1,0),(0,1,0),(1,1,0),(0,1,1),(0,1,1),
         (0,1,1),(1,1,1),(1,2,0),(0,2,1),(0,2,1),(0,2,1)]
UNIQUE = list(dict.fromkeys(TYPES))
MAX_SECONDS = 20
MEMORY_BYTES = 512 * 1024 * 1024
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()


def write_json(path, data):
    with path.open('x') as f:
        json.dump(data, f, separators=(',', ':')); f.write('\n')
        f.flush(); os.fsync(f.fileno())


def check_time(start):
    if time.monotonic() - start >= MAX_SECONDS:
        raise TimeoutError('bounded20-second centre census')


def main():
    assert not OUT.exists(), 'Preserve previous complete or interrupted answers; do not rerun.'
    for name, h in PINS.items():
        assert sha(BASE/name) == h
    stat = os.statvfs(ROOT)
    free_bytes = stat.f_bavail * stat.f_frsize
    assert free_bytes >= 100 * 1024 * 1024
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY_BYTES, MEMORY_BYTES))
    resource.setrlimit(resource.RLIMIT_CPU, (30, 30))
    spec = importlib.util.spec_from_file_location('original_centre', BASE/'explore_twelfth_odd_center.py')
    physical = importlib.util.module_from_spec(spec); spec.loader.exec_module(physical)
    # Only bounded memoization changes; original function bodies remain exact.
    physical.physical.nexts = lru_cache(maxsize=2048)(physical.physical.nexts.__wrapped__)
    physical.finish_layer = lru_cache(maxsize=8192)(physical.finish_layer.__wrapped__)
    OUT.mkdir()
    started_utc = datetime.now(timezone.utc).isoformat(); start = time.monotonic()
    write_json(OUT/'started.json', {'started_at_utc':started_utc, 'script_sha256':sha(__file__),
        'primitive_sha256':PINS,'row_types':TYPES,'domain_count':38516,
        'limits':{'algorithm_seconds':MAX_SECONDS,'memory_bytes':MEMORY_BYTES,'cpu_seconds':30},
        'free_disk_before_bytes':free_bytes,'native_processes':0})
    by_type = {}; table_rows = 0; complete_types = []
    try:
        with (OUT/'original_answers.jsonl').open('x') as stream:
            for ty in UNIQUE:
                h, k, odd = ty
                incoming = defaultdict(list); local_count = 0
                for lo, hi, delay in itertools.product(range(2),range(2),[-1] if h == 0 else range(10)):
                    state = (h,lo,hi,delay,True)
                    for xs in itertools.product(range(19),repeat=k):
                        for centre in (range(0,19,2) if odd else [None]):
                            check_time(start)
                            outputs = physical.finish_layer(state, xs, centre)
                            entry = {'id':table_rows,'type':ty,'state':state,
                                     'input':[xs,centre],'outputs':outputs}
                            stream.write(json.dumps(entry,separators=(',',':'))+'\n')
                            for pos, output in enumerate(outputs):
                                incoming[output].append((table_rows,pos,state,(xs,centre)))
                            table_rows += 1; local_count += 1
                            if table_rows % 512 == 0:
                                stream.flush(); os.fsync(stream.fileno())
                expected = 4 * (1 if h==0 else 10) * 19**k * (10 if odd else 1)
                assert local_count == expected
                by_type[ty] = incoming
                complete_types.append({'type':ty,'inputs':local_count,
                    'output_keys':len(incoming),'output_entries':sum(map(len,incoming.values()))})
                stream.flush(); os.fsync(stream.fileno())
        assert table_rows == 38516
        reports = []
        for restrict_full_word in [False, True]:
            frontier = {((11,11),0):1}; layers=[]
            for row in range(12,-1,-1):
                check_time(start)
                before=frontier; frontier=defaultdict(int); refs=[]
                for target,count in sorted(before.items(),key=lambda v:repr(v[0])):
                    for idx,pos,state,source in by_type[TYPES[row]].get(target,[]):
                        if restrict_full_word and row==12 and source != ((15,5),0):
                            continue
                        refs.append([idx,pos])
                        frontier[source] += count
                layers.append({'row':row,'type':TYPES[row],
                    'target_tail_counts':[[list(t[0]),t[1],c] for t,c in before.items()],
                    'input_tail_counts':[[list(t[0]),t[1],c] for t,c in frontier.items()],
                    'original_edge_refs':refs})
            label='full_word_last_tail' if restrict_full_word else 'generic_bounded_terminal'
            dag={'mode':label,'terminal':[[11,11],0],'chronological_row_types':TYPES,
                 'layers_reverse_order':layers,'path_count_semantics':'original list multiplicities; not necessarily distinct state vectors',
                 'original_component_queries_repeated':0,'native_verified':False}
            write_json(OUT/(label+'.json'),dag)
            reports.append({'mode':label,'source_center_path_counts':[[t[1],c] for t,c in frontier.items()],
                'layer_counts':[{k:len(layer[k]) for k in ['target_tail_counts','input_tail_counts','original_edge_refs']} for layer in layers],
                'total_list_paths':sum(frontier.values()),'dag_sha256':sha(OUT/(label+'.json'))})
        status='COMPLETE_EIGHT_DOMAIN_CENSUS_WITH_CORRELATED_DAGS'
    except BaseException as error:
        write_json(OUT/'interrupted.json',{'type':type(error).__name__,'message':str(error),
            'completed_inputs':table_rows,'complete_types':complete_types,'seconds':time.monotonic()-start})
        raise
    report={'status':status,'verification':'NUMERICAL_ONLY_PENDING_LEAN',
        'started_at_utc':started_utc,'finished_at_utc':datetime.now(timezone.utc).isoformat(),
        'seconds':time.monotonic()-start,'peak_rss_kib':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        'exact_top_level_finish_layer_queries':table_rows,'complete_types':complete_types,
        'original_answers_sha256':sha(OUT/'original_answers.jsonl'),'dag_modes':reports,
        'source_width':'2*m+5','cut_pair_count':'m+2','full_forward_graph_closed':False,
        'original196_membership_claimed':False,'P196_resolved':False,'new_native_processes':0,
        'script_sha256':sha(__file__),'primitive_sha256':PINS}
    write_json(OUT/'report.json',report)
    print(json.dumps(report,separators=(',',':')))


if __name__ == '__main__':
    main()
