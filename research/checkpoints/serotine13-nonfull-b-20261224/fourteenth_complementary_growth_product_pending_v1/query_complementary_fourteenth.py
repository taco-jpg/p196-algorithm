"""One NEW four-column fourteen-port product with exact eleven source triples.

The completed original thirteen-port components are reused on their complete
input domains. Every new component is evaluated at most once. Paths are kept
separate, including their remembered source second coefficient. No centre,
full-word, actual196, or graph-closure assertion follows from survival.
"""
from pathlib import Path
from datetime import datetime, timezone
from collections import defaultdict
import gzip, hashlib, importlib.util, json, time

ROOT = Path(__file__).resolve().parent
FROZEN = ROOT / 'frozen_inputs'
OUT = ROOT / 'result'
CLOCK = (1,1,0,0,0,1,0,0,0,1,1,0,0,0)
SOURCES = ((9,14,7),(9,14,16),(9,14,9),(9,14,8),(9,14,17),
           (9,15,1),(9,15,10),(9,15,7),(9,15,16),(9,15,3),(9,15,12))
MAX_PATHS = 100000
MAX_SECONDS = 30

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def read_gz(name):
    return json.loads(gzip.decompress((FROZEN / name).read_bytes()))

def write_gz(name, value):
    raw = (json.dumps(value,separators=(',',':'))+'\n').encode()
    (OUT / (name+'.json.gz')).write_bytes(gzip.compress(raw,mtime=0))

def nt(raw):
    return (tuple(tuple(s) for s in raw[0]),raw[1],raw[2])

def inputs14(g, second):
    if g == 0: return (9,)
    if g == 1: return (14,15)
    if g == 2: return tuple(c for _,b,c in SOURCES if b == second)
    return range(19)

def inputs13(g, second, sources):
    if g == 0: return (10,)
    if g == 1: return (4,5,13,14)
    if g == 2: return tuple(c for _,b,c in sources if b == second)
    return range(19)

def remember(g, second, a):
    return a if g == 1 else 0 if g == 2 else second

def emissions(s,t,a):
    values = [a]
    for old,new in zip(s[0],t[0]):
        h,lo,hi,delay,started = old
        b = new[2]
        assert 0 <= a <= 18 and b in (0,1) and (a+b)//10 == hi
        assert tuple(new) == (h,(a+lo)//10,b,-1 if h == 0 else (a+b)%10,True)
        a = (a+lo)%10 + ((a+b)%10 if h == 0 else max(delay,0))
        values.append(a)
    return values

def main():
    OUT.mkdir(parents=True,exist_ok=True)
    assert not (OUT/'started.json').exists(), 'The one authorized query already started'
    pins = json.loads((ROOT/'input_receipt.json').read_text())
    for name,digest in pins['input_sha256'].items():
        assert sha(FROZEN/name) == digest,name
    assert tuple(tuple(x) for x in pins['exact_source_triples']) == SOURCES
    saved_queries = json.loads((FROZEN/'eighteen_queries.json').read_text())
    # The source family is fixed before execution, from the preserved query.
    assert len(SOURCES) == 11 and len(set(SOURCES)) == 11
    saved_sources = tuple(dict.fromkeys(tuple(w) for row in saved_queries['queries']
                                       for w in row['pred2'] if w[0] == 9))
    assert saved_sources == SOURCES
    physical_spec = importlib.util.spec_from_file_location('original_physical',FROZEN/'explore_twelfth_odd_center.py')
    physical = importlib.util.module_from_spec(physical_spec)
    physical_spec.loader.exec_module(physical)
    nodes = [nt(s) for s in read_gz('old_nodes.json.gz')]
    edges = read_gz('old_edges.json.gz')
    completed = set(read_gz('old_completed.json.gz'))
    old_report = json.loads((FROZEN/'old_report.json').read_text())
    old_sources = tuple(tuple(x) for x in old_report['source_triples'])
    assert len(nodes) == 50000 and len(edges) == 81791
    adjacency = defaultdict(list)
    for edge in edges:
        if edge['from'] in completed and nodes[edge['from']][1] < 4:
            adjacency[edge['from']].append(edge)
    # A completed (ports, grammar, input) query is independent of the old
    # second-memory field once that input is in its permitted old domain.
    cache = {}
    cached_origin = {}
    for sid in sorted(completed):
        ports,g,second = nodes[sid]
        if g >= 4: continue
        for a in inputs13(g,second,old_sources):
            key = (ports,g,a)
            value = [((nodes[e['to']][0],nodes[e['to']][1]),e['output'])
                     for e in adjacency[sid] if e['input'] == a]
            if key in cache: assert cache[key] == value
            else:
                cache[key] = value
                cached_origin[key] = sid
    fresh = {}
    reused_requests = 0
    reused_keys = set()
    new_requests = 0
    started = time.monotonic()
    deadline = started + MAX_SECONDS
    (OUT/'started.json').write_text(json.dumps({
        'utc':datetime.now(timezone.utc).isoformat(),
        'script_sha256':sha(Path(__file__)),
        'limits':{'paired_columns':4,'maximum_layer_paths':MAX_PATHS,'algorithm_seconds':MAX_SECONDS},
        'native_processes':0},indent=2)+'\n')

    def suffix(ports,g,a):
        nonlocal reused_requests,new_requests
        key = (ports,g,a)
        if key in cache:
            reused_requests += 1
            reused_keys.add(key)
            return cache[key]
        if key not in fresh:
            new_requests += 1
            value = []
            for y,ts in physical.physical.feed(ports,a):
                ng = physical.physical.next_g(g,y)
                if ng is not None and ng != 8:
                    value.append(((ts,ng),y))
            fresh[key] = value
        return fresh[key]

    initial = (tuple(physical.physical.initial(h) for h in CLOCK),0,0)
    layers = [[initial]]
    new_edges = []
    status = 'COMPLETE_FOUR_COLUMNS'
    interrupted = None
    for depth in range(4):
        following = []
        for source_index,s in enumerate(layers[-1]):
            if time.monotonic() >= deadline:
                status = 'WALL_BOUND'
                interrupted = {'depth':depth,'source_index':source_index}
                break
            ports,g,second = s
            assert g == depth
            children = []
            for a in inputs14(g,second):
                for b,first_next in physical.physical.nexts(ports[0],a):
                    for (tail_next,ng),y in suffix(ports[1:],g,b):
                        assert ng == depth+1 and y == (11 if depth < 2 else 0)
                        t = ((first_next,)+tail_next,ng,remember(g,second,a))
                        children.append((t,a,y))
            for child_index,(t,a,y) in enumerate(children):
                if len(following) >= MAX_PATHS:
                    status = 'PATH_BOUND'
                    interrupted = {'depth':depth,'source_index':source_index,
                                   'child_index':child_index,'pending_children':children}
                    break
                new_edges.append({'depth':depth,'source_index':source_index,
                                  'target_index':len(following),'input':a,'output':y})
                following.append(t)
            if status != 'COMPLETE_FOUR_COLUMNS': break
        layers.append(following)
        if status != 'COMPLETE_FOUR_COLUMNS': break
    witness = None
    if status == 'COMPLETE_FOUR_COLUMNS' and layers[4]:
        path = []
        index = 0
        for depth in range(3,-1,-1):
            matches = [e for e in new_edges if e['depth'] == depth and e['target_index'] == index]
            assert len(matches) == 1
            edge = matches[0]
            path.append(edge)
            index = edge['source_index']
        path.reverse()
        state_path = [layers[0][0]] + [layers[i+1][e['target_index']] for i,e in enumerate(path)]
        columns = [emissions(state_path[i],state_path[i+1],e['input']) for i,e in enumerate(path)]
        assert tuple(e['input'] for e in path[:3]) in SOURCES
        witness = {
            'path':path,'states':state_path,'inputs':[e['input'] for e in path],
            'all_fifteen_row_prefixes':[[col[j] for col in columns] for j in range(15)],
            'target_prefix':[col[-1] for col in columns],
            'scope':'FOUR_COLUMN_PHYSICAL_CONTROL_ONLY',
            'original_thirteen_prefix_in_eighteen':tuple(columns[i][1] for i in range(3)) in old_sources}
    write_gz('layers',layers)
    write_gz('edges',new_edges)
    write_gz('fresh_component_cache',[{'ports':k[0],'grammar':k[1],'input':k[2],'outputs':v}
                                     for k,v in fresh.items()])
    write_gz('reused_component_keys',[{'old_source_node':cached_origin[k],'ports':k[0],
                                      'grammar':k[1],'input':k[2]} for k in sorted(reused_keys)])
    report = {
        'status':status,'verification':'PENDING_LEAN','clock':CLOCK,'source_prefixes':SOURCES,
        'layer_path_counts':[len(xs) for xs in layers],'edges':len(new_edges),
        'fourth_layer_empty':status == 'COMPLETE_FOUR_COLUMNS' and not layers[4],
        'reused_completed_thirteen_component_requests':reused_requests,
        'distinct_reused_component_keys':len(reused_keys),
        'new_previously_unqueried_thirteen_component_keys':new_requests,
        'old_completed_thirteen_component_recomputations':0,
        'old_thirteen_input_guard_imposed_on_new_product':False,
        'coupled_source_second_memory_preserved':True,
        'algorithm_seconds':time.monotonic()-started,
        'finished_at_utc':datetime.now(timezone.utc).isoformat(),
        'interrupted':interrupted,'native_processes':0,'inverse_or_W3_queries':0,
        'broad_graph_expansion':False,'actual196_membership_claimed':False,
        'source_profile_sha256':pins['input_sha256']['BDeltaOneFourteenthGrowthProfiles.lean.txt'],
        'reused_prefix_commit':pins['old_thirteen_commit'],'script_sha256':sha(Path(__file__))}
    (OUT/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    (OUT/'witness.json').write_text(json.dumps(witness,indent=2)+'\n')
    print(json.dumps(report,indent=2))

if __name__ == '__main__':
    main()
