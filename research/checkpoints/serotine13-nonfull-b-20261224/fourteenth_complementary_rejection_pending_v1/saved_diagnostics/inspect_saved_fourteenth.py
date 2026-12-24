"""Read existing inverse receipts and fourteen-port edges; enumerate no transition."""
from pathlib import Path
import ast, gzip, hashlib, json, re
from collections import Counter

ROOT = Path('/workspace/scratch/4b38b451f007')
OUT = Path(__file__).resolve().parent
PROFILE = ROOT / 'p196_fourteenth_growth_queries/BDeltaOneFourteenthGrowthProfiles.lean.txt'
GRAPH = ROOT / 'p196_fourteenth_complementary_growth_product/result'

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def family(name):
    text = PROFILE.read_text()
    match = re.search(r'def ' + name + r' : List \(List Nat\) :=\s*(\[.*?\])\s*\n\n', text, re.S)
    assert match, name
    return ast.literal_eval(match.group(1))

def save(name, value):
    (OUT / name).write_text(json.dumps(value, indent=2) + '\n')

targets = family('nongrowthSources') + family('growthSources') + [[2,17,1],[2,17,3]]
query_paths = [
    'p196_fourteenth_growth_queries/queries.json',
    'p196_fourteenth_prefix_queries/queries.json',
    'p196_thirteenth_nongrowth_queries/queries.json',
    'p196_thirteenth_prefix/queries.json',
    'p196_twelfth_recovery/original_5000/fixed_twelfth_queries.json',
]
cached = {}
for rel in query_paths:
    for row in json.loads((ROOT / rel).read_text())['queries']:
        key = tuple(row['target'])
        if key in cached:
            assert cached[key]['row'] == row
        cached[key] = {'file':rel, 'row':row}
save('saved_inverse_inventory.json', {
    'status':'EXISTING_RECEIPTS_READ_ONLY', 'target_count':len(targets),
    'targets':targets,
    'exact_cached_matches':[cached[tuple(t)] for t in targets if tuple(t) in cached],
    'unqueried_targets':[t for t in targets if tuple(t) not in cached],
    'read_receipts':{p:digest(ROOT/p) for p in query_paths},
    'new_inverse_queries':0, 'old_inverse_recomputations':0,
})

layers = json.loads(gzip.decompress((GRAPH / 'layers.json.gz').read_bytes()))
edges = json.loads(gzip.decompress((GRAPH / 'edges.json.gz').read_bytes()))
assert list(map(len,layers)) == [1,8,64,152,912]
assert len(edges) == 1136
row_targets = {
    0:family('growthSources'), 1:family('thirteenthGrowthTargets'),
    2:[[1,5,7],[1,5,8],[1,6,12],[1,6,9],[1,6,14]],
    3:[[2,10,14],[2,10,16],[2,13,4],[2,13,9]],
    4:[[5,1,9],[5,1,14],[5,6,9]],
    5:[[10,3,9],[10,12,18]],
    6:[[1,4,12],[1,4,13]],
}
paths = [{'rows':[[] for _ in range(15)], 'edges':[]}]
depth_reports = []
for depth in range(4):
    selected = [e for e in edges if e['depth'] == depth]
    assert len(selected) == len(layers[depth+1])
    following = [None] * len(selected)
    for edge in selected:
        si, ti = edge['source_index'], edge['target_index']
        s, t = layers[depth][si], layers[depth+1][ti]
        a = edge['input']
        emissions = [a]
        for old, new in zip(s[0],t[0]):
            h,lo,hi,delay,started = old
            b = new[2]
            assert (a+b)//10 == hi
            assert new == [h,(a+lo)//10,b,-1 if h == 0 else (a+b)%10,True]
            a = (a+lo)%10 + ((a+b)%10 if h == 0 else max(delay,0))
            emissions.append(a)
        assert emissions[-1] == edge['output']
        oldpath = paths[si]
        following[ti] = {'rows':[w+[a] for w,a in zip(oldpath['rows'],emissions)],
                         'edges':oldpath['edges']+[edge]}
    paths = following
    if depth >= 2:
        good = [p for p in paths if all(p['rows'][j][:3] in ws for j,ws in row_targets.items())]
        counter = Counter(tuple(p['rows'][0][:3]) for p in paths)
        good_counter = Counter(tuple(p['rows'][0][:3]) for p in good)
        depth_reports.append({'depth':depth+1,'all_paths':len(paths),'all_correlated_paths':len(good),
            'source_counts':[{'source':s,'raw':counter[tuple(s)],'retained':good_counter[tuple(s)]}
                for s in row_targets[0]]})
save('saved_fourteenth_projection.json', {
    'status':'SAVED_EDGES_ONLY_PENDING_LEAN_CERTIFICATE',
    'pins':{str(p.relative_to(ROOT)):digest(p) for p in [PROFILE,GRAPH/'layers.json.gz',GRAPH/'edges.json.gz']},
    'row_targets':row_targets,'depth_reports':depth_reports,
    'new_physical_transitions':0,'new_inverse_queries':0,'native_processes':0,
    'qualification':'Finite four-column trace projection only; no global or full-word exclusion follows.'
})
(OUT / 'saved_fourteenth_traces.json.gz').write_bytes(gzip.compress(
    (json.dumps(paths,separators=(',',':'))+'\n').encode(),mtime=0))
print(json.dumps({'cached_matches':sum(tuple(t) in cached for t in targets),
                  'targets':len(targets),'depth_reports':depth_reports},indent=2))
