"""Complete the three NEW saved rank27 width7 targets at all short widths.

No long inverse is recomputed. All supplied long rows are retained. The
different rank tree needs its own exact short-transition check.
"""
import gzip
import hashlib
import itertools
import json
from pathlib import Path
from complete_prefix1011_short import next_word, word_code

HERE = Path(__file__).parent
SOURCE = HERE/'four_seventh_column_branches.json.gz'
if not SOURCE.exists():
    SOURCE = HERE.parent/'direct196_predecessors_e764/four_seventh_column_branches.json.gz'
TARGETS = ((11,0,11,0,0,0,11),(11,0,11,0,0,11,0),(11,0,11,0,0,11,11))
OUT = HERE/'prefix101001_seventh_certificate.json'

def main():
    if OUT.exists():
        raise SystemExit('Completed output exists; do not rerun the same completion.')
    raw = gzip.decompress(SOURCE.read_bytes())
    data = json.loads(raw)
    chosen = [p for p in data['probes'] if tuple(p['root']) in TARGETS]
    assert len(chosen)==3
    long_rows = {}
    for p in chosen:
        assert p['status']=='COMPUTED_ACYCLIC' and not p['capped']
        for row in p['rows']:
            w=tuple(row['word']); prev=tuple(sorted(map(tuple,row['predecessors'])))
            assert len(w)==7
            if w in long_rows: assert long_rows[w]==prev
            long_rows[w]=prev
    assert all(s in long_rows for prev in long_rows.values() for s in prev)
    short=[]
    for n in range(1,7):
        for half in itertools.product(range(19),repeat=(n+1)//2):
            if half[0]==0:continue
            w=tuple(half[min(i,n-1-i)] for i in range(n))
            if n%2 and w[n//2]%2:continue
            short.append(w)
    assert len(short)==len(set(short))==10467
    short_out={s:next_word(s) for s in short}
    nodes=set(long_rows)
    while True:
        added={s for s,t in short_out.items() if t in nodes}-nodes
        if not added:break
        nodes.update(added)
    edges={w:set(long_rows.get(w,())) for w in nodes}
    for s,t in short_out.items():
        if t in nodes:
            assert s in nodes
            edges[t].add(s)
    ranks={};active=set()
    def rank(w):
        if w in ranks:return ranks[w]
        assert w not in active,('cycle after short completion',w)
        active.add(w)
        ranks[w]=max((rank(s)+1 for s in edges[w]),default=0)
        active.remove(w)
        return ranks[w]
    for w in nodes:rank(w)
    result=dict(status='COMPUTATION_ONLY_LEAN_PENDING',
        saved_long_data_sha256=hashlib.sha256(raw).hexdigest(),
        long_rows_reused=len(long_rows),long_edges=sum(map(len,long_rows.values())),
        short_domain_size=len(short),short_rows_added=len(nodes)-len(long_rows),
        target_ranks=[dict(target=t,rank=ranks[t]) for t in TARGETS],
        short_edges=[dict(source=s,target=t,source_rank=ranks[s],target_rank=ranks[t])
            for s,t in sorted(short_out.items()) if t in nodes],
        rows=[dict(word=w,code=word_code(w),rank=ranks[w],
            long_predecessors=long_rows.get(w,()),
            short_predecessors=sorted(s for s in edges[w] if len(s)<7))
            for w in sorted(nodes,key=word_code)])
    OUT.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k not in ('rows','short_edges')}))
    print(json.dumps({'total_rows':len(nodes),'short_edges':len(result['short_edges'])}))

if __name__=='__main__':main()
