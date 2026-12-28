"""Cross-check transition-table identity, product completeness and all arithmetic paths."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys

from archive import TRIALS
from guards import HERE, actual, canonical, fold, ordinary, run, step, verify_path, rows


def collect(root):
    groups = [HERE/'models/anchor-73'] + [root/t/'models' for t in TRIALS]
    groups.extend([HERE/'projected/models/budget-126',HERE/'expanded/models/bound-153',
                   HERE/'expanded/models/bound-152'])
    counts = Counter()
    paths = Counter()
    longest = 0
    seen = set()
    for folder in groups:
        for model in sorted(folder.glob('*.json')):
            record = json.loads(model.read_text())
            if record.get('skip'):
                continue
            table = record['transition']
            n = len(table)
            assert all(len(row)==19 and all(type(v) is int and 0<=v<n for v in row) for row in table)
            key = canonical(table)[0]
            assert len(key)==n and key not in seen
            seen.add(key)
            counts[n]+=1
            report = model.with_suffix('.quotient').read_text()
            header = report.splitlines()[0].split()
            assert header[0::2]==['product','arcs','blocked','complete'] and header[-1]=='1'
            longest=max(longest,int(header[1]))
            witnesses = list(rows(report))
            assert len(witnesses)==16
            for t,path in witnesses:
                assert 0<=t<len(actual)
                verify_path(table,actual,t,path,(fold,ordinary,run,step))
                paths[len(path)-1]+=1
    digest=hashlib.sha256()
    for key in sorted(seen):
        digest.update(json.dumps(key,separators=(',',':')).encode()+b'\n')
    return dict(distinct=len(seen),by_states=dict(counts),path_records=sum(paths.values()),
                by_successor_edges=dict(paths),largest_product=longest,
                canonical_rows_sha256=digest.hexdigest())


if __name__=='__main__':
    print(json.dumps(collect(Path(sys.argv[1])),indent=2,sort_keys=True))
