"""Extract ordinary first-hit witnesses from the previously saved product graph.

This never enumerates Local or edgeB. The saved, frozen 166-edge object is the
only search input. The emitted numbers are independently checked in Lean.
"""
from collections import deque
from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
BASE = ROOT / 'research/checkpoints/serotine10-000-adjacent-20261224/product.json'
OUT = Path(__file__).resolve().parent
raw = BASE.read_bytes()
assert sha256(raw).hexdigest() == '4ebb31ddbe805a262cc80cd0dcabd9e1760dcd9d266308cf3cb816471f2fca75'
data = json.loads(raw)
edges = data['edges']
adj = {tuple(p): [] for p in data['reachable']}
for e in edges:
    adj[tuple(e['p'])].append(e)

def path(start, targets):
    todo = deque([(tuple(start), [])])
    seen = {tuple(start)}
    while todo:
        p, history = todo.popleft()
        if p in targets:
            return history
        for e in adj[p]:
            q = tuple(e['q'])
            if q not in seen:
                seen.add(q)
                todo.append((q, history + [e]))
    raise AssertionError((start, targets))

def choose_edge(p, q, x):
    return next(e for e in adj[tuple(p)] if e['q'] == list(q) and e['x'] == x)

# This exact zero-to-zero loop forces a high coefficient in each of the first
# two rows. It also starts with positive outer coefficient 2, with unequal
# outer digits in our canonical realization.
prefix = [
    choose_edge((0,0),(0,0),2),
    choose_edge((0,0),(1,1),1),
    choose_edge((1,1),(3,3),15),
    choose_edge((3,3),(2,2),15),
    choose_edge((2,2),(0,0),0),
]

def reverse10(n):
    return int(str(n)[::-1])

def step(n):
    return n + reverse10(n)

def digits(n, width):
    return [n // (10**i) % 10 for i in range(width)]

def columns(n, width):
    ds = digits(n, width)
    return [a+b for a,b in zip(ds, reversed(ds))]

def terminal_carry(n, width):
    c = 0
    for x in columns(n, width):
        c = (x+c)//10
    return c

terminals = {tuple(p) for p in data['terminals_even_center_only']}
rows = []
for x,y in data['global_pairs']:
    e0,e1 = next((a,b) for a in edges for b in adj[tuple(a['q'])]
                 if a['x']==x and b['x']==y)
    before = path((0,0), {tuple(e0['p'])})
    after = path(e1['q'], terminals)
    walk = prefix + before + [e0,e1] + after
    half = [e['x'] for e in walk]
    low = [max(0,z-9) for z in half]
    high = [min(9,z) for z in half]
    ds = low + high[::-1]
    n = sum(a*10**i for i,a in enumerate(ds))
    width = len(ds)
    index = len(prefix)+len(before)
    orbit = [n]
    for _ in range(3):
        orbit.append(step(orbit[-1]))
    assert all(len(str(v))==width for v in orbit)
    assert columns(n,width)==half+half[::-1]
    assert columns(n,width)[index:index+2]==[x,y]
    assert all(terminal_carry(v,width)==0 for v in orbit[:3])
    assert all(reverse10(v)!=v for v in orbit[:3])
    assert reverse10(orbit[3])==orbit[3]
    rows.append({'x':x,'y':y,'n':n,'width':width,'index':index,
                 'orbit':orbit,'half':half,'path':walk,
                 'columns':[columns(v,width) for v in orbit[:3]]})
assert len(rows)==169
payload = {'status':'computational witnesses; Lean verification pending',
           'input_commit':'f3bce8d90d8e3bae045966eab1ca76d7a777d4be',
           'input_sha256':sha256(raw).hexdigest(),
           'scope':'ordinary positive integers, not membership in orbit196',
           'pair_count':len(rows),'prefix':prefix,'witnesses':rows}
(OUT/'canonical_pair_witnesses.json').write_text(json.dumps(payload,separators=(',',':'))+'\n')
print(json.dumps({'count':len(rows),'widths':sorted({r['width'] for r in rows}),
                  'max_n':max(r['n'] for r in rows),
                  'first':{k:rows[0][k] for k in ('x','y','n','width','index','orbit')},
                  'input_sha256':payload['input_sha256']}))
