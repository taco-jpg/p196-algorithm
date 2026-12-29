"""Independently replay discovered finite hits by ordinary decimal arithmetic."""
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent

def fold(n):
    s = str(n)
    return ''.join(chr(97+int(s[i])+int(s[-1-i])) for i in range(len(s)//2)) + (
        'A' if len(s)%2 == 0 else chr(66+int(s[len(s)//2])))

def realize(w):
    coefficients = [ord(x)-97 for x in w[:-1]]
    left = [min(x,9) for x in coefficients]
    right = [x-y for x,y in zip(coefficients,left)]
    center = [] if w[-1]=='A' else [ord(w[-1])-66]
    return int(''.join(map(str,left+center+right[::-1])))

def add(n):
    return n + int(str(n)[::-1])

def replay(t,cut,m,d,original):
    n = 196
    for _ in range(t):
        n = add(n)
    assert fold(n) == original
    candidate = original[:cut]+'s'*m+original[cut:]
    x = realize(candidate)
    assert fold(x) == candidate
    values=[str(x)]
    folded=[candidate]
    for _ in range(d+1):
        x = add(x)
        values.append(str(x))
        folded.append(fold(x))
    assert str(x)==str(x)[::-1]
    assert all(v!=v[::-1] for v in values[1:-1])
    return dict(time=t,cut=cut,length=m,unsafe_offset=d,original=original,
                candidate=candidate,decimal_values=values,folded_words=folded)

records=[]
for line in (HERE/'short-0-900-1.log').read_text().splitlines():
    fields=line.split()
    if fields[0]!='HIT':
        continue
    _,t,cut,m,d,w,candidate=fields
    records.append(replay(int(t),int(cut),int(m),int(d),w))
for line in (HERE/'families-2-40.log').read_text().splitlines():
    fields=line.split()
    _,t,cut,w,_=fields[:5]
    for pair in fields[5:]:
        m,d=map(int,pair.split(':'))
        if d>=0:
            records.append(replay(int(t),int(cut),m,d,w))
(HERE/'finite-hits-replayed.json').write_text(json.dumps(records,indent=2)+'\n')
print(json.dumps(dict(status='PASS',finite_hits=len(records),
                     max_inserted_run=max(r['length'] for r in records),
                     scope='finite arithmetic evidence; no uniform-family or Lean claim')))
