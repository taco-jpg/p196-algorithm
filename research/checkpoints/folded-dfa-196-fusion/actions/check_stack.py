"""Independently check the terminating substitutions in the stack experiments."""
from collections import Counter
from itertools import product
from pathlib import Path
import sys
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'adjacent'))
from verify import first_pal, fold, realize, state, step

def stack(word, capacity, partition, cancel):
    s = []
    for c in word[:-1]:
        x = ord(c)-97
        labels = ((int(x >= 9)+int(x > 9)), x % 3, x//5, (x % 2)+2*int(x >= 10))
        event = labels[partition]
        if s:
            top = s[-1]
            effects = (top == event, top + event == 2 + int(partition >= 2),
                       event == 0, top > event)
            if effects[cancel]:
                s.pop()
                continue
        s = (s+[event])[-capacity:]
    return s

def audit(log, data):
    filters = [None]
    for depth in range(1,4):
        path = Path(data)/f'filter{depth}.dfa'
        with path.open() as stream:
            n = int(stream.readline())
            table = np.loadtxt(stream,dtype=np.int32)
        assert table.shape == (n,20)
        filters.append(table)
    pending = set(product(range(1,8),range(4),range(4),range(4)))
    orbit = [196]
    for _ in range(800):
        orbit.append(step(orbit[-1]))
    counts = Counter()
    largest = 0
    for line in Path(log).read_text().splitlines():
        a,b,c,d,*rest = line.split()
        spec = tuple(map(int,(a,b,c)))
        depth = int(d)
        pending.remove((*spec,depth))
        if rest == ['LIMIT', 'intersection', 'limit']:
            counts['limited'] += 1
            continue
        vertices,t,offset,altered = rest
        t,offset = int(t),int(offset)
        assert 0 <= t <= 800 and 0 <= offset <= 96
        u = fold(orbit[t])
        assert u[-1] == altered[-1] and stack(u,*spec) == stack(altered,*spec)
        if depth:
            assert state(filters[depth],u) == state(filters[depth],altered)
        if len(altered) == 1:
            n = ord(altered)-66
            assert 1 <= n <= 9 and fold(n) == altered
        else:
            n = realize(altered)
        first_pal(n,offset)
        counts['refuted'] += 1
        largest = max(largest,int(vertices))
    assert not pending and counts == {'refuted':442,'limited':6}
    print(f"442 checked terminal contradictions. Six construction limits. Largest completed table: {largest} states.")

if __name__ == '__main__':
    audit(*sys.argv[1:])
