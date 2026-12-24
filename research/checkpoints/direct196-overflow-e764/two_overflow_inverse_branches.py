"""Target-specific inverse probe, literal port of the existing FastPred relation.

Only the two assigned extensions of [11,0,11] are queried. Existing rank and
forward tables are not regenerated. Output is untrusted until kernel checks.
"""
import functools
import json
from pathlib import Path

def no_pred(p, x, y):
    if not p:
        return [()]
    v, *tail = p
    out = []
    for b in (0, 1):
        for z in (0, 1):
            a = max(0, v + 10 * (b + y) - x - z) // 2
            if a < 19 and (a+x)//10 == b and (a+z)//10 == y and v == (a+x)%10+(a+z)%10:
                out.extend((a,) + q for q in no_pred(tail, b, z))
    return out

def overflow_tail(p, prev, x, y):
    if not p:
        return [()] if prev//10 == y or (prev+1)//10 == y else []
    v, *tail = p
    out = []
    for b in (0, 1):
        for z in (0, 1):
            a = max(0, max(0, v + 10*y - prev - z) + 10*b - x)
            if a < 19 and (a+x)//10 == b and (prev+z)//10 == y and v == (a+x)%10+(prev+z)%10:
                out.extend((a,) + q for q in overflow_tail(tail, a, b, z))
    return out

@functools.lru_cache(None)
def pred(p):
    out = [q for q in no_pred(p, 0, 0) if q[0] > 0]
    v, *tail = p
    if 0 < v <= 10:
        a = v+9 if v <= 9 else 9
        out.extend((a,) + q for q in overflow_tail(tail, a, a//10, 1))
    return tuple(sorted(set(out)))

def probe(root):
    # An explicit stack preserves the first concrete cycle without a large census.
    gray, black, stack, ranks, edges = {}, set(), [], {}, {}
    cycle = None
    capped = False
    def visit(w):
        nonlocal cycle, capped
        if w in gray:
            cycle = stack[gray[w]:] + [w]
            return False
        if w in black:
            return True
        if len(edges) >= 10000:
            capped = True
            return False
        gray[w] = len(stack)
        stack.append(w)
        edges[w] = pred(w)
        for q in edges[w]:
            if not visit(q):
                return False
        ranks[w] = max((ranks[q]+1 for q in edges[w]), default=0)
        stack.pop()
        gray.pop(w)
        black.add(w)
        return True
    acyclic = visit(root)
    return dict(root=root, status='COMPUTED_ACYCLIC' if acyclic else 'COMPUTED_CYCLE' if cycle else 'CAPPED',
                rank=ranks.get(root), cycle=cycle, entry_stack=stack, capped=capped,
                rows=[dict(word=w, predecessors=qs, rank=ranks.get(w)) for w, qs in edges.items()])

if __name__ == '__main__':
    result = dict(status='UNVERIFIED_TARGET_SPECIFIC_COMPUTATION',
                  source_relation='Agent124.FastPred.pred2 / SevenColumn.fastPrefixPredecessors',
                  probes=[probe((11,0,11,0)), probe((11,0,11,11))])
    Path(__file__).with_suffix('.json').write_text(json.dumps(result, indent=2) + '\n')
    for p in result['probes']:
        print(json.dumps({k:v for k,v in p.items() if k != 'rows'}))
        print('row_count', len(p['rows']))
