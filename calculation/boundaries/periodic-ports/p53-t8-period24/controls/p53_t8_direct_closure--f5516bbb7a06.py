#!/usr/bin/env python3
"""Direct P53 -> T8 Opp9, exact period-24 spatial closure.
Original: lean/P196/FoldedCarryTransducer/Definitions.lean at
39530f23c7aa2684c7f3a10e56c5edc41ddac460 (Transition/nextState/emit).

At an ordinary column, left bits (l,h), right (u,v), source q in 0..18,
output digits A=q+l-10*u and B=q+v-10*h must both be in 0..9.
These are exactly the original ordinary Transition constraints.
F emits A(i)+B(i); G emits A(i)+B(i-1).
For row(t+24,i+d)=row(t,i), choose moving-frame offsets c(0)=0,
c(t+1)-c(t)=s[t] in {0,g[t]}, sum(s)=d. In the moving frame,
F emits A+B, G with s=0 emits A+B_left, G with s=1 emits B+A_right.
Cut entry z is respectively -1, B immediately left, or A immediately right.
The last case eliminates the original high delay by exact reindexing.
Both actual carry bits remain. Homogeneous q=9, (l,h)=(p,1-p) has
A=9*(1-p), B=9*p. Thus any finite moving collar between sufficiently
long stocks gives a spatial path from stock(L) to stock(R). Genuine head,
parity and terminal constraints can only further restrict those paths.
Each edge enumerates ALL cyclic q[0..23], right bits and extra digits.
Temporal DP prunes only choices that cannot return to the starting q.
BFS stops only on an EMPTY frontier, without width or state limit.
Computed certificate, NOT Lean replay. Only the supplied direct profiles,
period 24, drifts 0..3; plus all multiples for zero drift (see below).
No claim about positive-drift multiples, other profiles, or 196.
Run: python3 p53_t8_direct_closure.py (standard library only).
"""
from functools import lru_cache
from hashlib import sha256
T = 24
L = (1,0,0,1,0,1,0,1,1,0,1,0)*2
R = (0,1,0,1,0,1,0,0)*3
G = tuple(int(t % 4 == 0) for t in range(T))
EXPECTED = ((64,), (189,416), (375,753,1880), (735,2764,13120,8482,5196))

def stock(p,s):
    return tuple((l,1-l,(9*(1-l) if s[t] else 9*l) if G[t] else -1)
                 for t,l in enumerate(p))

@lru_cache(None)
def local(a,g,s):
    l,h,z = a
    out = [[] for _ in range(19)]
    for q in range(19):
        u,A = divmod(q+l,10)
        for v in (0,1):
            B = q+v-10*h
            if not 0 <= B <= 9:
                continue
            if not g:
                out[q].append((A+B,(u,v,-1)))
            elif not s:
                out[q].append((A+z,(u,v,B)))
            elif A == z:
                out[q].extend((B+w,(u,v,w)) for w in range(10))
    return out

def successors(x,s):
    opts = [local(x[t],G[t],s[t]) for t in range(T)]
    i = min(range(T),key=lambda t:sum(bool(v) for v in opts[t]))
    opts = opts[i:]+opts[:i]
    for root in range(19):
        if not opts[0][root]:
            continue
        reach = [0]*T+[1<<root]
        for t in range(T-1,-1,-1):
            reach[t] = sum(1<<q for q in range(19)
                           if any(reach[t+1] & (1<<k) for k,_ in opts[t][q]))
        if not (reach[0] & (1<<root)):
            continue
        path = []
        def visit(t,q):
            if t == T:
                assert q == root
                yield tuple(path[-i:]+path[:-i] if i else path)
                return
            for k,b in opts[t][q]:
                if reach[t+1] & (1<<k):
                    path.append(b)
                    yield from visit(t+1,k)
                    path.pop()
        yield from visit(0,root)

def digest(states):
    return sha256(b''.join(bytes(v for l,h,z in x for v in (l,h,z+1))
                           for x in sorted(states))).hexdigest()

def closure(d):
    s = tuple(int(G[t] and t//4 < d) for t in range(T))
    assert sum(s) == d
    start,target = stock(L,s),stock(R,s)
    seen,frontier = {start},{start}
    counts = []
    while frontier:
        nxt = set()
        for x in frontier:
            nxt.update(successors(x,s))
        assert target not in nxt
        frontier = nxt-seen
        seen.update(frontier)
        if frontier:
            counts.append(len(frontier))
    assert target not in seen and tuple(counts) == EXPECTED[d]
    print(f'd={d} layers={counts} total={len(seen)} sha256={digest(seen)}',flush=True)
    return seen


def zero_drift_all_multiples(states):
    """Verify an open-block relation and hence every period 24*k at d=0.

    At a spatial cut partition the time ring into k blocks of 24 phases.
    Induct that every input block lies in states. Each block is an open
    temporal path from q_j to q_{j+1}, with its 24 local transitions.
    The union relation below has only singleton SCCs, so a cyclic path
    through these blocks must have q_j=q_{j+1} for each j. Each output
    block is thus a closed successor in states. The induction starts at
    the repeated stock(L). stock(R) is not in states, so no k works.
    """
    union = [0]*19
    for x in states:
        reach = [1<<q for q in range(19)]
        for t in range(T-1,-1,-1):
            out = local(x[t],G[t],0)
            nxt = []
            for opts in out:
                bits = 0
                for k,_ in opts:
                    bits |= reach[k]
                nxt.append(bits)
            reach = nxt
        for q in range(19):
            union[q] |= reach[q]
    edges = {(q,k) for q in range(19) for k in range(19)
             if union[q] & (1<<k)}
    expected = {(6,k) for k in range(18)} | {(4,9),(7,9),(9,9)}
    assert edges == expected
    # Strict rank increase on every nonloop edge.
    rank = lambda q: 0 if q == 6 else (2 if q == 9 else 1)
    assert all(q == k or rank(q) < rank(k) for q,k in edges)
    print("d=0: all temporal multiples excluded; open edges =", sorted(edges))


if __name__ == '__main__':
    for d in range(4):
        states = closure(d)
        if d == 0:
            zero_drift_all_multiples(states)
