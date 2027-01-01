# Ancestor constraints for the arbitrary-order decorated FG cover

This is a follow-up to [the two-clock certificate](arbitrary_order_decorated_fg_cover.py), not a Lychrel existence proof. All statements below concern raw mirrored pair sums, with true head and center.

## Any return needs a GFF suffix before the source

Every source has outer raw pair sums (5,4). On a physical flat clock the first raw pair sum changes from q to 2q+b, where b is the inward high carry, and q is positive. Consequently a chain of flat predecessors of a source has first sums 5 <- 2 <- 1, and cannot continue for a third flat predecessor.

A G predecessor of a source containing any switch from stock 0 to stock 9 or 18 is impossible. Write a G port as (growth,low,high,pending). Inverting the initial pair sums (5,4) from the true initial port leaves only (1,1,0,9). Inverting either neutral loop [9] or decorated loop [14,14,4,4] from this port returns only that port. Both outgoing switch bridges from stock 0 begin [15,0,4]. Inverting 15 from this port requires low output digit 6, hence raw input 5 (15 is forbidden by high=0). The next pending digit is 5 or 6. The following output sum 0 is therefore impossible. The bridge is followed by the return bridge to stock 0, so this second bridge symbol cannot be the odd-to-even terminal extra cell. This eliminates every G predecessor of a switched source, independent of run lengths, decoration, parity or collar.

A GF predecessor is impossible for EVERY source, even without switches. From the two true initial ports, the first emitted sum 5 leaves exactly the two product ports

    ((1,1,1,2),(0,0,1,-1))
    ((1,1,0,1),(0,0,1,-1)).

Neither permits the next emitted sum 4 for any raw input q in 0..18. The second output cell is an ordinary aligned cell: even sources have at least three pairs; odd sources have no G extra output pair. These exclusions are exact and can be verified using the elementary transition in the preceding file.

Thus a switched-stock source with a predecessor chain of depth at least three must have suffix GFF, in chronological order. This is a necessary condition, not an exclusion of deeper ancestors.

## GFF is physically feasible

The remaining GFF lane is nonempty. In the preceding grammar choose an even source, one neutral cell at stock 0, then two neutral cells at stock 18, then return to stock 0 and finish. The source pair word is

    [5,4,9,15,0,4,9,9,10,4,9,15].

The actual positive odd seed 99939999999990077460051 has the following original reverse-add trajectory, with calendar GFFFG:

    99939999999990077460051
    114946477009990077454050
    165401247109890852103461
    329702505208792594208022
    550505000506595099415945
    1100019991102200099921000

All six are nonpalindromic. At clock 3 it has the exact source raw word above; clocks 4 and 5 implement the FG grammar. The first and last integers are NOT claimed to renew. In particular the final pair prefix (1,1) does not equal the source pair prefix (5,4). The residual architecture to investigate is FFFG after the initial growth, allowing a changed second head cell and nonstationary collar. No all-depth argument, no Lean checker run.

The following short independent checker verifies the two finite prefix exclusions and the witness; it uses the original decimal transition directly.

```python
from arbitrary_order_decorated_fg_cover import I, step, original, fold

def invert(s,w,first=False):
    for i,y in enumerate(w):
        s={t for p in s for q in range(1 if i==0 and first else 0,19)
             for t,z in step(p,q) if z==y}
    return s

p=(1,1,0,9)
assert invert({I[1]},[5,4],True)=={p}
assert invert({p},[9])=={p}
assert invert({p},[14,14,4,4])=={p}
assert not invert({p},[15,0])

S={(I[1],I[0])}
for i,y in enumerate([5,4]):
    S={(g,f) for a,b in S for q in range(1 if i==0 else 0,19)
              for g,x in step(a,q) for f,z in step(b,x) if z==y}
    if i==0:
        assert S=={((1,1,1,2),(0,0,1,-1)),
                   ((1,1,0,1),(0,0,1,-1))}
assert not S

n=99939999999990077460051
for t in range(6):
    assert str(n)!=str(n)[::-1]
    if t==3: assert fold(n)==((5,4,9,15,0,4,9,9,10,4,9,15),None)
    if t<5: n=original(n)
assert n==1100019991102200099921000
```
