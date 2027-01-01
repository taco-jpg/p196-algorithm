# Third width descent: variable-length time-skew alias across the rootless W family

Status: exact arithmetic construction, not Lean-replayed; no all-time existence claim. Continues c3e24ee7ee82820fec06a4457aa172a714eb085d (README in this directory). W is rootless, but its first successor has much earlier ancestry via a distinct physical word. This is not a direct predecessor of W.

For k>=0 define the following fixed 76-cell prefix J, 22-cell word D and 5-cell suffix E:

    J = [10,13,16,14,13,15,12,14,11,16,9,12,2,9,9,12,13,13,14,17,10,17,13,12,13,14,9,4,18,10,17,11,11,16,10,0,5,9,13,14,17,7,9,11,17,10,13,14,13,10,18,16,12,10,12,15,17,18,10,9,8,0,0,9,15,13,17,14,14,6,2,8,0,9,18,1]
    D = [16,3,5,5,3,7,1,18,9,0,8,2,6,4,4,6,2,8,0,9,18,1]
    E = [16,4,15,9,1].

V_k is (J ++ D^k ++ E; center 0). Its width is 163+44k. W_k here is the earlier even W source with suffix [0,6] ++ [3,6]^(4+11k) ++ [6,8,1,3], using the same H as the README. Its width is 164+44k. Its successor has width 165+44k and folded suffix after H's 68-cell cut [4,6] ++ 9^(8+22k) ++ [12,14,9,4], center 6. This follows directly from the G transition and true terminal.

The five-clock joint loop on D has the following exact *original* port states, at both ends of the block, and emitted words:

    clock   (g,low,high,delay)    input                 output
    G        (1,0,1,2)           D                     (8,10)^11
    F        (0,1,0,-1)          (8,10)^11             (18,0)^11
    F        (0,0,1,-1)          (18,0)^11             (16,2)^11
    F        (0,0,1,-1)          (16,2)^11             (12,6)^11
    G        (1,0,1,7)           (12,6)^11             9^22

The started flag is true throughout. These are full state loops, not merely carry parity. All intermediate ordinary word blocks have identical length, so arbitrary repetition preserves the exterior and true terminal at all five clocks.

For the actual word J++D++E, the output suffix after the right pump cut and center at the six rows are:

    row   suffix                    center
    0     16,4,15,9,1                0
    1     8,11,10,5,11,1             none
    2     18,3,1,12,2,3              none
    3     16,7,3,4,5,6               none
    4     12,15,6,8,10,12            none
    5     9,9,12,14,9,4              6

The first 76 cells of the last row equal those of T(W_0). The true center and terminal extra are included in the table; the loop can therefore be inserted or deleted for all k>=0. Direct carry calculation on the single base instance proves the prefix and suffix claims; the identical full ports and displayed finite loop prove the uniform parameter. Each of the six rows has an odd ordinary sum among its first three cells (respectively 13,1,11,5,15,1), so all are physically nonpalindromic.

Consequently
    fold(T^5(V_k))=fold(T(W_k)),
    T^6(V_k)=T^2(W_k),
    width(V_k)=width(W_k)-1.
For any B associated to W_k in the preceding README (c=12), composition gives
    T^11(V_k)=T^2(B),
    width(V_k)=width(B)-3,
and first palindrome-hit time increases by nine if finite. This is a time-skew width reduction through a rootless family, not a symbolic local deletion.

The new V family is also rootless as a numerical predecessor target: original G inverse fails at the second ordinary output (10,13), while original F inverse fails at ordinary output index 74 (zero based; q=18) of J. This does NOT exclude further time-skew inverses, as the present result itself demonstrates.

## Standalone exact arithmetic replay

The following verifies the base and pump by ordinary decimal arithmetic, then reads the exact original transducer states from true carries. Set H,J,D,E to the lists in the two notes. No arbitrary bounded simulation is used for the all-parameter inference: the base and repeat port equality are finite certificates.

```python
def realize(p,c):
    a=[min(q,9) for q in p]
    b=[q-d for q,d in zip(p,a)]
    return int(''.join(map(str,a+([] if c is None else [c//2])+b[::-1])))
def fold(n):
    s=str(n)
    return tuple(int(s[i])+int(s[-i-1]) for i in range(len(s)//2)),None if len(s)%2==0 else 2*int(s[len(s)//2])
def T(n): return n+int(str(n)[::-1])
def port(n,i):
    p,c=fold(n)
    q=list(p)+([] if c is None else [c])+list(p)[::-1]
    C=[0]
    for x in q: C.append((x+C[-1])//10)
    g=C[-1]
    return g,C[i],C[len(q)-i],(q[len(q)-i]+C[len(q)-i])%10 if g else -1
blocks=[D,[8,10]*11,[18,0]*11,[16,2]*11,[12,6]*11,[9]*22]
ports=[(1,0,1,2),(0,1,0,-1),(0,0,1,-1),(0,0,1,-1),(1,0,1,7)]
# one actual copy determines all five complete loop paths
r=realize(J+D+E,0)
for j in range(5):
    p,c=fold(r)
    assert list(p[76:98])==blocks[j]
    assert port(r,76)==port(r,98)==ports[j]
    assert any(q%2 for q in p[:3])
    r=T(r)
assert list(fold(r)[0][76:98])==blocks[5]
assert any(q%2 for q in fold(r)[0][:3])
# base instance, actual terminal
w=realize(H+[0,6]+[3,6]*4+[6,8,1,3],None)
v=realize(J+E,0)
for _ in range(5):v=T(v)
assert fold(v)==fold(T(w))
# No actual predecessor to V. These inverse sets use only ordinary cells.
def initial(g):return (g,0,g,1 if g else -1,False)
def edges(s,q):
    g,l,h,d,st=s
    if not st and not q:return
    for b in (0,1):
        if (q+b)//10==h:
            yield (g,(q+l)//10,b,(q+b)%10 if g else -1,True),((q+l)%10+(d if g else (q+b)%10))
for g in (0,1):
    S={initial(g)}
    for y in J:
        S={t for s in S for q in range(19) for t,z in edges(s,q) if z==y}
    assert not S
```

Remaining problem: construct a closed grammar permitting arbitrary repetitions of a strictly width-decreasing, hit-time-increasing time-skew substitution; the present third descent still leaves unbounded source widths, and no fixed finite root set has been proved. No Lean runtime available; no kernel PASS asserted.

## 4. All-length obstruction to the next first-successor compression

For every k>=0 the first successor of V_k begins with the same ordinary prefix

    [1,5,11,12,9,10,9,8,7,9,7,3,5,12,9,2,7,8,9,13].

In fact **no history ending at that folded successor can contain two or more growth clocks**, regardless of the number of preceding flat clocks. Indeed the final head sum 1 requires the last clock to be G: a true F emits at the head at least twice its positive input head sum. For G to emit 1, its input head must be 10 (the only other congruent alphabet value is 0, inadmissible at the head). Between the last two G clocks there can be at most three Fs, because each F at least doubles the positive head sum and 2^4>10. Thus it suffices to exclude the four suffix calendars GG, GFG, GFFG, GFFFG, with no restrictions on earlier clocks or seed. The original product transition graph, started at the actual initial states of these clocks, becomes empty on the fixed target prefix at respective zero-based ordinary indices 10,2,2,13. These indices are far from the true center: the last-two-growth segment starts at a width only two digits shorter than the target, so all checked columns are ordinary columns at every phase.

Replay using the exact `initial` and `edges` definitions above:

```python
def product_edges(states,q):
    if not states:
        yield (),q
        return
    for s,y in edges(states[0],q):
        for t,z in product_edges(states[1:],y):
            yield (s,)+t,z
Y=[1,5,11,12,9,10,9,8,7,9,7,3,5,12,9,2,7,8,9,13]
for k,expected in enumerate([10,2,2,13]):
    S={tuple(initial(g) for g in (1,)+(0,)*k+(1,))}
    for i,y in enumerate(Y):
        S={t for s in S for q in range(19)
           for t,z in product_edges(s,q) if z==y}
        if not S:
            assert i==expected
            break
    else:
        raise AssertionError("unexcluded growth suffix")
```

Therefore the successive first-successor inverse construction cannot compress V further: any smaller-width seed would require at least two growths to reach that successor's folded width. A common future at a *later* time remains open. This is a uniform all-history obstruction for one target family, not a global Lychrel exclusion, and not a finite-horizon simulation.
