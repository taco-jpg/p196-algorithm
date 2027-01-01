# Original (0,1) defect cannot be repaired by a second FFGFFFG

Companion to README.md (commit 6e9d46683673cd1b2518aa0e781a34230a0a4aa4). This is an all-width obstruction to a particular recursive grammar, not an all-time Lychrel obstruction.

Set D(k)=(0,1) ++ S(k,1)[2:], where S is the preceding packet's periodic family. Apply a second FFGFFFG allowing every inlet bit independently and every exterior emitted upper digit 0..9 independently at each G. This overapproximates every genuine whole-integer head/exterior trajectory. For all k>=3, every output disagrees with S(k,2) at some position among indices >=5: in particular no output agrees with S(k,2) from index 5 onward. The best match is from index 6 onward. Thus the protected periodic suffix loses at least three additional columns on this attempted repair (source length L-2, target length at most L+1-6=L-5), despite one new folded column being generated. An example with minimum six-column prefix cut is [2,4,3,5,5,11] ++ S(k,2)[6:], attained with zero local inlets and zero G digits; those choices are not asserted to come from an actual shared head.

## All-width certificate

At k=3 (source length 16), the complete deduplicated local reachable state counts, including actual optional center digit, are 1,2,4,44,88,171,334,2191. At every source state in these seven layers and for each inlet bit, the ordinary carry/upper-emission triples at cuts 6 and 10 agree. The same four-column duplication induction as README.md therefore pumps every possible port history, not just the selected successful ones. The insertion begins at index 6, so agreement from index 5 and the first six output columns are unchanged under the induction. In the base layer no target agrees from index 5; at least one agrees from index 6. Every physical exterior is among the enumerated overapproximate port histories. No finite-width extrapolation is used. This excludes a repair by this calendar, not alternate calendars or other variable grammars.

```python
B=(8,8,10,10)
def S(k,r):
    return tuple(B[(i+r)%4] for i in range(4*k+3+r))
def norm(q,d,c):
    raw=q+(() if d is None else (2*d,))+q[::-1]
    a=[]; C=[c]
    for v in raw:
        x=v+C[-1]; a.append(x%10); C.append(x//10)
    return a,C
def fold(a):
    m=len(a)//2
    return tuple(a[i]+a[~i] for i in range(m)), a[m] if len(a)%2 else None
k=3
states={((0,1)+S(k,1)[2:],None)}
counts=[1]
for t in 'FFGFFFG':
    out=set()
    for q,d in states:
        for c in (0,1):
            a,C=norm(q,d,c); N=len(a); j=6
            assert (C[j],C[N-j],a[N-j])==(C[j+4],C[N-j-4],a[N-j-4])
            if t=='F':
                out.add(fold(a))
            else:
                out.update(fold(a+[p]) for p in range(10))
    states=out
    counts.append(len(states))
assert counts==[1,2,4,44,88,171,334,2191]
target=S(k,2)
assert not any(d is None and q[5:]==target[5:] for q,d in states)
assert ((2,4,3,5,5,11)+target[6:],None) in states
print('PASS: all port histories pump, six-column minimum defect cut')
```

Verification: Python finite transfer-table check + paper pumping induction, not Lean kernel verification. No existence proof or actual head closure.
