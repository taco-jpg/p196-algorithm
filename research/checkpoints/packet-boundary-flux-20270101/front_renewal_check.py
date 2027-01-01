"""Literal checks of arbitrary-count physical FFFG front renewal; not an existence proof."""
from random import Random
from check import qword,real,step
R=Random(113101)
for trial in range(1000):
    half=[1,5,10,10]
    fronts=[]
    for _ in range(R.randrange(1,20)):
        half += [R.randrange(19) for _ in range(R.randrange(0,12))]
        complement=R.randrange(2)
        b=6 if complement else 12
        half += [b]*R.randrange(6,25)
        k=len(half);fronts.append((k,complement))
        motif=[13,15,5,5]
        half += [18-v for v in motif] if complement else motif
    q=half+([2*R.randrange(10)] if trial%2 else [])+half[::-1]
    n=real(q)
    trace=[q];widths=[len(str(n))]
    assert str(n)!=str(n)[::-1]
    for _ in range(4):
        n=step(n);trace.append(qword(n));widths.append(len(str(n)))
        assert str(n)!=str(n)[::-1]
    assert widths==[widths[0]]*4+[widths[0]+1]
    assert [v[0] for v in trace]==[1,2,5,10,1]
    assert trace[-1][:3]==[1,5,10]
    for k,comp in fronts:
        v=trace[-1][k-1:k+3]
        assert v==([6,6,5,3] if comp else [12,12,13,15]),(trial,k,comp,v)
print('PASS: 1000 literal variable-count FFFG seeds, all five rows nonpal, both true-center parities, arbitrary gaps, simultaneous complementary front regeneration.')
