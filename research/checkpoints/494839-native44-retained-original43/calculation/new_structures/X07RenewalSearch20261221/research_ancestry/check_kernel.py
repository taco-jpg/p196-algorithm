"""Independent ordinary-integer checks for the new five-pair prefix filter.

The finite runs validate the implementation only; they do not support a Lychrel
claim. The graph itself is an overapproximation of physical quotient ancestry.
"""
from pathlib import Path
from random import Random

WIDTH = 5
_kernel_path = Path(__file__).with_name('kernel5.bin')
if _kernel_path.exists():
    KERNEL = _kernel_path.read_bytes()
else:
    import gzip
    KERNEL = gzip.decompress(_kernel_path.with_suffix('.bin.gz').read_bytes())

def prefix(q):
    m = len(str(q))
    a = str(10**m-q).zfill(m)
    return tuple(int(a[-1-i])-int(a[i]) for i in range(WIDTH))

def advance(q):
    m = len(str(q))
    return q+1+int(str(10**m-q).zfill(m)[::-1])

def successors(r):
    # Reuse an independent inverse-characterization routine from the prior
    # research only to check concrete transitions, not to recompute that work.
    low=[]
    b=1
    for x in r:
        z=x-b
        b=int(z<0)
        low.append(z % 10)
    out=set()
    for inner in (0,1):
        high=[0]*WIDTH
        b=inner
        for i in range(WIDTH-1,-1,-1):
            z=-r[i]-b
            b=int(z<0)
            high[i]=z % 10
        if b:
            high=[8]+high[:-1]
        out.add(tuple(x-y for x,y in zip(low,high)))
    return out

def code(r):
    return sum((x+9)*19**i for i,x in enumerate(r))

def main():
    rng=Random(20261221)
    transitions=0
    for _ in range(1000):
        m=rng.randrange(12,101)
        q=rng.randrange(10**(m-1)+10,10**m-10)
        q += (2-q) % 9
        for t in range(50):
            next_q=advance(q)
            r,s=prefix(q),prefix(next_q)
            if s not in successors(r):
                raise RuntimeError((q,r,s))
            if t>=48 and not KERNEL[code(s)]:
                raise RuntimeError(('kernel soundness check',q,r,s))
            q=next_q
            transitions+=1
    print(f'PASS: {transitions} ordinary-integer quotient transitions; '
          '1000 depth-49 kernel checks; this is implementation validation only.')

if __name__=='__main__':
    main()
