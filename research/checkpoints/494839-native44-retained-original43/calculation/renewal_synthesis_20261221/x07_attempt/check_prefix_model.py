"""Independent ordinary-integer controls of the finite prefix transition.

These controls validate the transition code, not an infinite-orbit claim.
"""
import random

def predicted(prefix, inner):
    lo=[];carry=0
    for p in prefix:
        carry,d=divmod(p+carry,10);lo.append(d)
    hi=[];carry=inner
    for p in reversed(prefix):
        carry,d=divmod(p+carry,10);hi.append(d)
    hi.reverse()
    partners=([1]+hi[:-1]) if carry else hi
    return [x+y for x,y in zip(lo,partners)],any(x!=y for x,y in zip(lo,partners))

def main():
    rng=random.Random(196)
    K=5
    for _ in range(5000):
        L=rng.randrange(2*K,40)
        digits=[rng.randrange(10) for _ in range(L-1)]+[rng.randrange(1,10)]
        n=int(''.join(map(str,reversed(digits))))
        successor=n+int(str(n)[::-1])
        actual=list(map(int,str(successor)[::-1]))
        pair=[x+y for x,y in zip(digits,reversed(digits))]
        carry=[0]
        for p in pair:carry.append((p+carry[-1])//10)
        want=[actual[i]+actual[-1-i] for i in range(K)]
        got,safe=predicted(pair[:K],carry[L-K])
        assert got==want,(digits,got,want)
        assert safe==any(actual[i]!=actual[-1-i] for i in range(K))
    print('PASS: 5000 independent ordinary-decimal transition and guard controls.')

if __name__=='__main__':main()
