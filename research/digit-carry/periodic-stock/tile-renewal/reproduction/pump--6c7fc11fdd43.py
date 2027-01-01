"""Independent physical check of periodic-tile inflation, decimal reverse/add."""
import random

def realize(q,c):
    return int(''.join(str(min(x,9)) for x in q)+('' if c is None else str(c))+''.join(str(max(x-9,0)) for x in q[::-1]))

def fold(n):
    d=list(map(int,str(n))); m=len(d)//2
    return [d[i]+d[-1-i] for i in range(m)], d[m] if len(d)%2 else None

def step(q,c):
    raw=q+([] if c is None else [2*c])+q[::-1]
    carry=0; out=[]
    for x in raw:
        carry,d=divmod(x+carry,10);out.append(d)
    g=carry
    if carry:out.append(carry)
    m=len(out)//2
    pairs=[(out[i],out[-1-i]) for i in range(m)]
    return pairs,out[m] if len(out)%2 else None,g

def qs(pairs):return [sum(x) for x in pairs]

def main():
    rng=random.Random(19620270101); ntest=40000; grow=odd=multi=nonconstant=0
    for _ in range(ntest):
        q=[rng.randint(1,18)]+[rng.randrange(19) for _ in range(rng.randrange(5))]; cuts=[]
        for j in range(rng.randrange(1,5)):
            p=rng.randrange(1,13); u=[rng.randrange(19) for _ in range(p)]
            if len(set(u))>1:nonconstant+=1
            a=len(q);q+=u*4+u[:rng.randrange(p)];cuts.append((a+2*p,u,rng.randrange(1,12)))
            q += [rng.randrange(19) for _ in range(rng.randrange(1,6))]
        c=rng.choice([None]+list(range(10))); pairs,cc,g=step(q,c)
        n=realize(q,c); actual=n+int(str(n)[::-1]); assert fold(actual)==(qs(pairs),cc)
        assert int(str(actual)[::-1])==actual if all(a==b for a,b in pairs) else int(str(actual)[::-1])!=actual
        qi=q[:]; pp=pairs[:]
        for cut,u,k in reversed(cuts):
            qi[cut:cut]=u*k; pp[cut:cut]=pairs[cut:cut+len(u)]*k
        pi,ci,gi=step(qi,c); assert (pi,ci,gi)==(pp,cc,g)
        ni=realize(qi,c); ai=ni+int(str(ni)[::-1]); assert fold(ai)==(qs(pi),ci)
        assert (str(ai)==str(ai)[::-1])==(str(actual)==str(actual)[::-1])
        grow+=g;odd+=c is not None;multi+=len(cuts)>1
    print(f'{ntest} baseline/inflated independent decimal comparisons; {grow} actual growth; {odd} odd inputs; {multi} multiple stocks; {nonconstant} nonconstant tiles')
if __name__=='__main__':main()
