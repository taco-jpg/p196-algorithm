"""Scratch constructive cycle driver using the existing N29 polynomial checker.

Input families are exact polynomials N(H), H=10^r. This does not publish
finite-horizon safety as a result. Only an accepted closing cycle counts.
"""
from fractions import Fraction
import sys
from pathlib import Path
sys.path.insert(0, str(next(p for p in Path(__file__).resolve().parents if p.name == 'new_structures')/'certificates'/'geometric-affine-words'))
import geometric_checker as gc

def denominator_exponent(n):
    a=b=0
    while n%2==0:
        n//=2;a+=1
    while n%5==0:
        n//=5;b+=1
    if n!=1:raise ValueError('coefficient not decimal rational')
    return max(a,b)

def canonical(P):
    P={i:Fraction(c) for i,c in P.items() if c}
    d=max(P)
    assert d>0 and P[d]>0 and P.get(0,Fraction()).denominator==1
    k=max((denominator_exponent(c.denominator)+i-1)//i for i,c in P.items() if i)
    C=[int(P.get(i,0)*10**(k*i)) for i in range(d+1)]
    blocks=[];rmin=k+1
    for i in range(d):
        c=C[i]
        if c<0:
            n=-c-1
            s=str(n) if n else ''
            w=''.join(str(9-int(v)) for v in s)
            digit='9'
            C[i+1]-=1
        else:
            w=str(c) if c else ''
            digit='0'
        rmin=max(rmin,k+len(w)+1)
        blocks.append([{'rep':digit,'a':1,'c':-k-len(w)}]+([{'lit':w}] if w else []))
    assert C[d]>=0
    T=([{'lit':str(C[d])}] if C[d] else [])+sum(reversed(blocks),[])
    assert gc.pvalue(T)==P,(P,gc.pvalue(T),T)
    gc.validate_counts(T,rmin)
    return T,rmin

def reverse(P):
    T,r=canonical(P)
    return gc.pvalue(gc.reverse_template(T)),T,r

def step(P):
    R,T,r=reverse(P)
    return gc.add(P,R),T,r

def dec_floor(c):
    a,b=c.numerator,c.denominator
    z=len(str(a))-len(str(b))
    if Fraction(10)**z>c:z-=1
    return z

def normalized(P):
    d=max(P)
    s=dec_floor(P[d])//d
    Q={i:c*Fraction(10)**(-s*i) for i,c in P.items()}
    return tuple(sorted(Q.items())),s

def run(P,limit=80):
    P={i:Fraction(c) for i,c in P.items() if c}
    seen={};states=[];polys=[];qmin=1;row=[]
    for t in range(limit+1):
        key,s=normalized(P)
        if key in seen:
            j,old_s=seen[key]
            gain=s-old_s
            # Check real source polynomials with r globally unchanged.
            # A return to a previous polynomial scaled at H is exactly the
            # prior state's template with its parameter advanced by gain.
            if gain>=0:
                out=gc.check_cycle(states[j:],qmin,gain)
                return {'accepted':out,'begin':j,'end':t,'gain':gain,'rows':row},states
        seen[key]=(t,s)
        R,T,r=reverse(P)
        qmin=max(qmin,r)
        if R==P:
            return {'palindromic_family_at':t,'rows':row,'qmin':qmin},states
        if t==limit:
            return {'unclosed':limit,'qmin':qmin,'rows':row},states
        states.append(T);polys.append(P)
        row.append({'t':t,'coefficients':{i:str(c) for i,c in P.items()}})
        P=gc.add(P,R)

def family(d,A,b):
    return {2:10**d*A,1:10**d*b-A,0:-b}

def audit():
    cases=[family(2,11,0),family(3,137,-108),family(1,2,9),{2:1,0:-1},{2:1,1:-1},{1:Fraction(13,100),0:-4}]
    checks=0
    for p in cases:
        p={i:Fraction(c) for i,c in p.items() if c}
        for _ in range(10):
            R,T,r=reverse(p)
            for rr in (r,r+1):
                n=int(gc.eval_poly(p,10**rr))
                rn=int(str(n)[::-1])
                assert rn==gc.eval_poly(R,10**rr)
                assert str(n)==gc.materialize(T,rr)
                checks+=1
            p=gc.add(p,R)
    return checks

if __name__=='__main__':
    import argparse,json
    pa=argparse.ArgumentParser();pa.add_argument('--d',type=int,default=2);pa.add_argument('--A',type=int,default=11);pa.add_argument('--b',type=int,default=0);pa.add_argument('--steps',type=int,default=80);pa.add_argument('--out',default='symbolic_trace.json');pa.add_argument('--audit',action='store_true');ar=pa.parse_args()
    if ar.audit:print('Independent integer controls:',audit())
    out,states=run(family(ar.d,ar.A,ar.b),ar.steps)
    with open(ar.out,'w') as f:json.dump({'result':out,'states':states},f,indent=2)
    summary={k:v for k,v in out.items() if k!='rows'}
    summary['first_rows']=out['rows'][:9]
    print(json.dumps(summary))
