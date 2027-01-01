"""Rectangular abstract prefix invariant: overapproximate every physical tail carry."""
from explore import O

def pre(t,K):
    h,b=O[t];return (h+b*((max(0,K-len(h))+len(b)-1)//len(b)))[:K]

def out(dom,g):
    K=len(dom);A=[{0}]+[set() for _ in dom];B=[set() for _ in dom]+[{0,1}]
    for i in range(K):A[i+1]={ (q+a)//10 for q in dom[i] for a in A[i]}
    for i in reversed(range(K)):B[i]={ (q+b)//10 for q in dom[i] for b in B[i+1]}
    if B[0]!={g}:return None
    if not g:return [{(q+a)%10+(q+b)%10 for q in dom[i] for a in A[i] for b in B[i+1]} for i in range(K)]
    z=[{(q%10)+1 for q in dom[0]}]
    for i in range(1,K):
        z.append({(q+((p+a)//10))%10+(p+((q+b)//10))%10 for p in dom[i-1] for q in dom[i] for a in A[i-1] for b in B[i+1]})
    return z

def run(K,r=5):
    P=[pre(t,K) for t in range(12)];D=[[{q} for q in row] for row in P];round=0
    while True:
        changed=False;round+=1
        for t in range(12):
            z=out(D[t],int(t%4==0));t1=(t+1)%12
            if z is None:return ('growth escapes',round,t)
            for i in range(K):
                if not z[i]<=D[t1][i]:D[t1][i]|=z[i];changed=True
            if any(D[t1][i]!={P[t1][i]} for i in range(r)):return ('head escapes',round,t)
        if not changed:return ('ROBUST RECTANGULAR INVARIANT',round,D)
if __name__=='__main__':
    for k in [5,6,7,8,9,10,11,12,15,20,25,30,34,40,45,60,100,200,500]:
        z=run(k);print(k,z[:2],flush=True)
        if z[0].startswith('ROBUST'):print(z);break
