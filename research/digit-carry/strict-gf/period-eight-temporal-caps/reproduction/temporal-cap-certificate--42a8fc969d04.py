"""Exact period-eight spatial profile saturation and bare-seam obstruction.
No all-time decimal existence claim; no Lean kernel receipt.
"""
from itertools import product
CAL='GF'*4

def head_profiles():
    out={}
    for x in range(1,19):
        paths=[(x,())]
        for s in CAL:
            paths=[(1+q%10 if s=='G' else 2*q+e,P+((q,int(q>=10),int(q+e>=10),e),))
                   for q,P in paths for e in (0,1) if (q+e>=10)==(s=='G')]
        for y,P in paths:
            if y!=x:continue
            key=tuple(z[:3] for z in P)
            if key not in out:out[key]=[0]*8
            for t,z in enumerate(P):out[key][t]|=1<<z[3]
    return [tuple((*z,m) for z,m in zip(key,ms)) for key,ms in out.items()]

def expand(P):
    out={}
    for x in range(19):
        def rec(t,q,rows):
            if t==8:
                if q==x:
                    key=tuple(z[:3] for z in rows)
                    if key not in out:out[key]=[0]*8
                    for j,z in enumerate(rows):out[key][j]|=1<<z[3]
                return
            p,a,w,req=P[t];u=int(q+a>=10)
            for b in (0,1):
                v=int(q+b>=10)
                if not req&(1<<v) or w!=int(p+v>=10):continue
                y=q-10*u+v+p-10*w+a if CAL[t]=='G' else 2*q+a+b-10*(u+v)
                if 0<=y<=18:rec(t+1,y,rows+[(q,u,v,b)])
        rec(0,x,[])
    return [tuple((*z,m) for z,m in zip(key,ms)) for key,ms in out.items()]

def graph():
    roots=head_profiles();assert [p[0][0] for p in roots]==[17,18]
    head=tuple([(17,1,1,3),(8,0,0,2)]*4)
    assert roots[0]==head and roots[1]==tuple([(18,1,1,3),(9,0,0,1)]*4)
    assert not expand(roots[1])
    H={head:0};P=[head];A=[]
    for x in P:
        ns=[]
        for y in expand(x):
            if y not in H:H[y]=len(P);P.append(y)
            ns.append(H[y])
        A.append(ns)
    assert len(P)==22699 and sum(map(len,A))==24142
    count=0
    for i in range(len(P)):
        for j in A[i]:
            for k in A[j]:
                for l in A[k]:
                    count+=int(i in A[l])
    assert count==0
    print('PASS complete reachable graph: 22699 profiles, 24142 edges, no four-edge closed walk')
    return P,A

PATHS=[[0,3,7,11,32,73,157,252,382,480,600,701,810,922,1025,1136,1243,1333,1445,1564,1752,1948,2172,2455,2726,2982,3157,3259,3352,3440,3541,3625,3743,3924,4100,4457,4970,5509], [0,3,7,12,35,82,167,268,390,492,610,712,821,935,1043,1156,1259,1351,1465,1599,1783,1981,2211,2491,2760,3001,3166,3263,3355,3444,3543,3632,3751,3930,4133,4503,5017,5541]]
CYCLES=[[5994,6582,7016,7431,7853,6172,6709,7141,7548,8021,6272,6795,7222,7642,8147,6430,6908,7333,7744,8291],[6038,6607,7038,7443,7873,6144,6694,7119,7536,8000,6306,6812,7241,7646,8154,6560,7011,7417,7845,8430]]

def seed(left,c,flip=False):
    ds=[0]*(len(left)*2+(c is not None))
    for i,q in enumerate(left):
        ds[i]=min(q,9);ds[-i-1]=q-ds[i]
        if flip and i==1:ds[i],ds[-i-1]=ds[-i-1],ds[i]
    if c is not None:ds[len(left)]=c//2
    return int(''.join(map(str,ds)))

def folded(s):return [int(a)+int(b) for a,b in zip(s,s[::-1])]

def ports(q):
    u=[0];v=[0]
    for x in q:u.append(int(x+u[-1]>=10))
    for x in q[::-1]:v.append(int(x+v[-1]>=10))
    return u,v[::-1]

def certify(P,A):
    for path,cyc in zip(PATHS,CYCLES):
        seq=path+cyc+[cyc[0]]
        assert path[0]==0 and len(path)==38 and len(cyc)==20
        assert all(j in A[i] for i,j in zip(seq,seq[1:]))
        rows=[[P[i][t][0] for i in cyc] for t in range(8)]
        assert all(rows[t+4]==rows[t][10:]+rows[t][:10] for t in range(4))
        assert all(any(rows[0][i]!=rows[0][(a-i)%20] for i in range(20)) for a in range(20))
        cap=[P[i][0][0] for i in path];tile=rows[0]
        cut=len(path)+40;best=10**9;cases=0
        for phase in range(20):
            left=cap+tile*12+tile[:phase]
            for c in [None]+list(range(0,19,2)):
                n=seed(left,c);n2=seed(left,c,True);assert n!=n2 and n+int(str(n)[::-1])==n2+int(str(n2)[::-1])
                for t in range(81):
                    s=str(n);q=folded(s);u,v=ports(q);r=t%8
                    assert any(z%2 for z in q[:len(cap)]) # nonpalindromic in every state
                    assert q[:len(cap)]==[P[i][r][0] for i in path]
                    # Exact local insertion certificate, including both seam neighbours
                    for j in range(-1,21):
                        z=P[cyc[j%20]][r];i=cut+j
                        assert (q[i],u[i+1],v[i])==z[:3]
                        assert z[3]&(1<<v[i+1])
                    if t==80:break
                    n+=int(s[::-1]);assert len(str(n))-len(s)==(t%2==0)
                l=cap+tile*13+tile[:phase];tar=l+([] if c is None else [c])+l[::-1]
                assert len(q)==len(tar) and all(q[i]==tar[i] for i in range(cut+20))
                mismatch=sum(a!=b for a,b in zip(q,tar));assert mismatch>0
                best=min(best,mismatch);cases+=1
        assert cases==220 and best==50
        print('PASS 20-column asymmetric recurrent tile, 38-column cap, 220 exact bare-seam failures; min Hamming defect 50; insertion guards at all 81 phases')

if __name__=='__main__':certify(*graph())
